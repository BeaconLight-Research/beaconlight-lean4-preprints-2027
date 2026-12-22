#!/usr/bin/env python3
"""
beaconlight-audit: Zero-Dependency Lean 4 Semantic-Fidelity & Axiom/Escape Auditor.

Addresses the 2026 proof-scale verification gap:
  1. Hard soundness escapes (sorry, admit, axiom, unsafe, implemented_by, native_decide, extern, partial).
  2. Semantic-fidelity / vacuous-theorem smells (vacuous `: True`, `False ->` premises,
     constant tautologies with no bound variables, missing docstrings on public theorems,
     opaque monolith proofs > 40 lines with zero intermediate `have`/`calc`/`suffices`).
  3. Tamper-evident SHA-256 JSON receipt per file and repo.

Pure Python 3 stdlib, zero external dependencies, -O-safe (no bare asserts).
"""
import argparse
import hashlib
import json
import os
import re
import statistics
import sys
from pathlib import Path

HARD_ESCAPE_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("partial", re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", re.MULTILINE)),
]

DECL_RE = re.compile(
    r"^(?P<vis>(?:private|protected)\s+)?(?P<kind>theorem|lemma)\s+(?P<name>[A-Za-z0-9_.'`]+)\b"
)


def strip_lean_comments_preserving_lines(text: str) -> str:
    """Strip Lean 4 `-- ...` line comments and nested `/- ... -/` block comments,
    preserving exact newline counts so line numbers remain 1-to-1."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if depth == 0:
            if in_string:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue

            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
                continue

            if ch == "-" and nxt == "-":
                # Skip until newline
                while i < n and text[i] != "\n":
                    i += 1
                continue

            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue

            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1

    return "".join(out)


def has_preceding_doc_comment(raw_lines: list, line_idx: int) -> bool:
    """Check if the non-empty lines immediately above `line_idx` end a `/-- ... -/` doc comment."""
    j = line_idx - 1
    while j >= 0 and (raw_lines[j].strip() == "" or raw_lines[j].strip().startswith("@[")):
        j -= 1
    if j < 0:
        return False
    if "-/" not in raw_lines[j]:
        return False
    # Walk upward to find matching `/--`
    k = j
    while k >= 0:
        if "/--" in raw_lines[k]:
            return True
        if "/-" in raw_lines[k] and "/--" not in raw_lines[k]:
            return False
        k -= 1
    return False


def audit_lean_file(path: Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="replace")
    sha256 = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    cleaned = strip_lean_comments_preserving_lines(raw)
    raw_lines = raw.splitlines()
    clean_lines = cleaned.splitlines()

    escapes = []
    for label, pat in HARD_ESCAPE_PATTERNS:
        for m in pat.finditer(cleaned):
            line_no = cleaned[: m.start()].count("\n") + 1
            escapes.append({"kind": label, "line": line_no, "snippet": raw_lines[line_no - 1].strip()[:120]})

    # Parse theorem/lemma declarations and their spans
    decl_starts = []
    for idx, line in enumerate(clean_lines):
        m = DECL_RE.match(line)
        if m:
            decl_starts.append((idx, (m.group("vis") or "").strip(), m.group("kind"), m.group("name")))

    theorems = []
    smells = []
    for d_i, (start_idx, vis, kind, name) in enumerate(decl_starts):
        end_idx = decl_starts[d_i + 1][0] if d_i + 1 < len(decl_starts) else len(clean_lines)
        # Trim trailing blank/end lines
        while end_idx > start_idx + 1 and (
            clean_lines[end_idx - 1].strip() == "" or clean_lines[end_idx - 1].strip().startswith("end ")
        ):
            end_idx -= 1

        block_lines = clean_lines[start_idx:end_idx]
        block_text = "\n".join(block_lines)
        proof_lines = len(block_lines)
        documented = has_preceding_doc_comment(raw_lines, start_idx)

        # Split signature vs proof body at `:=`
        sig_part, _, body_part = block_text.partition(":=")
        # Normalize whitespace in signature
        sig_norm = " ".join(sig_part.split())

        # Check vacuous conclusion (`: True` at end of signature)
        if re.search(r":\s*True\s*$", sig_norm):
            smells.append({
                "kind": "vacuous_true_conclusion",
                "severity": "HIGH",
                "theorem": name,
                "line": start_idx + 1,
            })

        # Check vacuous premise (`False ->` or `False →` or `0 = 1 →`)
        if re.search(r"\bFalse\s*(?:→|->)|\b0\s*=\s*1\s*(?:→|->)", sig_norm):
            smells.append({
                "kind": "vacuous_false_premise",
                "severity": "HIGH",
                "theorem": name,
                "line": start_idx + 1,
            })

        # Check constant-only tautology (no binders `(`, `{`, `[`, `∀` and `:= rfl` or `:= by rfl`)
        has_binders = any(ch in sig_norm for ch in ("(", "{", "[", "∀"))
        if not has_binders and re.fullmatch(r"\s*(?:by\s+)?rfl\s*", body_part):
            smells.append({
                "kind": "constant_rfl_tautology",
                "severity": "MEDIUM",
                "theorem": name,
                "line": start_idx + 1,
            })

        # Check opaque monolith (> 40 lines with zero `have`/`calc`/`suffices`)
        if proof_lines > 40 and not re.search(r"\b(?:have|calc|suffices)\b", body_part):
            smells.append({
                "kind": "opaque_monolith_proof",
                "severity": "MEDIUM",
                "theorem": name,
                "line": start_idx + 1,
                "proof_lines": proof_lines,
            })

        # Missing docstring on public theorem
        if kind == "theorem" and vis != "private" and not documented:
            smells.append({
                "kind": "missing_public_docstring",
                "severity": "LOW",
                "theorem": name,
                "line": start_idx + 1,
            })

        theorems.append({
            "name": name,
            "kind": kind,
            "visibility": vis or "public",
            "line": start_idx + 1,
            "proof_lines": proof_lines,
            "documented": documented,
        })

    return {
        "file": str(path),
        "sha256": sha256,
        "theorem_count": len(theorems),
        "public_theorem_count": sum(1 for t in theorems if t["kind"] == "theorem" and t["visibility"] != "private"),
        "documented_public_theorems": sum(
            1 for t in theorems if t["kind"] == "theorem" and t["visibility"] != "private" and t["documented"]
        ),
        "escapes": escapes,
        "smells": smells,
        "theorems": theorems,
    }


def audit_repo(repo_path: Path, exclude_names: set = None) -> dict:
    exclude = exclude_names or set()
    lean_files = []
    for root, dirs, files in os.walk(repo_path):
        dirs[:] = [d for d in dirs if d not in (".lake", ".git", "build", "__pycache__", "tools")]
        for fn in sorted(files):
            if fn.endswith(".lean") and fn not in exclude:
                lean_files.append(Path(root) / fn)
    lean_files.sort()

    file_reports = [audit_lean_file(p) for p in lean_files]
    total_escapes = sum(len(r["escapes"]) for r in file_reports)
    high_smells = sum(1 for r in file_reports for s in r["smells"] if s["severity"] == "HIGH")
    med_smells = sum(1 for r in file_reports for s in r["smells"] if s["severity"] == "MEDIUM")
    low_smells = sum(1 for r in file_reports for s in r["smells"] if s["severity"] == "LOW")
    all_proof_lines = [t["proof_lines"] for r in file_reports for t in r["theorems"]]
    pub_total = sum(r["public_theorem_count"] for r in file_reports)
    pub_doc = sum(r["documented_public_theorems"] for r in file_reports)

    if total_escapes > 0 or high_smells > 0:
        verdict = "AUDIT_FAIL"
    elif med_smells > 0:
        verdict = "AUDIT_WARN"
    else:
        verdict = "AUDIT_PASS"

    receipt = {
        "repo": str(repo_path),
        "verdict": verdict,
        "lean_files": len(file_reports),
        "total_theorems_and_lemmas": sum(r["theorem_count"] for r in file_reports),
        "public_theorems": pub_total,
        "doc_coverage_pct": round((100.0 * pub_doc / pub_total), 1) if pub_total else 100.0,
        "median_proof_lines": round(statistics.median(all_proof_lines), 1) if all_proof_lines else 0.0,
        "max_proof_lines": max(all_proof_lines) if all_proof_lines else 0,
        "hard_escapes": total_escapes,
        "high_smells": high_smells,
        "medium_smells": med_smells,
        "low_smells": low_smells,
        "files": file_reports,
    }
    receipt["receipt_sha256"] = hashlib.sha256(
        json.dumps(receipt, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return receipt


def main() -> int:
    ap = argparse.ArgumentParser(description="beaconlight-audit: Lean 4 Semantic-Fidelity & Axiom Auditor")
    ap.add_argument("paths", nargs="+", help="One or more Lean 4 repo directories")
    ap.add_argument("--exclude-name", action="append", default=[], help="Basename(s) to exclude (e.g. Challenge.lean)")
    ap.add_argument("--json", action="store_true", help="Emit canonical JSON receipt")
    args = ap.parse_args()

    exclude_set = set(args.exclude_name)
    reports = [audit_repo(Path(p).resolve(), exclude_names=exclude_set) for p in args.paths]
    if args.json:
        print(json.dumps(reports if len(reports) > 1 else reports[0], indent=2))
    else:
        print("| Repo | Files | Thms/Lemmas | Public Doc% | Median/Max Lines | Escapes | High/Med/Low Smells | Verdict |")
        print("|---|---:|---:|---:|---:|---:|---:|---|")
        for r in reports:
            name = Path(r["repo"]).name
            print(
                f"| {name} | {r['lean_files']} | {r['total_theorems_and_lemmas']} | "
                f"{r['doc_coverage_pct']:.1f}% | {r['median_proof_lines']}/{r['max_proof_lines']} | "
                f"{r['hard_escapes']} | {r['high_smells']}/{r['medium_smells']}/{r['low_smells']} | "
                f"{r['verdict']} |"
            )
            for fr in r["files"]:
                for esc in fr["escapes"]:
                    print(f"  [ESCAPE] {Path(fr['file']).name}:{esc['line']} {esc['kind']} -> {esc['snippet']}")
                for sm in fr["smells"]:
                    if sm["severity"] in ("HIGH", "MEDIUM"):
                        print(f"  [SMELL:{sm['severity']}] {Path(fr['file']).name}:{sm['line']} {sm['kind']} ({sm['theorem']})")

    any_fail = any(r["verdict"] == "AUDIT_FAIL" for r in reports)
    return 1 if any_fail else 0


if __name__ == "__main__":
    sys.exit(main())
