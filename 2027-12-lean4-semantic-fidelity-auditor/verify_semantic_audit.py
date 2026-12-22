#!/usr/bin/env python3
"""
Standalone -O-Safe Verifier for Preprint #28:
Zero-Dependency Semantic-Fidelity & Escape Auditing for Machine-Checked Lean 4 Proof Corpora.

Runs positive + 7 planted negative controls (sorry, admit, axiom, native_decide, vacuous : True,
vacuous False ->, constant rfl) + comment-stripping check + live self-audit of AuditSelfCheck.lean.
Zero third-party deps, zero bare asserts.
"""
import json
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import beaconlight_audit as ba  # noqa: E402


def fail(msg: str) -> None:
    raise SystemExit(f"VERIFY_FAIL: {msg}")


def main() -> int:
    # 1. Self-audit bundled AuditSelfCheck.lean
    self_rep = ba.audit_repo(HERE)
    if self_rep["verdict"] != "AUDIT_PASS":
        fail(f"Self-audit did not PASS: {self_rep['verdict']}")
    if self_rep["hard_escapes"] != 0 or self_rep["high_smells"] != 0 or self_rep["medium_smells"] != 0 or self_rep["low_smells"] != 0:
        fail(f"Self-audit had unexpected findings: {self_rep}")
    if self_rep["doc_coverage_pct"] != 100.0:
        fail(f"Expected 100.0% doc coverage, got {self_rep['doc_coverage_pct']}")

    # 2. Positive + 7 planted negative controls in isolated temp dirs
    controls = {}
    with tempfile.TemporaryDirectory() as td:
        root = pathlib.Path(td)

        # Comment-stripping positive control
        d_clean = root / "clean"
        d_clean.mkdir()
        (d_clean / "Clean.lean").write_text(
            "/-! Zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`. -/\n"
            "/-- Reflexive addition identity. -/\n"
            "theorem add_zero_clean (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            encoding="utf-8",
        )
        r_clean = ba.audit_repo(d_clean)
        if r_clean["verdict"] != "AUDIT_PASS" or r_clean["hard_escapes"] != 0:
            fail(f"Comment-strip positive control failed: {r_clean}")
        controls["comment_strip_no_fp"] = True

        # Planted hard escapes: sorry, admit, axiom, native_decide
        d_esc = root / "escapes"
        d_esc.mkdir()
        (d_esc / "Escapes.lean").write_text(
            "axiom bad_ax : False\n"
            "theorem t_sorry (n : Nat) : n = n := by sorry\n"
            "theorem t_admit (n : Nat) : n = n := by admit\n"
            "theorem t_native : 2 + 2 = 4 := by native_decide\n",
            encoding="utf-8",
        )
        r_esc = ba.audit_repo(d_esc)
        found_esc = {e["kind"] for e in r_esc["files"][0]["escapes"]}
        for k in ("axiom", "sorry", "admit", "native_decide"):
            if k not in found_esc:
                fail(f"Planted escape {k} not detected: {found_esc}")
            controls[f"planted_{k}_caught"] = True
        if r_esc["verdict"] != "AUDIT_FAIL":
            fail("Planted escapes did not trigger AUDIT_FAIL")

        # Planted semantic-fidelity smells: : True, False ->, constant rfl
        d_vac = root / "vacuous"
        d_vac.mkdir()
        (d_vac / "Vacuous.lean").write_text(
            "/-- Vacuous true. -/\n"
            "theorem v_true (n : Nat) : True := trivial\n"
            "/-- Vacuous false premise. -/\n"
            "theorem v_false : False → 1 = 2 := fun h => False.elim h\n"
            "/-- Constant rfl tautology. -/\n"
            "theorem v_rfl : 0 = 0 := rfl\n",
            encoding="utf-8",
        )
        r_vac = ba.audit_repo(d_vac)
        found_sm = {s["kind"] for s in r_vac["files"][0]["smells"]}
        for k in ("vacuous_true_conclusion", "vacuous_false_premise", "constant_rfl_tautology"):
            if k not in found_sm:
                fail(f"Planted smell {k} not detected: {found_sm}")
            controls[f"planted_{k}_caught"] = True
        if r_vac["verdict"] != "AUDIT_FAIL":
            fail("Planted vacuous theorems did not trigger AUDIT_FAIL")

    out = {
        "status": "VERIFY_PASS",
        "self_audit": {
            "verdict": self_rep["verdict"],
            "theorems": self_rep["total_theorems_and_lemmas"],
            "doc_coverage_pct": self_rep["doc_coverage_pct"],
            "receipt_sha256": self_rep["receipt_sha256"],
        },
        "controls_passed": len(controls),
        "controls": controls,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
