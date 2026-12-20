#!/usr/bin/env bash
# Independent external kernel verification (Spec.lean match + leanexport + Nanoda)
# for BOTH PG(2,3) (`lean-pg23`, `Erdos19`) and AG(2,3) (`lean-ag23`, `Erdos19AG23`).
#
# Usage:
#   ./verify_nanoda.sh              # runs Spec.lean match for both packages + Nanoda if installed
#   NANODA_BIN=/path/to/nanoda_bin LEANEXPORT_BIN=/path/to/lean4export ./verify_nanoda.sh

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Standalone Spec.lean match check for PG(2,3) (Erdos19) ==="
cat > "$TMP_DIR/CheckPG23.lean" <<'EOF'
import Spec
import Erdos19

theorem erdos19_pg23_spec_match : Erdos19Spec.Statement :=
  Erdos19.exact_chromatic_index

#print axioms erdos19_pg23_spec_match
EOF

(cd "$ROOT_DIR/lean-pg23" && lake build >/dev/null)
PG23_PATH="$(cd "$ROOT_DIR/lean-pg23" && lake env printenv LEAN_PATH)"
(cd "$ROOT_DIR/lean-pg23" && lake env lean -R "$ROOT_DIR" -o "$TMP_DIR/Spec.olean" "$ROOT_DIR/Spec.lean")
LEAN_PATH="$TMP_DIR:$PG23_PATH" lean -DwarningAsError=true "$TMP_DIR/CheckPG23.lean"
echo "PG(2,3) Spec.lean match: PASS"

echo "=== 2. Standalone Spec.lean match check for AG(2,3) (Erdos19AG23) ==="
cat > "$TMP_DIR/CheckAG23.lean" <<'EOF'
import Spec
import Erdos19AG23

theorem erdos19_ag23_spec_match : Erdos19AG23Spec.Statement :=
  Erdos19AG23.exact_chromatic_index

#print axioms erdos19_ag23_spec_match
EOF

(cd "$ROOT_DIR/lean-ag23" && lake build >/dev/null)
AG23_PATH="$(cd "$ROOT_DIR/lean-ag23" && lake env printenv LEAN_PATH)"
LEAN_PATH="$TMP_DIR:$AG23_PATH" lean -DwarningAsError=true "$TMP_DIR/CheckAG23.lean"
echo "AG(2,3) Spec.lean match: PASS"

echo "=== 3. Optional external kernel check via lean4export + Nanoda ==="
LEANEXPORT_BIN="${LEANEXPORT_BIN:-$(command -v lean4export || command -v leanexport || true)}"
NANODA_BIN="${NANODA_BIN:-$(command -v nanoda_bin || command -v nanoda || true)}"

if [[ -z "$LEANEXPORT_BIN" || -z "$NANODA_BIN" ]]; then
  echo "NOTE: lean4export and/or nanoda binary not found in PATH; skipping external export check."
  echo "      Install lean4export + nanoda_bin and re-run to verify exported environments for both PG(2,3) and AG(2,3)."
  exit 0
fi

PG23_DECLS=(
  Erdos19.pg23_coordinates
  Erdos19.block_specification
  Erdos19.mem_edges_iff
  Erdos19.pg23_structure
  Erdos19.refinements_linear
  Erdos19.exact_chromatic_index
)
AG23_DECLS=(
  Erdos19AG23.ag23_coordinates
  Erdos19AG23.block_specification
  Erdos19AG23.mem_edges_iff
  Erdos19AG23.ag23_structure
  Erdos19AG23.refinements_linear
  Erdos19AG23.exact_chromatic_index
)

echo "--- Exporting & Nanoda-checking PG(2,3) (6 headline theorems) ---"
(cd "$ROOT_DIR/lean-pg23" && lake env "$LEANEXPORT_BIN" Erdos19 -- "${PG23_DECLS[@]}" > "$TMP_DIR/pg23.export")
cat > "$TMP_DIR/pg23.json" <<EOF
{"export_file_path": "$TMP_DIR/pg23.export", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
"$NANODA_BIN" "$TMP_DIR/pg23.json"

echo "--- Exporting & Nanoda-checking AG(2,3) (6 headline theorems) ---"
(cd "$ROOT_DIR/lean-ag23" && lake env "$LEANEXPORT_BIN" Erdos19AG23 -- "${AG23_DECLS[@]}" > "$TMP_DIR/ag23.export")
cat > "$TMP_DIR/ag23.json" <<EOF
{"export_file_path": "$TMP_DIR/ag23.export", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
"$NANODA_BIN" "$TMP_DIR/ag23.json"

echo "ALL NANODA CHECKS PASSED."
