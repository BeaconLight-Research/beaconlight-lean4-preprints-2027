# Sands–Sauer–Woodrow ($k=4$) — Standalone Lean 4.36.0 Disproof (`0 sorry`)

Kernel-verified standalone Lean 4.36.0 disproof of the 4-color rainbow-directed-$C_3$-free tournament variant of the Sands–Sauer–Woodrow conjecture, together with a companion PySAT (`cadical195` / CaDiCaL 1.9.5) survey for $k \in \{2, 3, 4\}$.

## Contents

- `SswFourColorWitness.lean`: 7-vertex, 21-arc, 4-colored tournament on `Fin 7` (`0` rainbow directed $C_3$, `13` transitive rainbow triangles — unavoidable by Shen 1988) proved in core Lean 4 (zero Mathlib imports) to admit **neither** a monochromatic-reachability root (`no_monochromatic_root`) **nor** a monochromatic-reachability sink (`no_monochromatic_sink`).
- `main.tex` / `main.pdf`: Preprint detailing the explicit witness, Lean 4.36.0 theorem statements, SHA-256 integrity audit, Shen (1988) distinction, exact $k=4$ SAT minimality check ($n=5$ `UNSAT`, $n=6$ `SAT`), and $k=3$ circulant/general SAT survey.

## Verification

```bash
shasum -a 256 SswFourColorWitness.lean
# 4c20046a8910a449e28441d3971c8407516a4e84c5e7534d2d9b1274e2c1f24e  SswFourColorWitness.lean

lean SswFourColorWitness.lean
# 'SswFourColorWitness.ssw_four_color_counterexample' depends on axioms: [propext, Quot.sound]
```

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean 4 core axioms only.
