/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LCALC (port of `PiArtin/W/CALC.lean` to the parameters `(P, Q)`, 1 December 2026): the piece
`LucasArtin.torusCalc : NonDeg P Q → TorusCalc P Q`, the root calculus for the torus field
`M_q = TorusField P Q q`, `q` an odd prime.

The calculus is in `CALCA`–`CALCD` (`LCALC_torusCalc_of`, under the hypothesis `U_n ≠ 0` for
`n ≠ 0`); the hypothesis is `lucasU_ne_zero` of part LSPLIT (`LucasArtin/W/UNZ.lean`).
-/
import LucasArtin.W.CALCD
import LucasArtin.W.UNZ

namespace LucasArtin

/-- The root calculus for `M_q`, `q` an odd prime. -/
theorem torusCalc (P Q : ℤ) (h : NonDeg P Q) : TorusCalc P Q :=
  LCALC_torusCalc_of P Q h (fun _ hn => lucasU_ne_zero P Q h hn)

end LucasArtin

#print axioms LucasArtin.torusCalc
