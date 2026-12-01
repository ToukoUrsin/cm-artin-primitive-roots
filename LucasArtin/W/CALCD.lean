/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
LCALC (port of `PiArtin/W/CALC.lean` to the parameters `(P, Q)`, 1 December 2026): the root calculus
for the torus field `M_q = TorusField P Q q`, `q` an odd prime.  The field-independent calculus is in
`CALCA` (casts, Lucas sequences as power sums), `CALCB` (statements at one root) and `CALCC` (all
roots from two roots); this file translates `aeval` over `ℤ` and `ℚ` into `eval` over the field.

`LCALC_torusCalc_of` proves `TorusCalc P Q` from `NonDeg P Q` and `U_n ≠ 0` for `n ≠ 0`.
-/
import LucasArtin.W.CALCC

open Polynomial

namespace LucasArtin

section translate

variable {F : Type*} [Field F]

theorem LCALC_aeval_divPolyZ [Algebra ℤ F] (P Q : ℤ) (k : ℕ) (x : F) :
    aeval x (divPolyZ P Q (k + 2)) =
      eval x (dickson 1 ((Q : F) ^ 2) (k + 2)) - ((P : F) ^ 2 - 2 * (Q : F)) * (Q : F) ^ (k + 1) := by
  rw [divPolyZ, map_sub, aeval_C, CircleArtin.CCALC_aeval_dickson,
    show k + 2 - 1 = k + 1 from rfl]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, LCALC_cast_vv]

theorem LCALC_aeval_auxPolyZ [Algebra ℤ F] (P Q : ℤ) (k : ℕ) (x : F) :
    aeval x (auxPolyZ P Q (k + 2)) =
      eval x (dickson 1 (Q : F) (k + 2)) - (Q : F) * ((lucasV P Q k : ℤ) : F) := by
  rw [auxPolyZ, map_sub, aeval_C, CircleArtin.CCALC_aeval_dickson,
    show k + 2 - 2 = k from rfl]
  simp only [eq_intCast, Int.cast_mul]

theorem LCALC_aeval_derivative_divPolyZ [Algebra ℤ F] (P Q : ℤ) (k : ℕ) (x : F) :
    aeval x (derivative (divPolyZ P Q (k + 2))) =
      ((k + 2 : ℕ) : F) * eval x (dickson 2 ((Q : F) ^ 2) (k + 1)) := by
  have h : derivative (dickson 1 (Q ^ 2) (k + 2)) =
      ((k + 2 : ℕ) : ℤ[X]) * dickson 2 (Q ^ 2) (k + 1) :=
    CircleArtin.CCALC_derivative_dickson_one (Q ^ 2) (k + 1)
  rw [divPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CircleArtin.CCALC_aeval_dickson, eq_intCast, Int.cast_pow]

theorem LCALC_aeval_derivative_auxPolyZ [Algebra ℤ F] (P Q : ℤ) (k : ℕ) (x : F) :
    aeval x (derivative (auxPolyZ P Q (k + 2))) =
      ((k + 2 : ℕ) : F) * eval x (dickson 2 (Q : F) (k + 1)) := by
  have h : derivative (dickson 1 Q (k + 2)) =
      ((k + 2 : ℕ) : ℤ[X]) * dickson 2 Q (k + 1) :=
    CircleArtin.CCALC_derivative_dickson_one Q (k + 1)
  rw [auxPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CircleArtin.CCALC_aeval_dickson, eq_intCast]

theorem LCALC_aeval_E2 [Algebra ℚ F] (Q : ℤ) (j : ℕ) (x : F) :
    aeval x (dickson 2 ((Q : ℚ) ^ 2) j) = eval x (dickson 2 ((Q : F) ^ 2) j) := by
  rw [CircleArtin.CCALC_aeval_dickson, map_pow, map_intCast]

theorem LCALC_aeval_E1 [Algebra ℚ F] (Q : ℤ) (j : ℕ) (x : F) :
    aeval x (dickson 2 (Q : ℚ) j) = eval x (dickson 2 (Q : F) j) := by
  rw [CircleArtin.CCALC_aeval_dickson, map_intCast]

end translate

theorem LCALC_root {P Q : ℤ} {k : ℕ} {x : TorusField P Q (k + 2)}
    (hx : aeval x (divPolyZ P Q (k + 2)) = 0) :
    eval x (dickson 1 ((Q : TorusField P Q (k + 2)) ^ 2) (k + 2)) =
      ((P : TorusField P Q (k + 2)) ^ 2 - 2 * (Q : TorusField P Q (k + 2))) * (Q : TorusField P Q (k + 2)) ^ (k + 1) := by
  rw [LCALC_aeval_divPolyZ] at hx
  exact sub_eq_zero.mp hx

theorem LCALC_calcAt {P Q : ℤ} (hg : NonDeg P Q) (k : ℕ) (hU : lucasU P Q k ≠ 0)
    (x : TorusField P Q (k + 2)) (hx : aeval x (divPolyZ P Q (k + 2)) = 0) :
    TorusCalcAt P Q (k + 2) x := by
  have h := LCALC_at hg k hU x (LCALC_root hx)
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  have e3 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  have hd : dOf P Q (k + 2) x = LCALC_d P Q k x := by
    simp only [dOf, LCALC_d, e1, LCALC_aeval_E2, LCALC_cast_disc]
  have ht : tOf P Q (k + 2) x = LCALC_t P Q k x := by
    simp only [tOf, LCALC_t, hd]
  constructor
  · simp only [e1, LCALC_aeval_E2]
    exact h.den_ne
  · rw [ht, LCALC_aeval_auxPolyZ, h.aux_root, sub_self]
  · simp only [e1, ht, LCALC_aeval_E1]
    exact h.den_ne'
  · simp only [e1, e2, ht, LCALC_aeval_E1, LCALC_cast_disc]
    exact h.x_eq
  · rw [LCALC_aeval_derivative_divPolyZ, e3, mul_pow, LCALC_cast_disc]
    linear_combination ((k + 2 : ℕ) : TorusField P Q (k + 2)) ^ 2 * h.deriv_sq
  · rw [ht, LCALC_aeval_derivative_auxPolyZ, e2, mul_pow, LCALC_cast_disc]
    linear_combination ((k + 2 : ℕ) : TorusField P Q (k + 2)) ^ 2 * h.deriv_sq'

/-- The root calculus for `M_q`, `q` an odd prime, given that `U_n ≠ 0` for `n ≠ 0`. -/
theorem LCALC_torusCalc_of (P Q : ℤ) (h : NonDeg P Q)
    (hU : ∀ n : ℕ, n ≠ 0 → lucasU P Q n ≠ 0) : TorusCalc P Q := by
  intro q hq hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hUk : lucasU P Q k ≠ 0 := hU k (by omega)
  refine ⟨fun x hx => LCALC_calcAt h k hUk x hx, ?_⟩
  intro x x' r hx hx' hne hr
  have hmem := LCALC_root_mem h
    (IntermediateField.adjoin ℚ ({x, x'} : Set (TorusField P Q (k + 2)))).toSubfield hq
    (LCALC_root hx) (LCALC_root hx') (LCALC_root hr) hne
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact hmem

end LucasArtin

#print axioms LucasArtin.LCALC_torusCalc_of
