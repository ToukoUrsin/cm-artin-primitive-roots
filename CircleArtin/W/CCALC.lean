/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CCALC: the root calculus for the circle field `M_q = CircleField q`, `q` an odd prime
(`CircleArtin.circleCalc : CircleCalc`).  The field-independent calculus is in `CCALCA` (Dickson
identities), `CCALCB` (statements at one root) and `CCALCC` (all roots from two roots); this file
translates `aeval` over `ℤ` and `ℚ` into `eval` over the field.
-/
import CircleArtin.W.CCALCC

open Polynomial

namespace CircleArtin

section translate

variable {L : Type*} [Field L]

theorem CCALC_aeval_divPolyZ [Algebra ℤ L] (m : ℕ) (x : L) :
    aeval x (divPolyZ (m + 2)) = eval x (dickson 1 (25 : L) (m + 2)) - 6 * 5 ^ (m + 1) := by
  rw [divPolyZ, map_sub, aeval_C, CCALC_aeval_dickson, map_ofNat, map_mul, map_pow, map_ofNat,
    map_ofNat, show m + 2 - 1 = m + 1 from rfl]

theorem CCALC_aeval_auxPolyZ [Algebra ℤ L] (m : ℕ) (x : L) :
    aeval x (auxPolyZ (m + 2)) =
      eval x (dickson 1 (5 : L) (m + 2)) - 10 * ((gaussPow m).1 : L) := by
  rw [auxPolyZ, map_sub, aeval_C, CCALC_aeval_dickson, map_ofNat, map_mul, map_ofNat,
    eq_intCast, show m + 2 - 2 = m from rfl]

theorem CCALC_aeval_derivative_divPolyZ [Algebra ℤ L] (m : ℕ) (x : L) :
    aeval x (derivative (divPolyZ (m + 2))) =
      ((m + 2 : ℕ) : L) * eval x (dickson 2 (25 : L) (m + 1)) := by
  have h : derivative (dickson 1 (25 : ℤ) (m + 2)) =
      ((m + 2 : ℕ) : ℤ[X]) * dickson 2 (25 : ℤ) (m + 1) :=
    CCALC_derivative_dickson_one (25 : ℤ) (m + 1)
  rw [divPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CCALC_aeval_dickson, map_ofNat]

theorem CCALC_aeval_derivative_auxPolyZ [Algebra ℤ L] (m : ℕ) (x : L) :
    aeval x (derivative (auxPolyZ (m + 2))) =
      ((m + 2 : ℕ) : L) * eval x (dickson 2 (5 : L) (m + 1)) := by
  have h : derivative (dickson 1 (5 : ℤ) (m + 2)) =
      ((m + 2 : ℕ) : ℤ[X]) * dickson 2 (5 : ℤ) (m + 1) :=
    CCALC_derivative_dickson_one (5 : ℤ) (m + 1)
  rw [auxPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CCALC_aeval_dickson, map_ofNat]

theorem CCALC_aeval_E25 [Algebra ℚ L] (n : ℕ) (x : L) :
    aeval x (dickson 2 (25 : ℚ) n) = eval x (dickson 2 (25 : L) n) := by
  rw [CCALC_aeval_dickson, map_ofNat]

theorem CCALC_aeval_E5 [Algebra ℚ L] (n : ℕ) (x : L) :
    aeval x (dickson 2 (5 : ℚ) n) = eval x (dickson 2 (5 : L) n) := by
  rw [CCALC_aeval_dickson, map_ofNat]

end translate

theorem CCALC_root {m : ℕ} {x : CircleField (m + 2)} (hx : aeval x (divPolyZ (m + 2)) = 0) :
    eval x (dickson 1 (25 : CircleField (m + 2)) (m + 2)) = 6 * 5 ^ (m + 1) := by
  rw [CCALC_aeval_divPolyZ] at hx
  exact sub_eq_zero.mp hx

theorem CCALC_calcAt (m : ℕ) (hB : (gaussPow m).2 ≠ 0) (x : CircleField (m + 2))
    (hx : aeval x (divPolyZ (m + 2)) = 0) : CircleCalcAt (m + 2) x := by
  have h := CCALC_at m hB x (CCALC_root hx)
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 2 - 2 = m := rfl
  have e3 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  have hd : dOf (m + 2) x = CCALC_d m x := by
    simp only [dOf, CCALC_d, e1, CCALC_aeval_E25]
  have ht : tOf (m + 2) x = CCALC_t m x := by
    simp only [tOf, CCALC_t, hd]
  constructor
  · simp only [e1, CCALC_aeval_E25]
    exact h.den_ne
  · rw [ht, CCALC_aeval_auxPolyZ, h.aux_root, sub_self]
  · simp only [e1, ht, CCALC_aeval_E5]
    exact h.den_ne'
  · simp only [e1, e2, ht, CCALC_aeval_E5]
    exact h.x_eq
  · rw [CCALC_aeval_derivative_divPolyZ, e3, mul_pow]
    linear_combination ((m + 2 : ℕ) : CircleField (m + 2)) ^ 2 * h.deriv_sq
  · rw [ht, CCALC_aeval_derivative_auxPolyZ, e2, mul_pow]
    linear_combination ((m + 2 : ℕ) : CircleField (m + 2)) ^ 2 * h.deriv_sq'

/-- The root calculus for `M_q`, `q` an odd prime. -/
theorem circleCalc : CircleCalc := by
  intro q hq hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hnd := CCALC_gaussPow_not_dvd m (by omega)
  have hB : (gaussPow m).2 ≠ 0 := fun h0 => hnd.2 (h0 ▸ dvd_zero _)
  have e2 : m + 2 - 2 = m := rfl
  refine ⟨?_, ?_, fun x hx => CCALC_calcAt m hB x hx, ?_⟩
  · rw [e2]
    exact hnd.1
  · rw [e2]
    exact hnd.2
  · intro x x' r hx hx' hne hr
    have hmem := CCALC_root_mem
      (IntermediateField.adjoin ℚ ({x, x'} : Set (CircleField (m + 2)))).toSubfield hq
      (CCALC_root hx) (CCALC_root hx') (CCALC_root hr) hne
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hmem

end CircleArtin

#print axioms CircleArtin.circleCalc
