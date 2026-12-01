/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
PCALC (port of `CircleArtin/W/CCALC.lean` to `π = m + n i`, 30 November 2026): the root calculus
for the circle field `M_q = CircleField m n q`, `q` an odd prime
(`PiArtin.circleCalc : Good m n → CircleCalc m n`).  The field-independent calculus is in `CALCA`
(casts, `gaussPow`), `CALCB` (statements at one root) and `CALCC` (all roots from two roots); this
file translates `aeval` over `ℤ` and `ℚ` into `eval` over the field.
-/
import PiArtin.W.CALCC

open Polynomial

namespace PiArtin

section translate

variable {F : Type*} [Field F]

theorem PCALC_aeval_divPolyZ [Algebra ℤ F] (m n : ℤ) (k : ℕ) (x : F) :
    aeval x (divPolyZ m n (k + 2)) =
      eval x (dickson 1 (((m : F) ^ 2 + (n : F) ^ 2) ^ 2) (k + 2)) - 2 * ((m : F) ^ 2 - (n : F) ^ 2) * ((m : F) ^ 2 + (n : F) ^ 2) ^ (k + 1) := by
  rw [divPolyZ, map_sub, aeval_C, CircleArtin.CCALC_aeval_dickson,
    show k + 2 - 1 = k + 1 from rfl]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PCALC_cast_ell,
    PCALC_cast_reA]

theorem PCALC_aeval_auxPolyZ [Algebra ℤ F] (m n : ℤ) (k : ℕ) (x : F) :
    aeval x (auxPolyZ m n (k + 2)) =
      eval x (dickson 1 ((m : F) ^ 2 + (n : F) ^ 2) (k + 2)) - 2 * ((m : F) ^ 2 + (n : F) ^ 2) * ((gaussPow m n k).1 : F) := by
  rw [auxPolyZ, map_sub, aeval_C, CircleArtin.CCALC_aeval_dickson,
    show k + 2 - 2 = k from rfl]
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, PCALC_cast_ell]

theorem PCALC_aeval_derivative_divPolyZ [Algebra ℤ F] (m n : ℤ) (k : ℕ) (x : F) :
    aeval x (derivative (divPolyZ m n (k + 2))) =
      ((k + 2 : ℕ) : F) * eval x (dickson 2 (((m : F) ^ 2 + (n : F) ^ 2) ^ 2) (k + 1)) := by
  have h : derivative (dickson 1 (ell m n ^ 2) (k + 2)) =
      ((k + 2 : ℕ) : ℤ[X]) * dickson 2 (ell m n ^ 2) (k + 1) :=
    CircleArtin.CCALC_derivative_dickson_one (ell m n ^ 2) (k + 1)
  rw [divPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CircleArtin.CCALC_aeval_dickson, eq_intCast, Int.cast_pow, PCALC_cast_ell]

theorem PCALC_aeval_derivative_auxPolyZ [Algebra ℤ F] (m n : ℤ) (k : ℕ) (x : F) :
    aeval x (derivative (auxPolyZ m n (k + 2))) =
      ((k + 2 : ℕ) : F) * eval x (dickson 2 ((m : F) ^ 2 + (n : F) ^ 2) (k + 1)) := by
  have h : derivative (dickson 1 (ell m n) (k + 2)) =
      ((k + 2 : ℕ) : ℤ[X]) * dickson 2 (ell m n) (k + 1) :=
    CircleArtin.CCALC_derivative_dickson_one (ell m n) (k + 1)
  rw [auxPolyZ, derivative_sub, derivative_C, sub_zero, h, map_mul, map_natCast,
    CircleArtin.CCALC_aeval_dickson, eq_intCast, PCALC_cast_ell]

theorem PCALC_aeval_E2 [Algebra ℚ F] (m n : ℤ) (j : ℕ) (x : F) :
    aeval x (dickson 2 ((ell m n : ℚ) ^ 2) j) = eval x (dickson 2 (((m : F) ^ 2 + (n : F) ^ 2) ^ 2) j) := by
  rw [CircleArtin.CCALC_aeval_dickson, map_pow, map_intCast, PCALC_cast_ell]

theorem PCALC_aeval_E1 [Algebra ℚ F] (m n : ℤ) (j : ℕ) (x : F) :
    aeval x (dickson 2 (ell m n : ℚ) j) = eval x (dickson 2 ((m : F) ^ 2 + (n : F) ^ 2) j) := by
  rw [CircleArtin.CCALC_aeval_dickson, map_intCast, PCALC_cast_ell]

end translate

theorem PCALC_root {m n : ℤ} {k : ℕ} {x : CircleField m n (k + 2)}
    (hx : aeval x (divPolyZ m n (k + 2)) = 0) :
    eval x (dickson 1 (((m : CircleField m n (k + 2)) ^ 2 + (n : CircleField m n (k + 2)) ^ 2) ^ 2) (k + 2)) =
      2 * ((m : CircleField m n (k + 2)) ^ 2 - (n : CircleField m n (k + 2)) ^ 2) * ((m : CircleField m n (k + 2)) ^ 2 + (n : CircleField m n (k + 2)) ^ 2) ^ (k + 1) := by
  rw [PCALC_aeval_divPolyZ] at hx
  exact sub_eq_zero.mp hx

theorem PCALC_calcAt {m n : ℤ} (hg : Good m n) (k : ℕ) (hB : (gaussPow m n k).2 ≠ 0)
    (x : CircleField m n (k + 2)) (hx : aeval x (divPolyZ m n (k + 2)) = 0) :
    CircleCalcAt m n (k + 2) x := by
  have h := PCALC_at hg k hB x (PCALC_root hx)
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  have e3 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  have hd : dOf m n (k + 2) x = PCALC_d m n k x := by
    simp only [dOf, PCALC_d, e1, PCALC_aeval_E2]
    simp only [PCALC_cast_ell, PCALC_cast_imB]
  have ht : tOf m n (k + 2) x = PCALC_t m n k x := by
    simp only [tOf, PCALC_t, hd, PCALC_cast_ell]
  constructor
  · simp only [e1, PCALC_aeval_E2]
    exact h.den_ne
  · rw [ht, PCALC_aeval_auxPolyZ, h.aux_root, sub_self]
  · simp only [e1, ht, PCALC_aeval_E1]
    exact h.den_ne'
  · simp only [e1, e2, ht, PCALC_aeval_E1]
    simp only [PCALC_cast_ell]
    exact h.x_eq
  · rw [PCALC_aeval_derivative_divPolyZ, e3, mul_pow, PCALC_cast_ell, PCALC_cast_imB]
    linear_combination ((k + 2 : ℕ) : CircleField m n (k + 2)) ^ 2 * h.deriv_sq
  · rw [ht, PCALC_aeval_derivative_auxPolyZ, e2, mul_pow, PCALC_cast_ell]
    linear_combination ((k + 2 : ℕ) : CircleField m n (k + 2)) ^ 2 * h.deriv_sq'

/-- The root calculus for `M_q`, `q` an odd prime. -/
theorem circleCalc (m n : ℤ) (h : Good m n) : CircleCalc m n := by
  intro q hq hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hnd := PCALC_gaussPow_not_dvd h k (by omega)
  have hB : (gaussPow m n k).2 ≠ 0 := fun h0 => hnd.2 (h0 ▸ dvd_zero _)
  have e2 : k + 2 - 2 = k := rfl
  refine ⟨?_, ?_, fun x hx => PCALC_calcAt h k hB x hx, ?_⟩
  · rw [e2]
    exact hnd.1
  · rw [e2]
    exact hnd.2
  · intro x x' r hx hx' hne hr
    have hmem := PCALC_root_mem h
      (IntermediateField.adjoin ℚ ({x, x'} : Set (CircleField m n (k + 2)))).toSubfield hq
      (PCALC_root hx) (PCALC_root hx') (PCALC_root hr) hne
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hmem

end PiArtin

#print axioms PiArtin.circleCalc
