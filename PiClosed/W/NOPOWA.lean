/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

NOPOWA (part DNOPOW, 1 December 2026): helpers for `PiClosed.noOddRoot`.
In a field `F` of characteristic zero with `I² = -1`, `π = m + n I`, `π̄ = m - n I`, `ℓ = π π̄`:
if `b^q π̄ = π` (`q` an odd prime) then `t = π̄ b + π b⁻¹` is a root of `auxPolyZ m n q`
(`= D_q(X, ℓ) - 2 ℓ Re π^(q-2)`, irreducible of degree `q` over `ℚ`), hence `[F : ℚ] > 2`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.CALC
import PiArtin.W.DEGA
import PiClosed.Interfaces

open Polynomial IntermediateField

namespace PiClosed

open PiArtin

/-- A square root of `-1` in a field of characteristic zero is a primitive 4th root of unity. -/
theorem DNOPOW_prim4 {L : Type*} [Field L] [CharZero L] {I : L} (hI : I ^ 2 = -1) :
    IsPrimitiveRoot I 4 := by
  have h4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI
  refine IsPrimitiveRoot.mk_of_lt I (by norm_num) h4 ?_
  intro l hl0 hl4 hl
  have h2 : (2 : L) = 0 := by
    interval_cases l
    · linear_combination (-(I + 1)) * hl + hI
    · linear_combination hI - hl
    · linear_combination (I - 1) * hl + (-I ^ 2 + I + 1) * hI
  exact two_ne_zero h2

/-- `(m + n I)(m - n I) = m² + n²`. -/
theorem DNOPOW_norm {F : Type*} [Field F] (m n : ℤ) {I : F} (hI : I ^ 2 = -1) :
    ((m : F) + (n : F) * I) * ((m : F) - (n : F) * I) = (m : F) ^ 2 + (n : F) ^ 2 := by
  linear_combination -(n : F) ^ 2 * hI

theorem DNOPOW_add_ne {F : Type*} [Field F] [CharZero F] {m n : ℤ} (h : Good m n) {I : F}
    (hI : I ^ 2 = -1) : (m : F) + (n : F) * I ≠ 0 := fun h0 =>
  PCALC_L_ne h F (by rw [← DNOPOW_norm m n hI, h0, zero_mul])

theorem DNOPOW_sub_ne {F : Type*} [Field F] [CharZero F] {m n : ℤ} (h : Good m n) {I : F}
    (hI : I ^ 2 = -1) : (m : F) - (n : F) * I ≠ 0 := fun h0 =>
  PCALC_L_ne h F (by rw [← DNOPOW_norm m n hI, h0, mul_zero])

theorem DNOPOW_ring {F : Type*} [Field F] (k : ℕ) {P Pb L b c A B I : F}
    (hb : b ^ (k + 2) * Pb = P) (hc : c ^ (k + 2) * P = Pb) (hprod : P * Pb = L)
    (e1 : P ^ k = A + B * I) (e2 : Pb ^ k = A - B * I) :
    (Pb * b) ^ (k + 2) + (P * c) ^ (k + 2) - 2 * L * A = 0 := by
  rw [mul_pow, mul_pow]
  linear_combination Pb ^ (k + 1) * hb + Pb ^ k * hprod + L * e2 +
    P ^ (k + 1) * hc + P ^ k * hprod + L * e1

/-- If `b^(k+2) π̄ = π` then `t = π̄ b + π b⁻¹` is a root of `auxPolyZ m n (k+2)`:
`D_(k+2)(t, ℓ) = (π̄ b)^(k+2) + (π b⁻¹)^(k+2) = ℓ (π̄^k + π^k) = 2 ℓ Re π^k`. -/
theorem DNOPOW_aux_root {m n : ℤ} (h : Good m n) (k : ℕ) {F : Type*} [Field F] [CharZero F]
    {I : F} (hI : I ^ 2 = -1) (b : F)
    (hb : b ^ (k + 2) * ((m : F) - (n : F) * I) = (m : F) + (n : F) * I) :
    aeval (((m : F) - (n : F) * I) * b + ((m : F) + (n : F) * I) * b⁻¹)
      (auxPolyZ m n (k + 2)) = 0 := by
  have hprod := DNOPOW_norm m n hI
  have hP := DNOPOW_add_ne h hI
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_mul] at hb
    exact hP hb.symm
  have hinv : b⁻¹ ^ (k + 2) * b ^ (k + 2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hb0, one_pow]
  have hc : b⁻¹ ^ (k + 2) * ((m : F) + (n : F) * I) = (m : F) - (n : F) * I := by
    rw [← hb, ← mul_assoc, hinv, one_mul]
  have huv : (((m : F) - (n : F) * I) * b) * (((m : F) + (n : F) * I) * b⁻¹) =
      (m : F) ^ 2 + (n : F) ^ 2 := by
    rw [← hprod]
    have : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
    linear_combination ((m : F) - (n : F) * I) * ((m : F) + (n : F) * I) * this
  have e1 := PCALC_gaussPow_add m n I hI k
  have e2 := PCALC_gaussPow_sub m n I hI k
  rw [PCALC_aeval_auxPolyZ, CircleArtin.CDEG_dickson_one_eval _ _ _ huv]
  exact DNOPOW_ring k hb hc hprod e1 e2

/-- `(m + n I)/(m - n I)` is not a `q`-th power in a field of degree `≤ 2` over `ℚ`
(`q` an odd prime): `t` has degree `q` over `ℚ`. -/
theorem DNOPOW_no_root_small {m n : ℤ} (h : Good m n) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F ≤ 2) {I : F} (hI : I ^ 2 = -1) (b : F) :
    b ^ q * ((m : F) - (n : F) * I) ≠ (m : F) + (n : F) * I := by
  intro hb
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hA : ¬ ell m n ∣ (gaussPow m n (k + 2 - 2)).1 := by
    rw [show k + 2 - 2 = k from rfl]
    exact (PCALC_gaussPow_not_dvd h k (by omega)).1
  have ht := DNOPOW_aux_root h k hI b hb
  have hdeg := PDEG_aux_minpoly m n h hq hq2 hA _ ht
  have hdvd := minpoly.degree_dvd (K := ℚ)
    (IsIntegral.of_finite ℚ (((m : F) - (n : F) * I) * b + ((m : F) + (n : F) * I) * b⁻¹))
  rw [hdeg] at hdvd
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- `[ℚ(I) : ℚ] ≤ 2` for `I² = -1`. -/
theorem DNOPOW_finrank_le {K : Type*} [Field K] [CharZero K] {I : K} (hI : I ^ 2 = -1) :
    Module.finrank ℚ ℚ⟮I⟯ ≤ 2 := by
  have hroot : aeval I (X ^ 2 + C 1 : ℚ[X]) = 0 := by simp [hI]
  have hmon : (X ^ 2 + C 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have hint : IsIntegral ℚ I := ⟨_, hmon, hroot⟩
  rw [adjoin.finrank hint]
  have := natDegree_le_of_dvd (minpoly.dvd ℚ I hroot) hmon.ne_zero
  rwa [natDegree_X_pow_add_C] at this

end PiClosed

#print axioms PiClosed.DNOPOW_no_root_small
#print axioms PiClosed.DNOPOW_finrank_le
