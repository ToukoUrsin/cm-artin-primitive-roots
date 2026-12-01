/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

TWICE (part DTWICE, 1 December 2026): `PiClosed.gaussDegreeTwice`, `[K_k : ℚ] = 2 [M_k : ℚ]` for
every `k ≠ 0`, `K_k = GaussField m n k` (splitting field of `Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)`),
`M_k = CircleField m n k` (splitting field of `D_k(X, ℓ²) - 2 A ℓ^(k-1)`).

Both fields are embedded in `ℂ` (images `K`, `F`).  As in `PiArtin/W/GDEG.lean` (from which the set-up
of the main proof is adapted; changed 1 December 2026: all `k ≠ 0` instead of primes, and the upper
bound `K ≤ F(i)` is added): `F ≤ K`, `i ∈ K`, `i ∉ F` (`F` is totally real).  New here: every complex
root `y` of the Kummer polynomial lies in `F(i)`, because `x = y + ℓ²/y` is a root of the division
polynomial and `E_(k-1)(x, ℓ²) (y - ℓ²/y) = y^k - (ℓ²/y)^k = ± 2 B ℓ^(k-1) i ≠ 0`.  Hence `K = F(i)`
and `[K : F] = deg minpoly_F(i) = 2`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic
import PiArtin.W.FIELD
import PiArtin.W.GFIELDA
import PiArtin.W.GDEG
import PiArtin.W.ROOTSA
import CircleArtin.W.CCALCA
import PiClosed.Interfaces

open Polynomial NumberField

namespace PiClosed

open PiArtin

/-- The values of the Dickson polynomials `E_n(·, a)` at a point of a subfield lie in the subfield. -/
theorem DTWICE_dickson_two_mem {L : Type*} [Field L] (S : Subfield L) (a x : L) (ha : a ∈ S)
    (hx : x ∈ S) : ∀ n : ℕ, (dickson 2 a n).eval x ∈ S
  | 0 => by
    have h0 : (dickson 2 a 0).eval x = 1 := by
      simp only [dickson_zero, eval_sub, eval_ofNat, Nat.cast_ofNat]
      norm_num
    rw [h0]
    exact one_mem S
  | 1 => by
    simp only [dickson_one, eval_X]
    exact hx
  | n + 2 => by
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C]
    exact sub_mem (mul_mem hx (DTWICE_dickson_two_mem S a x ha hx (n + 1)))
      (mul_mem ha (DTWICE_dickson_two_mem S a x ha hx n))

/-- `divPoly m n k ≠ 0` for `k ≠ 0`. -/
theorem DTWICE_divPoly_ne_zero (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : divPoly m n k ≠ 0 := by
  rw [divPoly, ROOTS_map_divPolyZ]
  exact ROOTS_divPoly_ne_zero _ _ k hk

/-- A subfield of `ℂ` that contains `i` and the complex roots of `divPoly m n k` contains the complex
roots of `kumPoly m n k`. -/
theorem DTWICE_root_mem (m n : ℤ) (h : Good m n) (k : ℕ) (hk : k ≠ 0) (S : Subfield ℂ)
    (hI : Complex.I ∈ S) (hS : ∀ x : ℂ, aeval x (divPoly m n k) = 0 → x ∈ S) (y : ℂ)
    (hy : aeval y (kumPoly m n k) = 0) : y ∈ S := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
  have hl : ((ell m n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.ell_ne_zero
  have hB : ((imB m n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.B_ne_zero
  have hAB : ((reA m n : ℤ) : ℂ) ^ 2 + ((imB m n : ℤ) : ℂ) ^ 2 = ((ell m n : ℤ) : ℂ) ^ 2 := by
    exact_mod_cast PiArtin.A_sq_add_B_sq m n
  have hy0 : y ≠ 0 := PFIELD_root_ne_zero_Q m n h hk hy
  have hint : ∀ z : ℤ, (z : ℂ) ∈ S := fun z => intCast_mem S z
  rw [PFIELD_kumPoly_aeval, Nat.add_sub_cancel] at hy
  have hyv : y * (((ell m n : ℤ) : ℂ) ^ 2 / y) = ((ell m n : ℤ) : ℂ) ^ 2 := by field_simp
  have hprod : y ^ (j + 1) * (((ell m n : ℤ) : ℂ) ^ 2 / y) ^ (j + 1) =
      (((ell m n : ℤ) : ℂ) ^ 2) ^ (j + 1) := by
    rw [← mul_pow, hyv]
  have hsum : y ^ (j + 1) + (((ell m n : ℤ) : ℂ) ^ 2 / y) ^ (j + 1) =
      2 * ((reA m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j := by
    have hyk : y ^ (j + 1) ≠ 0 := pow_ne_zero _ hy0
    apply mul_left_cancel₀ hyk
    linear_combination hy + hprod
  -- `x = y + ℓ²/y` is a root of the division polynomial
  have hx : y + ((ell m n : ℤ) : ℂ) ^ 2 / y ∈ S := by
    apply hS
    rw [PFIELD_divPoly_aeval, eval_sub, eval_C, PFIELD_dickson_add _ y _ hyv, Nat.add_sub_cancel]
    linear_combination hsum
  -- `y^k - (ℓ²/y)^k = ± 2 B ℓ^(k-1) i`
  have hfac : (y ^ (j + 1) - (((ell m n : ℤ) : ℂ) ^ 2 / y) ^ (j + 1) -
        2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I) *
      (y ^ (j + 1) - (((ell m n : ℤ) : ℂ) ^ 2 / y) ^ (j + 1) +
        2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I) = 0 := by
    linear_combination (y ^ (j + 1) + (((ell m n : ℤ) : ℂ) ^ 2 / y) ^ (j + 1) +
        2 * ((reA m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j) * hsum - 4 * hprod +
      4 * (((ell m n : ℤ) : ℂ) ^ j) ^ 2 * hAB -
      4 * ((imB m n : ℤ) : ℂ) ^ 2 * (((ell m n : ℤ) : ℂ) ^ j) ^ 2 * Complex.I_sq
  have hc : 2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hB) (pow_ne_zero _ hl)) Complex.I_ne_zero
  have hcS : 2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I ∈ S :=
    mul_mem (mul_mem (mul_mem (ofNat_mem S 2) (hint _)) (pow_mem (hint _) _)) hI
  have hE := CircleArtin.CCALC_dickson_two_eval (((ell m n : ℤ) : ℂ) ^ 2) y
    (((ell m n : ℤ) : ℂ) ^ 2 / y) hyv j
  have hES : (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) ∈ S :=
    DTWICE_dickson_two_mem S _ _ (pow_mem (hint _) _) hx j
  -- `y - ℓ²/y ∈ S`
  have hd : y - ((ell m n : ℤ) : ℂ) ^ 2 / y ∈ S := by
    rcases mul_eq_zero.mp hfac with h' | h'
    · have hv : (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) *
          (y - ((ell m n : ℤ) : ℂ) ^ 2 / y) =
          2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I := by
        linear_combination hE + h'
      have hE0 : (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval
          (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hv
        exact hc hv.symm
      rw [show y - ((ell m n : ℤ) : ℂ) ^ 2 / y =
        2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I /
          (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) from by
        rw [eq_div_iff hE0, mul_comm]; exact hv]
      exact div_mem hcS hES
    · have hv : (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) *
          (y - ((ell m n : ℤ) : ℂ) ^ 2 / y) =
          -(2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I) := by
        linear_combination hE + h'
      have hE0 : (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval
          (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hv
        exact hc (neg_eq_zero.mp hv.symm)
      rw [show y - ((ell m n : ℤ) : ℂ) ^ 2 / y =
        -(2 * ((imB m n : ℤ) : ℂ) * ((ell m n : ℤ) : ℂ) ^ j * Complex.I) /
          (dickson 2 (((ell m n : ℤ) : ℂ) ^ 2) j).eval (y + ((ell m n : ℤ) : ℂ) ^ 2 / y) from by
        rw [eq_div_iff hE0, mul_comm]; exact hv]
      exact div_mem (neg_mem hcS) hES
  rw [show y = (y + ((ell m n : ℤ) : ℂ) ^ 2 / y + (y - ((ell m n : ℤ) : ℂ) ^ 2 / y)) / 2 from by ring]
  exact div_mem (add_mem hx hd) (ofNat_mem S 2)

/-- Degree count: if `F ≤ K ≤ F(i)` are subfields of `ℂ` with `i ∈ K`, `i ∉ F`, then
`[K : ℚ] = 2 [F : ℚ]`. -/
theorem DTWICE_finrank (F K : IntermediateField ℚ ℂ) (hFK : F ≤ K) (hI : Complex.I ∈ K)
    (hI' : Complex.I ∉ F)
    (hK : K ≤ (IntermediateField.adjoin F {Complex.I}).restrictScalars ℚ) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ F := by
  have heq : K = (IntermediateField.adjoin F {Complex.I}).restrictScalars ℚ := by
    refine le_antisymm hK ?_
    have hle : IntermediateField.adjoin F {Complex.I} ≤ IntermediateField.extendScalars hFK := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hI
    intro x hx
    exact hle hx
  have hint : IsIntegral F Complex.I :=
    IsIntegral.of_pow two_pos (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  have hdeg : (minpoly F Complex.I).natDegree = 2 := by
    apply le_antisymm
    · have hp : (X ^ 2 + C 1 : F[X]) ≠ 0 := (monic_X_pow_add_C (1 : F) two_ne_zero).ne_zero
      have hdvd : minpoly F Complex.I ∣ (X ^ 2 + C 1 : F[X]) := by
        apply minpoly.dvd
        simp
      have := natDegree_le_of_dvd hdvd hp
      rwa [natDegree_X_pow_add_C] at this
    · rw [minpoly.two_le_natDegree_iff hint]
      rintro ⟨f, hf⟩
      apply hI'
      rw [← hf]
      exact f.2
  have h1 := IntermediateField.adjoin.finrank hint
  have h2 := Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {Complex.I})
  have h3 : Module.finrank ℚ K =
      Module.finrank ℚ ((IntermediateField.adjoin F {Complex.I}).restrictScalars ℚ) := by
    rw [← heq]
  have h4 : Module.finrank ℚ ((IntermediateField.adjoin F {Complex.I}).restrictScalars ℚ) =
      Module.finrank ℚ (IntermediateField.adjoin F {Complex.I}) := rfl
  rw [h3, h4, ← h2, h1, hdeg, mul_comm]

theorem gaussDegreeTwice (m n : ℤ) (h : PiArtin.Good m n) : GaussDegreeTwice m n := by
  intro k hk0
  have := circleTotallyReal m n h k hk0
  let σM : CircleField m n k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let σK : GaussField m n k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h1 : Algebra.adjoin ℚ ((divPoly m n k).rootSet ℂ) = σM.range :=
    IsSplittingField.adjoin_rootSet_eq_range (CircleField m n k) (divPoly m n k) σM
  have h2 : Algebra.adjoin ℚ ((kumPoly m n k).rootSet ℂ) = σK.range :=
    IsSplittingField.adjoin_rootSet_eq_range (GaussField m n k) (kumPoly m n k) σK
  -- complex roots of `kumPoly m n k` lie in the image of `K_k`
  have hroot : ∀ y : ℂ, aeval y (kumPoly m n k) = 0 → y ∈ σK.fieldRange := by
    intro y hy
    have h' : y ∈ Algebra.adjoin ℚ ((kumPoly m n k).rootSet ℂ) :=
      Algebra.subset_adjoin (mem_rootSet.mpr ⟨PFIELD_kumPoly_ne_zero m n hk0, hy⟩)
    rw [h2] at h'
    exact h'
  -- complex roots of `divPoly m n k` lie in the image of `M_k`
  have hrootM : ∀ x : ℂ, aeval x (divPoly m n k) = 0 → x ∈ σM.fieldRange := by
    intro x hx
    have h' : x ∈ Algebra.adjoin ℚ ((divPoly m n k).rootSet ℂ) :=
      Algebra.subset_adjoin (mem_rootSet.mpr ⟨DTWICE_divPoly_ne_zero m n hk0, hx⟩)
    rw [h1] at h'
    exact h'
  have hint : ∀ z : ℤ, (z : ℂ) ∈ σK.fieldRange := fun z => intCast_mem _ z
  -- the image of `M_k` lies in the image of `K_k`
  have hle : σM.fieldRange ≤ σK.fieldRange := by
    have h3 : σM.range ≤ σK.fieldRange.toSubalgebra := by
      rw [← h1, Algebra.adjoin_le_iff]
      intro x hx
      have hx0 : aeval x (divPoly m n k) = 0 := (mem_rootSet.mp hx).2
      obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = x ^ 2 - 4 * ((ell m n : ℤ) : ℂ) ^ 2 :=
        IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
      obtain ⟨-, hxy, hy⟩ := PFIELD_GDEG_root_of_root m n h k x ((x + s) / 2)
        (by linear_combination (1 / 4 : ℂ) * hs) hx0
      have hyK := hroot _ hy
      show x ∈ σK.fieldRange
      rw [hxy]
      exact add_mem hyK (div_mem (pow_mem (hint _) _) hyK)
    intro x hx
    exact h3 hx
  -- `i` lies in the image of `K_k`
  have hI : Complex.I ∈ σK.fieldRange := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    obtain ⟨y, hy, hIy⟩ := PFIELD_GDEG_exists_root m n h j
    rw [← hj] at hy
    have hyK := hroot _ hy
    rw [hIy]
    exact div_mem (sub_mem (div_mem (pow_mem hyK _) (pow_mem (hint _) _)) (hint _)) (hint _)
  -- but not in the image of the totally real field `M_k`
  have hI' : Complex.I ∉ σM.fieldRange := by
    intro hmem
    obtain ⟨t, ht⟩ := AlgHom.mem_fieldRange.mp hmem
    have hr := ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (σM : CircleField m n k →+* ℂ))
    have hr2 := RingHom.congr_fun hr t
    rw [ComplexEmbedding.conjugate_coe_eq] at hr2
    have hr3 : (starRingEnd ℂ) Complex.I = Complex.I := by
      rw [← ht]; exact hr2
    have hr4 := congrArg Complex.im hr3
    simp at hr4
    norm_num at hr4
  -- the image of `K_k` lies in `F(i)`, `F` the image of `M_k`
  have hK : σK.fieldRange ≤
      (IntermediateField.adjoin σM.fieldRange {Complex.I}).restrictScalars ℚ := by
    have h3 : σK.range ≤
        ((IntermediateField.adjoin σM.fieldRange {Complex.I}).restrictScalars ℚ).toSubalgebra := by
      rw [← h2, Algebra.adjoin_le_iff]
      intro y hy
      have hy0 : aeval y (kumPoly m n k) = 0 := (mem_rootSet.mp hy).2
      show y ∈ (IntermediateField.adjoin σM.fieldRange {Complex.I}).toSubfield
      refine DTWICE_root_mem m n h k hk0 _ ?_ ?_ y hy0
      · exact IntermediateField.mem_adjoin_simple_self _ _
      · intro x hx
        exact IntermediateField.algebraMap_mem _ (⟨x, hrootM x hx⟩ : σM.fieldRange)
    intro x hx
    exact h3 hx
  have e1 : Module.finrank ℚ σM.fieldRange = Module.finrank ℚ (CircleField m n k) :=
    σM.equivFieldRange.toLinearEquiv.finrank_eq.symm
  have e2 : Module.finrank ℚ σK.fieldRange = Module.finrank ℚ (GaussField m n k) :=
    σK.equivFieldRange.toLinearEquiv.finrank_eq.symm
  rw [← e1, ← e2]
  exact DTWICE_finrank _ _ hle hI hI' hK

end PiClosed

#print axioms PiClosed.gaussDegreeTwice
