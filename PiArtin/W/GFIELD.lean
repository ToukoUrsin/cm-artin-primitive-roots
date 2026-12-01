/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELD (port of `CircleArtin/W/GFIELD.lean` to the parameters `(m, n)`; part PFIELD,
30 November 2026): the Kummer fields `K_k` of `a = (A + B i)/ℓ` (splitting field of
`Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)`) are Galois over `ℚ`, complex conjugation on `K_k` is the same
automorphism under all complex embeddings (it is `y ↦ ℓ²/y` on the roots), and `[K_1 : ℚ] = 2`.

The conjugation lemma `GFIELD_root_conj` is `PFIELD_root_conj` in `PiArtin/W/FIELD.lean`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic
import PiArtin.W.FIELD
import PiArtin.W.GFIELDA

open Polynomial NumberField

namespace PiArtin

/-! ### Piece (1) -/

theorem gaussGalois (m n : ℤ) : GaussGalois m n := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-! ### Piece (2) -/

theorem gaussCentralConj (m n : ℤ) (h : Good m n) : GaussCentralConj m n := by
  intro k hk x
  have hx : x ∈ Algebra.adjoin ℚ ((kumPoly m n k).rootSet (GaussField m n k)) := by
    rw [SplittingField.adjoin_rootSet]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have hy0 : aeval y (kumPoly m n k) = 0 := by
      classical
      exact (mem_rootSet'.mp hy).2
    refine ⟨((ell m n : ℤ) : GaussField m n k) ^ 2 / y, fun φ => ?_⟩
    have hφ : aeval (φ.toRatAlgHom y) (kumPoly m n k) = 0 := by
      rw [aeval_algHom_apply, hy0, map_zero]
    rw [PFIELD_kumPoly_aeval] at hφ
    have h' := (PFIELD_root_conj m n h k hk _ hφ).2
    rw [map_div₀, map_pow, map_intCast]
    exact h'.symm
  | algebraMap r =>
    refine ⟨algebraMap ℚ _ r, fun φ => ?_⟩
    rw [eq_ratCast, map_ratCast]
    exact (map_ratCast (starRingEnd ℂ) r).symm
  | add a b _ _ ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', fun φ => by rw [map_add, map_add, ha', hb', star_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' * b', fun φ => by rw [map_mul, map_mul, ha', hb', star_mul']⟩

/-! ### Piece (3) -/

/-- `kumPoly m n 1 = X² - 2AX + ℓ²` has no rational root: `(r - A)² = -B² < 0`. -/
theorem PFIELD_kumPoly_one_not_isRoot (m n : ℤ) (h : Good m n) (r : ℚ) :
    ¬ (kumPoly m n 1).IsRoot r := by
  intro hr
  rw [IsRoot.def, kumPoly, PFIELD_kumPolyZ_eval_map] at hr
  simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at hr
  have hAB : ((reA m n : ℤ) : ℚ) ^ 2 + ((imB m n : ℤ) : ℚ) ^ 2 = ((ell m n : ℤ) : ℚ) ^ 2 := by
    exact_mod_cast A_sq_add_B_sq m n
  have hB : 0 < ((imB m n : ℤ) : ℚ) ^ 2 := by
    have : ((imB m n : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.B_ne_zero
    positivity
  nlinarith [sq_nonneg (r - ((reA m n : ℤ) : ℚ))]

theorem PFIELD_kumPoly_one_irreducible (m n : ℤ) (h : Good m n) : Irreducible (kumPoly m n 1) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ (PFIELD_kumPoly_one_not_isRoot m n h)
  rw [PFIELD_kumPoly_natDegree m n one_ne_zero]
  decide

theorem gaussFieldOne (m n : ℤ) (h : Good m n) : GaussFieldOne m n := by
  have hirr := PFIELD_kumPoly_one_irreducible m n h
  have hmon : (kumPoly m n 1).Monic := PFIELD_kumPoly_monic m n one_ne_zero
  have hdeg : (kumPoly m n 1).natDegree = 2 * 1 := PFIELD_kumPoly_natDegree m n one_ne_zero
  have hs : ((kumPoly m n 1).map (algebraMap ℚ (GaussField m n 1))).Splits :=
    SplittingField.splits (kumPoly m n 1)
  -- a root `y` in `K_1`
  obtain ⟨y, hy⟩ : ∃ y : GaussField m n 1, aeval y (kumPoly m n 1) = 0 := by
    have hd : ((kumPoly m n 1).map (algebraMap ℚ (GaussField m n 1))).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
      norm_num
    obtain ⟨y, hy⟩ := hs.exists_eval_eq_zero hd
    exact ⟨y, by rwa [eval_map_algebraMap] at hy⟩
  have hy2 : y ^ 2 - 2 * ((reA m n : ℤ) : GaussField m n 1) * y +
      ((ell m n : ℤ) : GaussField m n 1) ^ 2 = 0 := by
    have h' := hy
    rw [PFIELD_kumPoly_aeval] at h'
    simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at h'
    exact h'
  -- the other root is `2A - y`, so `K_1 = ℚ(y)`
  have hym : y ∈ IntermediateField.adjoin ℚ {y} := IntermediateField.mem_adjoin_simple_self ℚ y
  have hle : Algebra.adjoin ℚ ((kumPoly m n 1).rootSet (GaussField m n 1)) ≤
      (IntermediateField.adjoin ℚ {y}).toSubalgebra := by
    refine Algebra.adjoin_le ?_
    intro r hr
    have hr0 : aeval r (kumPoly m n 1) = 0 := by
      classical
      exact (mem_rootSet'.mp hr).2
    rw [PFIELD_kumPoly_aeval] at hr0
    have hr2 : r ^ 2 - 2 * ((reA m n : ℤ) : GaussField m n 1) * r +
        ((ell m n : ℤ) : GaussField m n 1) ^ 2 = 0 := by
      simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at hr0
      exact hr0
    have hmul : (r - y) * (r - (2 * ((reA m n : ℤ) : GaussField m n 1) - y)) = 0 := by
      linear_combination hr2 - hy2
    show r ∈ IntermediateField.adjoin ℚ {y}
    rcases mul_eq_zero.mp hmul with h' | h'
    · rw [sub_eq_zero.mp h']
      exact hym
    · rw [sub_eq_zero.mp h']
      exact sub_mem (mul_mem (ofNat_mem _ 2) (intCast_mem _ _)) hym
  have htop : IntermediateField.adjoin ℚ {y} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((kumPoly m n 1).rootSet (GaussField m n 1)) := by
      rw [SplittingField.adjoin_rootSet]
      exact Algebra.mem_top
    exact hle hx
  have hint : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  have hmin : kumPoly m n 1 = minpoly ℚ y := minpoly.eq_of_irreducible_of_monic hirr hy hmon
  have hfin := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', ← hmin, hdeg] at hfin
  exact hfin

end PiArtin

#print axioms PiArtin.gaussGalois
#print axioms PiArtin.gaussCentralConj
#print axioms PiArtin.gaussFieldOne
