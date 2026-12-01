/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELD: the Kummer fields `K_k` of `(3 + 4i)/5` (splitting field of
`Y^(2k) - 6·5^(k-1) Y^k + 25^k`) are Galois over `ℚ`, complex conjugation on `K_k` is the same
automorphism under all complex embeddings (it is `y ↦ 25/y` on the roots), and `[K_1 : ℚ] = 2`.
-/
import Mathlib
import CircleArtin.InterfacesG
import CircleArtin.W.GFIELDA

open Polynomial NumberField

namespace CircleArtin

/-! ### Piece (1) -/

theorem gaussGalois : GaussGalois := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-! ### Piece (2) -/

/-- Every complex root `u` of `Y^(2k) - 6·5^(k-1) Y^k + 25^k`, `k ≠ 0`, has `|u| = 5`:
its complex conjugate is `25/u`. -/
theorem GFIELD_root_conj (k : ℕ) (hk : k ≠ 0) (u : ℂ)
    (hu : u ^ (2 * k) - 6 * 5 ^ (k - 1) * u ^ k + 25 ^ k = 0) :
    u ≠ 0 ∧ star u = 25 / u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk
  have h25 : (25 : ℂ) ^ (m + 1) = 25 * (5 ^ m) ^ 2 := by
    rw [pow_succ (25 : ℂ) m, show (25 : ℂ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    ring
  rw [Nat.add_sub_cancel, h25] at hu
  -- `z = u^k` is `5^(k-1) (3 ± 4i)`
  have hfac : (u ^ (m + 1) - (((3 * 5 ^ m : ℝ) : ℂ) + ((4 * 5 ^ m : ℝ) : ℂ) * Complex.I)) *
      (u ^ (m + 1) - (((3 * 5 ^ m : ℝ) : ℂ) + ((-(4 * 5 ^ m) : ℝ) : ℂ) * Complex.I)) = 0 := by
    push_cast
    linear_combination hu - 16 * ((5 : ℂ) ^ m) ^ 2 * Complex.I_sq
  have hr : (3 * 5 ^ m : ℝ) ^ 2 + (4 * 5 ^ m) ^ 2 = 25 ^ (m + 1) := by
    rw [pow_succ (25 : ℝ) m, show (25 : ℝ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    ring
  have hns : Complex.normSq (u ^ (m + 1)) = 25 ^ (m + 1) := by
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I]
      exact hr
    · rw [sub_eq_zero.mp h, Complex.normSq_add_mul_I, neg_sq]
      exact hr
  have hn : Complex.normSq u = 25 := by
    rw [map_pow] at hns
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (by norm_num) (Nat.succ_ne_zero m)).mp hns
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hn
    norm_num at hn
  refine ⟨hu0, ?_⟩
  have h1 : u * (starRingEnd ℂ) u = 25 := by
    rw [Complex.mul_conj, hn]
    norm_num
  rw [eq_div_iff hu0, mul_comm]
  exact h1

theorem gaussCentralConj : GaussCentralConj := by
  intro k hk x
  have hx : x ∈ Algebra.adjoin ℚ ((kumPoly k).rootSet (GaussField k)) := by
    rw [SplittingField.adjoin_rootSet]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have hy0 : aeval y (kumPoly k) = 0 := by
      classical
      exact (mem_rootSet'.mp hy).2
    refine ⟨25 / y, fun φ => ?_⟩
    have hφ : aeval (φ.toRatAlgHom y) (kumPoly k) = 0 := by
      rw [aeval_algHom_apply, hy0, map_zero]
    rw [GFIELD_aeval_kumPoly] at hφ
    have h := (GFIELD_root_conj k hk _ hφ).2
    rw [map_div₀, map_ofNat]
    exact h.symm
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

/-- `kumPoly 1 = X² - 6X + 25` has no rational root. -/
theorem GFIELD_kumPoly_one_not_isRoot (r : ℚ) : ¬ (kumPoly 1).IsRoot r := by
  intro h
  rw [IsRoot.def, kumPoly, GFIELD_eval_map] at h
  norm_num at h
  nlinarith [sq_nonneg (r - 3)]

theorem GFIELD_kumPoly_one_irreducible : Irreducible (kumPoly 1) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ GFIELD_kumPoly_one_not_isRoot
  rw [GFIELD_kumPoly_natDegree one_ne_zero]
  decide

theorem gaussFieldOne : GaussFieldOne := by
  have hirr := GFIELD_kumPoly_one_irreducible
  have hmon : (kumPoly 1).Monic := GFIELD_kumPoly_monic one_ne_zero
  have hdeg : (kumPoly 1).natDegree = 2 * 1 := GFIELD_kumPoly_natDegree one_ne_zero
  have hs : ((kumPoly 1).map (algebraMap ℚ (GaussField 1))).Splits :=
    SplittingField.splits (kumPoly 1)
  -- a root `y` in `K_1`
  obtain ⟨y, hy⟩ : ∃ y : GaussField 1, aeval y (kumPoly 1) = 0 := by
    have hd : ((kumPoly 1).map (algebraMap ℚ (GaussField 1))).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
      norm_num
    obtain ⟨y, hy⟩ := hs.exists_eval_eq_zero hd
    exact ⟨y, by rwa [eval_map_algebraMap] at hy⟩
  have hy2 : y ^ 2 - 6 * y + 25 = 0 := by
    have h := hy
    rw [GFIELD_aeval_kumPoly] at h
    norm_num at h
    linear_combination h
  -- the other root is `6 - y`, so `K_1 = ℚ(y)`
  have hym : y ∈ IntermediateField.adjoin ℚ {y} := IntermediateField.mem_adjoin_simple_self ℚ y
  have hle : Algebra.adjoin ℚ ((kumPoly 1).rootSet (GaussField 1)) ≤
      (IntermediateField.adjoin ℚ {y}).toSubalgebra := by
    refine Algebra.adjoin_le ?_
    intro r hr
    have hr0 : aeval r (kumPoly 1) = 0 := by
      classical
      exact (mem_rootSet'.mp hr).2
    rw [GFIELD_aeval_kumPoly] at hr0
    have hr2 : r ^ 2 - 6 * r + 25 = 0 := by
      norm_num at hr0
      linear_combination hr0
    have hmul : (r - y) * (r - (6 - y)) = 0 := by linear_combination hr2 - hy2
    show r ∈ IntermediateField.adjoin ℚ {y}
    rcases mul_eq_zero.mp hmul with h | h
    · rw [sub_eq_zero.mp h]
      exact hym
    · rw [sub_eq_zero.mp h]
      exact sub_mem (ofNat_mem _ 6) hym
  have htop : IntermediateField.adjoin ℚ {y} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((kumPoly 1).rootSet (GaussField 1)) := by
      rw [SplittingField.adjoin_rootSet]
      exact Algebra.mem_top
    exact hle hx
  have hint : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  have hmin : kumPoly 1 = minpoly ℚ y := minpoly.eq_of_irreducible_of_monic hirr hy hmon
  have h := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', ← hmin, hdeg] at h
  exact h

end CircleArtin

#print axioms CircleArtin.gaussGalois
#print axioms CircleArtin.gaussCentralConj
#print axioms CircleArtin.gaussFieldOne
