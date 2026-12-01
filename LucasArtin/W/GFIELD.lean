/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELD (port of PiArtin/W/GFIELD.lean, itself a port of CircleArtin/W/GFIELD.lean, to the parameters
(P, Q); part LFIELD, 1 December 2026): the CM Kummer fields K_k of a = α/β = (V + P s)/(2Q)
(splitting field of Y^(2k) - V Q^(k-1) Y^k + Q^(2k)) are Galois over ℚ, complex conjugation on K_k is
the same automorphism under all complex embeddings (it is y ↦ Q²/y on the roots), and [K_1 : ℚ] = 2.

Changed against PiArtin/W/GFIELD.lean (1 December 2026): parameters (m, n) ↦ (P, Q), 2A ↦ V, ℓ ↦ Q;
X² - V X + Q² has no rational root because (2r - V)² = V² - 4Q² = P² D < 0 (before: (r - A)² = -B²);
the second root is V - y.  The conjugation lemma is LFIELD_root_conj in LucasArtin/W/FIELD.lean.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.FIELD
import LucasArtin.W.GFIELDA

open Polynomial NumberField

namespace LucasArtin

/-! ### Piece (1) -/

theorem cmGalois (P Q : ℤ) : CMGalois P Q := by
  intro k
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-! ### Piece (2) -/

theorem cmCentralConj (P Q : ℤ) (h : NonDeg P Q) : CMCentralConj P Q := by
  intro k hk x
  have hx : x ∈ Algebra.adjoin ℚ ((kumPoly P Q k).rootSet (CMField P Q k)) := by
    rw [SplittingField.adjoin_rootSet]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have hy0 : aeval y (kumPoly P Q k) = 0 := by
      classical
      exact (mem_rootSet'.mp hy).2
    refine ⟨((Q : ℤ) : CMField P Q k) ^ 2 / y, fun φ => ?_⟩
    have hφ : aeval (φ.toRatAlgHom y) (kumPoly P Q k) = 0 := by
      rw [aeval_algHom_apply, hy0, map_zero]
    rw [LFIELD_kumPoly_aeval] at hφ
    have h' := (LFIELD_root_conj P Q h k hk _ hφ).2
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

/-- kumPoly P Q 1 = X² - V X + Q² has no rational root: (2r - V)² = V² - 4Q² = P² D < 0. -/
theorem LFIELD_kumPoly_one_not_isRoot (P Q : ℤ) (h : NonDeg P Q) (r : ℚ) :
    ¬ (kumPoly P Q 1).IsRoot r := by
  intro hr
  rw [IsRoot.def, kumPoly, LFIELD_kumPolyZ_eval_map] at hr
  simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at hr
  have hV : ((vv P Q : ℤ) : ℚ) ^ 2 < 4 * ((Q : ℤ) : ℚ) ^ 2 := by
    exact_mod_cast h.vv_sq_lt
  nlinarith [sq_nonneg (2 * r - ((vv P Q : ℤ) : ℚ))]

theorem LFIELD_kumPoly_one_irreducible (P Q : ℤ) (h : NonDeg P Q) : Irreducible (kumPoly P Q 1) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ (LFIELD_kumPoly_one_not_isRoot P Q h)
  rw [LFIELD_kumPoly_natDegree P Q one_ne_zero]
  decide

theorem cmFieldOne (P Q : ℤ) (h : NonDeg P Q) : CMFieldOne P Q := by
  have hirr := LFIELD_kumPoly_one_irreducible P Q h
  have hmon : (kumPoly P Q 1).Monic := LFIELD_kumPoly_monic P Q one_ne_zero
  have hdeg : (kumPoly P Q 1).natDegree = 2 * 1 := LFIELD_kumPoly_natDegree P Q one_ne_zero
  have hs : ((kumPoly P Q 1).map (algebraMap ℚ (CMField P Q 1))).Splits :=
    SplittingField.splits (kumPoly P Q 1)
  -- a root y in K_1
  obtain ⟨y, hy⟩ : ∃ y : CMField P Q 1, aeval y (kumPoly P Q 1) = 0 := by
    have hd : ((kumPoly P Q 1).map (algebraMap ℚ (CMField P Q 1))).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
      norm_num
    obtain ⟨y, hy⟩ := hs.exists_eval_eq_zero hd
    exact ⟨y, by rwa [eval_map_algebraMap] at hy⟩
  have hy2 : y ^ 2 - ((vv P Q : ℤ) : CMField P Q 1) * y +
      ((Q : ℤ) : CMField P Q 1) ^ 2 = 0 := by
    have h' := hy
    rw [LFIELD_kumPoly_aeval] at h'
    simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at h'
    exact h'
  -- the other root is V - y, so K_1 = ℚ(y)
  have hym : y ∈ IntermediateField.adjoin ℚ {y} := IntermediateField.mem_adjoin_simple_self ℚ y
  have hle : Algebra.adjoin ℚ ((kumPoly P Q 1).rootSet (CMField P Q 1)) ≤
      (IntermediateField.adjoin ℚ {y}).toSubalgebra := by
    refine Algebra.adjoin_le ?_
    intro r hr
    have hr0 : aeval r (kumPoly P Q 1) = 0 := by
      classical
      exact (mem_rootSet'.mp hr).2
    rw [LFIELD_kumPoly_aeval] at hr0
    have hr2 : r ^ 2 - ((vv P Q : ℤ) : CMField P Q 1) * r +
        ((Q : ℤ) : CMField P Q 1) ^ 2 = 0 := by
      simp only [mul_one, Nat.sub_self, pow_zero, pow_one] at hr0
      exact hr0
    have hmul : (r - y) * (r - (((vv P Q : ℤ) : CMField P Q 1) - y)) = 0 := by
      linear_combination hr2 - hy2
    show r ∈ IntermediateField.adjoin ℚ {y}
    rcases mul_eq_zero.mp hmul with h' | h'
    · rw [sub_eq_zero.mp h']
      exact hym
    · rw [sub_eq_zero.mp h']
      exact sub_mem (intCast_mem _ _) hym
  have htop : IntermediateField.adjoin ℚ {y} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((kumPoly P Q 1).rootSet (CMField P Q 1)) := by
      rw [SplittingField.adjoin_rootSet]
      exact Algebra.mem_top
    exact hle hx
  have hint : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  have hmin : kumPoly P Q 1 = minpoly ℚ y := minpoly.eq_of_irreducible_of_monic hirr hy hmon
  have hfin := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', ← hmin, hdeg] at hfin
  exact hfin

end LucasArtin

#print axioms LucasArtin.cmGalois
#print axioms LucasArtin.cmCentralConj
#print axioms LucasArtin.cmFieldOne
