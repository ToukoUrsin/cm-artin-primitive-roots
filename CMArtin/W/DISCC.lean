/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`CMArtin.kumDifferent`: `q² c₀` lies in the different of `Kum F a q` over `ℤ` (part CD,
1 December 2026).  The roots of `X ^ q - a` in the splitting field, an integer clearing the
denominators of `a` and `a⁻¹`, and the assembly from `CD_core` (`DISCB.lean`).
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.W.DISCA
import CMArtin.W.DISCB

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace CMArtin

/-- For a prime q and a ≠ 0, the splitting field of X ^ q - a over F is F(w, ζ) with w ^ q = a and
ζ ^ q = 1 (ζ is the quotient of two different roots, hence a primitive q-th root of unity). -/
lemma CD_roots (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) (q : ℕ) (hq : q.Prime) :
    ∃ w ζ : Kum F a q, w ^ q = algebraMap F (Kum F a q) a ∧ ζ ^ q = 1 ∧
      IntermediateField.adjoin F {w, ζ} = ⊤ := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hsplit : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).Splits :=
    SplittingField.splits _
  have hfm : (X ^ q - C a : F[X]).Monic := monic_X_pow_sub_C a hq.ne_zero
  have hdeg : (X ^ q - C a : F[X]).natDegree = q := natDegree_X_pow_sub_C a
  have hsep : (X ^ q - C a : F[X]).Separable :=
    separable_X_pow_sub_C a (by exact_mod_cast hq.ne_zero) ha
  have hroot : ∀ r : Kum F a q, r ∈ ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots ↔
      r ^ q = algebraMap F (Kum F a q) a := by
    intro r
    rw [mem_roots (hfm.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def]
    simp [sub_eq_zero]
  have hnodup : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.Nodup :=
    nodup_roots hsep.map
  have hcard : ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.card = q := by
    rw [← hsplit.natDegree_eq_card_roots, hfm.natDegree_map, hdeg]
  have h1 : 1 < ((X ^ q - C a : F[X]).map (algebraMap F (Kum F a q))).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
    exact hq.one_lt
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp h1
  rw [Multiset.mem_toFinset, hroot] at hw hw'
  have ha' : algebraMap F (Kum F a q) a ≠ 0 := by
    intro h; exact ha ((algebraMap F (Kum F a q)).injective (by rw [h, map_zero]))
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hw
    exact ha' hw.symm
  have hζq : (w' / w) ^ q = 1 := by
    rw [div_pow, hw, hw']; exact div_self ha'
  have hζ1 : w' / w ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hw0).mp h).symm
  have hprim : IsPrimitiveRoot (w' / w) q := by
    have h := orderOf_eq_prime hζq hζ1
    have hp := IsPrimitiveRoot.orderOf (w' / w)
    rwa [h] at hp
  refine ⟨w, w' / w, hw, hζq, ?_⟩
  have hS : Algebra.adjoin F ((X ^ q - C a : F[X]).rootSet (Kum F a q)) = ⊤ :=
    SplittingField.adjoin_rootSet _
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ Algebra.adjoin F ((X ^ q - C a : F[X]).rootSet (Kum F a q)) := by
    rw [hS]; exact Algebra.mem_top
  refine (Algebra.adjoin_le (S := (IntermediateField.adjoin F {w, w' / w}).toSubalgebra) ?_) hz
  intro r hr
  have hr' : r ^ q = algebraMap F (Kum F a q) a := by
    have h0 := (mem_rootSet.mp hr).2
    simpa [sub_eq_zero] using h0
  have hrw : (r / w) ^ q = 1 := by
    rw [div_pow, hw, hr']; exact div_self ha'
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hrw
  have hr2 : r = (w' / w) ^ i * w := by
    rw [hi, div_mul_cancel₀ r hw0]
  rw [hr2]
  exact mul_mem (pow_mem (subset_adjoin F _ (by simp)) i) (subset_adjoin F _ (by simp))

/-- A positive integer c with c a and c a⁻¹ integral. -/
lemma CD_clears (F : Type) [Field F] [NumberField F] (a : F) :
    ∃ c : ℕ, c ≠ 0 ∧ IsIntegral ℤ ((c : F) * a) ∧ IsIntegral ℤ ((c : F) * a⁻¹) := by
  have key : ∀ (y m : ℤ) (z : F), IsIntegral ℤ ((y : F) * z) →
      IsIntegral ℤ (((y * m).natAbs : F) * z) := by
    intro y m z h
    have hm : IsIntegral ℤ ((m : F) * ((y : F) * z)) := (isIntegral_algebraMap (x := m)).mul h
    have e : (((y * m).natAbs : ℕ) : F) = (((|y * m| : ℤ)) : F) := by
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    rw [e]
    rcases abs_choice (y * m) with h' | h'
    · rw [h']; push_cast; convert hm using 1; ring
    · rw [h']; push_cast; convert hm.neg using 1; ring
  have halg : ∀ z : F, IsAlgebraic ℤ z := fun z =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨y₁, hy₁, h₁⟩ := (halg a).exists_integral_multiple
  obtain ⟨y₂, hy₂, h₂⟩ := (halg a⁻¹).exists_integral_multiple
  rw [zsmul_eq_mul] at h₁ h₂
  refine ⟨(y₁ * y₂).natAbs, Int.natAbs_ne_zero.mpr (mul_ne_zero hy₁ hy₂), key y₁ y₂ a h₁, ?_⟩
  rw [mul_comm y₁ y₂]
  exact key y₂ y₁ a⁻¹ h₂

/-- q² c₀ lies in the different of Kum F a q over ℤ, with c₀ = c₁ |d_F|, c₁ a and c₁ a⁻¹
integral. -/
theorem kumDifferent (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0)
    (hxy : DenomCoprime F a) : KumDifferent F a := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hxy
  obtain ⟨c, hc0, hc, hc'⟩ := CD_clears F a
  refine ⟨c * absNorm (differentIdeal ℤ (𝓞 F)), mul_ne_zero hc0 ?_, fun q hq => ?_⟩
  · rw [NumberField.absNorm_differentIdeal F (𝓞 F)]
    exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  · obtain ⟨w, ζ, hw, hζ, hgen⟩ := CD_roots F a ha q hq
    exact CD_core F (Kum F a q) a ha hq.pos w ζ hw hζ hgen x y hxy hx hy c hc hc'

/-- The discriminant bound, directly. -/
theorem kumDiscBound' (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0)
    (hxy : DenomCoprime F a) : KumDiscBound F a :=
  kumDiscBound F a (kumDifferent F a ha hxy)

end CMArtin

#print axioms CMArtin.kumDifferent
#print axioms CMArtin.kumDiscBound'
