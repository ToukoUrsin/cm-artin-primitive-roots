/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Field-theoretic helper lemmas for `CircleArtin.circleDiscFromCalc` (part CDISC,
30 November 2026): generators of intermediate fields, and the roots of `divPolyZ q` in
`CircleField q`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CDISCA

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace CircleArtin

/-- A polynomial expression in `t` lies in every intermediate field containing `t`. -/
lemma CDISC_aeval_mem {L : Type} [Field L] [Algebra ℚ L] (T : IntermediateField ℚ L) {t : L}
    (ht : t ∈ T) (p : ℚ[X]) : aeval t p ∈ T := by
  have h : aeval t p = ((aeval (⟨t, ht⟩ : T) p : T) : L) :=
    aeval_algebraMap_apply L (⟨t, ht⟩ : T) p
  rw [h]
  exact Subtype.property _

/-- `t = tOf q x` lies in every field containing `x`. -/
lemma CDISC_tOf_mem (q : ℕ) (T : IntermediateField ℚ (CircleField q)) {x : CircleField q}
    (hx : x ∈ T) : tOf q x ∈ T := by
  unfold tOf dOf
  exact div_mem (sub_mem (mul_mem (ofNat_mem T 2) hx)
    (div_mem (neg_mem (mul_mem (ofNat_mem T 8) (pow_mem (ofNat_mem T 5) _)))
      (CDISC_aeval_mem T hx _))) (ofNat_mem T 5)

/-- `x` lies in every field containing `t = tOf q x`. -/
lemma CDISC_x_mem (q : ℕ) (T : IntermediateField ℚ (CircleField q)) {x : CircleField q}
    (hc : CircleCalcAt q x) (ht : tOf q x ∈ T) : x ∈ T := by
  have h := hc.x_eq
  have hmem : 2 * tOf q x + 10 * (((gaussPow (q - 2)).2 : ℤ) : CircleField q) /
      aeval (tOf q x) (dickson 2 (5 : ℚ) (q - 1)) ∈ T :=
    add_mem (mul_mem (ofNat_mem T 2) ht)
      (div_mem (mul_mem (ofNat_mem T 10) (intCast_mem T _)) (CDISC_aeval_mem T ht _))
  rw [← h] at hmem
  exact hmem

/-- An element `y` of an intermediate field `E` with `E ⊆ ℚ(y)` generates `E` as a
`ℚ`-algebra. -/
lemma CDISC_adjoin_top_sub {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (E : IntermediateField ℚ L) (y : E) (h : ∀ z ∈ E, z ∈ ℚ⟮(y : L)⟯) :
    Algebra.adjoin ℚ {y} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz := h z z.2
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)] at hz
  have hmap : Algebra.adjoin ℚ {(y : L)} =
      (Algebra.adjoin ℚ {y}).map (algebraMap E L).toRatAlgHom := by
    rw [AlgHom.map_adjoin_singleton]; rfl
  rw [hmap] at hz
  obtain ⟨z', hz', hzz⟩ := hz
  have hzz' : z' = z := Subtype.ext hzz
  rwa [← hzz']

/-- If every intermediate field containing `E` and `y` contains a set `S` generating `L`, then
`L = E[y]`. -/
lemma CDISC_adjoin_top {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (E : IntermediateField ℚ L) (y : L) (S : Set L) (hS : Algebra.adjoin ℚ S = ⊤)
    (h : ∀ T : IntermediateField ℚ L, E ≤ T → y ∈ T → S ⊆ T) : Algebra.adjoin E {y} = ⊤ := by
  let T : IntermediateField ℚ L := (E⟮y⟯).restrictScalars ℚ
  have hET : E ≤ T := fun e he => (E⟮y⟯).algebraMap_mem (⟨e, he⟩ : E)
  have hyT : y ∈ T := mem_adjoin_simple_self E y
  have hST := h T hET hyT
  have htop : ∀ z : L, z ∈ E⟮y⟯ := by
    intro z
    have hz : z ∈ Algebra.adjoin ℚ S := by rw [hS]; exact Algebra.mem_top
    exact (Algebra.adjoin_le (S := T.toSubalgebra) hST) hz
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic y), eq_top_iff]
  intro z _
  exact htop z

/-! ### Roots of `divPolyZ k` in `CircleField k` -/

lemma CDISC_splits (k : ℕ) :
    ((divPolyZ k).map (algebraMap ℤ (CircleField k))).Splits := by
  have h : (((divPolyZ k).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (CircleField k))).Splits := IsSplittingField.splits (CircleField k) (divPoly k)
  rw [Polynomial.map_map] at h
  have e : (algebraMap ℚ (CircleField k)).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (CircleField k) := RingHom.ext_int _ _
  rwa [e] at h

lemma CDISC_of_mem_rootSet (k : ℕ) {r : CircleField k}
    (hr : r ∈ (divPoly k).rootSet (CircleField k)) : aeval r (divPolyZ k) = 0 := by
  have h : aeval r ((divPolyZ k).map (algebraMap ℤ ℚ)) = 0 := (mem_rootSet.mp hr).2
  rwa [aeval_map_algebraMap] at h

/-- For an odd prime `q`, `divPolyZ q` has two distinct roots in `CircleField q`: it splits,
has degree `q`, and has no multiple root by `deriv_sq`. -/
lemma CDISC_roots (hC : CircleCalc) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ x x' : CircleField q, aeval x (divPolyZ q) = 0 ∧ aeval x' (divPolyZ q) = 0 ∧ x' ≠ x := by
  classical
  obtain ⟨-, -, hat, -⟩ := hC q hq hq2
  obtain ⟨hFm, hFd⟩ := CDISC_divPolyZ_monic hq.ne_zero
  have hPm : ((divPolyZ q).map (algebraMap ℤ (CircleField q))).Monic := hFm.map _
  have hsplit := CDISC_splits q
  have hroot : ∀ r, r ∈ ((divPolyZ q).map (algebraMap ℤ (CircleField q))).roots ↔
      aeval r (divPolyZ q) = 0 := by
    intro r
    rw [mem_roots hPm.ne_zero, IsRoot.def, eval_map, ← aeval_def]
  have hnodup : ((divPolyZ q).map (algebraMap ℤ (CircleField q))).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hcon
    rw [not_le, one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero] at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hr : aeval r (divPolyZ q) = 0 := (hroot r).mp ((mem_roots hPm.ne_zero).mpr h0)
    have hd : aeval r (derivative (divPolyZ q)) = 0 := by
      rw [IsRoot.def, derivative_map, eval_map, ← aeval_def] at h1
      exact h1
    have h := (hat r hr).deriv_sq
    rw [hd] at h
    have hq0 : (q : CircleField q) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have h' : (64 : CircleField q) * (q : CircleField q) ^ 2 * 5 ^ (2 * q - 2) = 0 := by
      rw [← h]; ring
    simp [hq0] at h'
  have hcard : ((divPolyZ q).map (algebraMap ℤ (CircleField q))).roots.card = q := by
    rw [← hsplit.natDegree_eq_card_roots, hFm.natDegree_map, hFd]
  have h1 : 1 < ((divPolyZ q).map (algebraMap ℤ (CircleField q))).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
    exact hq.one_lt
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp h1
  exact ⟨x, x', (hroot x).mp (Multiset.mem_toFinset.mp hx),
    (hroot x').mp (Multiset.mem_toFinset.mp hx'), hne.symm⟩

end CircleArtin
