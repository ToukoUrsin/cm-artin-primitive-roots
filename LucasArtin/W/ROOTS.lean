/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PROOTS (port of CircleArtin/W/CROOTS.lean to pi = m + n i, 30 November 2026): the pieces
DivPolySeparableMod P Q and CircleRootsMod m n.

Method: in an algebraically closed field L of characteristic p (p prime, p ∤ bad·k) with
ι² = -1 put a = A/l + ι B/l.  The roots of D_k(X, l²) - 2A·l^(k-1) in L are the k distinct
elements l (w + w⁻¹), w^k = a; such a root lies in F_p iff w ^ circleCard p = 1.

Part LROOTS, 1 December 2026: ported from PiArtin/W/ROOTS.lean to the parameters (P Q : ℤ):
the pieces DivPolySeparableMod P Q and TorusRootsMod P Q.  Changes: l ↦ Q, 2A ↦ V = vv P Q,
ι ↦ s with s² = D = disc P Q, a = (V + P s)/(2Q) = ROOTS_a P Q s, circleCard p ↦ tcard P Q p.
The roots of D_k(X, Q²) - V·Q^(k-1) are the k distinct elements Q (w + w⁻¹), w^k = a; such a
root lies in F_p iff w ^ tcard P Q p = 1.
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CROOTSA
import LucasArtin.W.ROOTSA

open Polynomial

namespace LucasArtin

/-! ### The roots in an algebraically closed field -/

section roots

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- The roots of F = D_k(X, l²) - V·l^(k-1) are the k distinct elements l (w + w⁻¹),
w^k = a. -/
theorem ROOTS_roots (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (l V : L) (hl : l ≠ 0)
    (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1) (h6 : l * (a + a⁻¹) = V) :
    (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots.Nodup ∧
    Multiset.card (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots = k ∧
    ∀ x : L, x ∈ (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots ↔
      ∃ w : L, w ^ k = a ∧ l * (w + w⁻¹) = x := by
  classical
  have hF : (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))) ≠ 0 := ROOTS_divPoly_ne_zero l V k hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  obtain ⟨W, hWcard, hW⟩ : ∃ W : Finset L, W.card = k ∧ ∀ w, w ∈ W ↔ w ^ k = a := by
    refine ⟨(X ^ k - C a : Polynomial L).roots.toFinset, ?_, fun w => ?_⟩
    · rw [Multiset.toFinset_card_of_nodup (nodup_roots (separable_X_pow_sub_C a hkL ha)),
        IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
    · rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hk0 a), IsRoot.def, eval_sub,
        eval_pow, eval_X, eval_C, sub_eq_zero]
  have hne : ∀ w, w ^ k = a → w ≠ 0 := by
    rintro w hw rfl
    rw [zero_pow hk] at hw
    exact ha hw.symm
  have hRcard : (W.image (fun w => l * (w + w⁻¹))).card = k := by
    rw [Finset.card_image_of_injOn, hWcard]
    intro w hw w' hw' h
    have hw1 := (hW w).mp (Finset.mem_coe.mp hw)
    have hw1' := (hW w').mp (Finset.mem_coe.mp hw')
    have h' : w + w⁻¹ = w' + w'⁻¹ := mul_left_cancel₀ hl h
    rcases CircleArtin.CROOTS_add_inv_eq (hne w hw1) (hne w' hw1') h' with h1 | h1
    · exact h1
    · exfalso
      apply haa
      calc a * a = w ^ k * w' ^ k := by rw [hw1, hw1']
        _ = 1 := by rw [← mul_pow, h1, one_pow]
  have hRsub : W.image (fun w => l * (w + w⁻¹)) ⊆
      (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots.toFinset := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hF]
    exact ROOTS_eval_root k hk l V a ha h6 w ((hW w).mp hw)
  have hcard_le : Multiset.card (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots ≤ k :=
    (card_roots' _).trans (ROOTS_divPoly_natDegree_le l V k)
  have htf := Multiset.toFinset_card_le (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).roots
  have hRle := Finset.card_le_card hRsub
  have heq := Finset.eq_of_subset_of_card_le hRsub (by omega)
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), by omega, fun x => ?_⟩
  rw [← Multiset.mem_toFinset, ← heq, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hW w).mp hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hW w).mpr hw, rfl⟩

theorem ROOTS_separable (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (l V : L) (hl : l ≠ 0)
    (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1) (h6 : l * (a + a⁻¹) = V) :
    (dickson 1 (l ^ 2) k - C (V * l ^ (k - 1))).Separable :=
  (nodup_roots_iff_of_splits (ROOTS_divPoly_ne_zero l V k hk) (IsAlgClosed.splits _)).mp
    (ROOTS_roots k hk hkL l V hl a ha haa h6).1

end roots

/-! ### Rational roots -/

section rational

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]

theorem ROOTS_map_map (P Q : ℤ) (k : ℕ) :
    ((divPolyZ P Q k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) L) =
      (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))) := by
  rw [Polynomial.map_map, ← ROOTS_map_divPolyZ,
    show (algebraMap (ZMod p) L).comp (Int.castRingHom (ZMod p)) = Int.castRingHom L from
      RingHom.ext_int _ _]

/-- All roots are rational iff all w with w^k = a satisfy w^N = 1, when rationality of
l (w + w⁻¹) is equivalent to w^N = 1. -/
theorem ROOTS_hasAllRoots_iff [IsAlgClosed L] (P Q : ℤ) (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0)
    (hl : ((Q : ℤ) : L) ≠ 0) (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1)
    (h6 : ((Q : ℤ) : L) * (a + a⁻¹) = ((vv P Q : ℤ) : L)) (N : ℕ)
    (H : ∀ w : L, w ^ k = a →
      ((∃ y : ZMod p, algebraMap (ZMod p) L y = ((Q : ℤ) : L) * (w + w⁻¹)) ↔ w ^ N = 1)) :
    HasAllRootsMod P Q k p ↔ ∀ w : L, w ^ k = a → w ^ N = 1 := by
  classical
  obtain ⟨hnd, hc, hmem⟩ := ROOTS_roots k hk hkL _ _ hl a ha haa h6
  have hF : (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))) ≠ 0 := ROOTS_divPoly_ne_zero _ _ k hk
  have hinj := (algebraMap (ZMod p) L).injective
  have hroot : ∀ y : ZMod p, ((divPolyZ P Q k).map (Int.castRingHom (ZMod p))).IsRoot y ↔
      algebraMap (ZMod p) L y ∈ (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))).roots := by
    intro y
    have e : eval (algebraMap (ZMod p) L y)
        (((divPolyZ P Q k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) L)) =
        algebraMap (ZMod p) L (eval y ((divPolyZ P Q k).map (Int.castRingHom (ZMod p)))) := by
      rw [eval_map, eval₂_at_apply]
    rw [mem_roots hF, ← ROOTS_map_map (p := p), IsRoot.def, IsRoot.def, e, map_eq_zero]
  have htc : (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  constructor
  · rintro ⟨s, hs, hsr⟩ w hw
    have hsub : s.image (algebraMap (ZMod p) L) ⊆
        (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))).roots.toFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset]
      exact (hroot y).mp (hsr y hy)
    have hcs : (s.image (algebraMap (ZMod p) L)).card = k := by
      rw [Finset.card_image_of_injective _ hinj, hs]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx : ((Q : ℤ) : L) * (w + w⁻¹) ∈ s.image (algebraMap (ZMod p) L) := by
      rw [heq, Multiset.mem_toFinset, hmem]
      exact ⟨w, hw, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx
    exact (H w hw).mp ⟨y, hy⟩
  · intro h
    refine ⟨Finset.univ.filter (fun y : ZMod p => algebraMap (ZMod p) L y ∈
      (dickson 1 (((Q : ℤ) : L) ^ 2) k - C (((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1))).roots), ?_, ?_⟩
    · rw [← Finset.card_image_of_injective _ hinj]
      refine (congrArg Finset.card ?_).trans htc
      ext x
      rw [Finset.mem_image, Multiset.mem_toFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
      · intro hx
        obtain ⟨w, hw, rfl⟩ := (hmem x).mp hx
        obtain ⟨y, hy⟩ := (H w hw).mpr (h w hw)
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy]; exact hx⟩, hy⟩
    · intro x hx
      exact (hroot x).mpr (Finset.mem_filter.mp hx).2

/-- l (w + w⁻¹) lies in the prime field iff w^N = 1 (N = p - 1 or p + 1 according to the
action of Frobenius on a); l is fixed by Frobenius. -/
theorem ROOTS_rational_iff [CharP L p] (l : L) (hl : l ≠ 0) (hlp : l ^ p = l) (N : ℕ) (a : L)
    (ha : a ≠ 0) (haa : a * a ≠ 1)
    (hfrob : (a ^ p = a ∧ N = p - 1) ∨ (a ^ p = a⁻¹ ∧ N = p + 1)) (k : ℕ) (hk : k ≠ 0)
    (w : L) (hw : w ^ k = a) :
    (∃ y : ZMod p, algebraMap (ZMod p) L y = l * (w + w⁻¹)) ↔ w ^ N = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at hw
    exact ha hw.symm
  have hwp0 : w ^ p ≠ 0 := pow_ne_zero _ hw0
  have e : (l * (w + w⁻¹)) ^ p = l * (w ^ p + (w ^ p)⁻¹) := by
    rw [mul_pow, add_pow_char, inv_pow, hlp]
  have key : l * (w ^ p + (w ^ p)⁻¹) = l * (w + w⁻¹) ↔ (w ^ p = w ∨ w ^ p * w = 1) := by
    constructor
    · intro h
      exact CircleArtin.CROOTS_add_inv_eq hwp0 hw0 (mul_left_cancel₀ hl h)
    · rintro (h | h)
      · rw [h]
      · have h1 : w ^ p = w⁻¹ := eq_inv_of_mul_eq_one_left h
        rw [h1, inv_inv, add_comm]
  rw [CircleArtin.CROOTS_mem_range_iff, e, key]
  rcases hfrob with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
  · have hno : ¬ (w ^ p * w = 1) := by
      intro h
      apply haa
      have h1 : (w ^ p * w) ^ k = 1 := by rw [h, one_pow]
      rw [mul_pow, pow_right_comm, hw, hf] at h1
      exact h1
    constructor
    · rintro (h | h)
      · have h1 : w ^ (p - 1) * w = w := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
          exact h
        exact mul_right_cancel₀ hw0 (h1.trans (one_mul w).symm)
      · exact absurd h hno
    · intro h
      left
      calc w ^ p = w ^ (p - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = w := by rw [h, one_mul]
  · have hno : ¬ (w ^ p = w) := by
      intro h
      apply haa
      have h1 : (w ^ p) ^ k = w ^ k := by rw [h]
      rw [pow_right_comm, hw, hf] at h1
      calc a * a = a * a⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ ha
    constructor
    · rintro (h | h)
      · exact absurd h hno
      · rw [pow_succ]
        exact h
    · intro h
      right
      rw [← pow_succ]
      exact h

end rational

/-! ### The pieces -/

theorem divPolySeparableMod (P Q : ℤ) (h : NonDeg P Q) : DivPolySeparableMod P Q := by
  intro k p hk hp hdiv
  have : Fact p.Prime := ⟨hp⟩
  have hbad : ¬ p ∣ bad P Q := fun h' => hdiv (dvd_mul_of_dvd_left h' k)
  have hpk : ¬ p ∣ k := fun h' => hdiv (dvd_mul_of_dvd_right h' _)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup P Q h hbad s hs
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  rw [← separable_map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ROOTS_map_map]
  exact ROOTS_separable k hk hkL _ _ hl _ ha0 haa h6

theorem torusRootsMod (P Q : ℤ) (h : NonDeg P Q) : TorusRootsMod P Q := by
  intro k p hk hp hdiv
  have : Fact p.Prime := ⟨hp⟩
  have hbad : ¬ p ∣ bad P Q := fun h' => hdiv (dvd_mul_of_dvd_left h' k)
  have hpk : ¬ p ∣ k := fun h' => hdiv (dvd_mul_of_dvd_right h' _)
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, hl, ha0, hmul, haa, h6, hfrob⟩ := ROOTS_setup P Q h hbad s hs
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  rw [ROOTS_hasAllRoots_iff P Q k hk hkL hl (ROOTS_a P Q s) ha0 haa h6
    (tcard P Q p)
    (fun w hw => ROOTS_rational_iff _ hl (ROOTS_intCast_pow _) (tcard P Q p)
      (ROOTS_a P Q s) ha0 haa hfrob k hk w hw),
    ROOTS_rot_pow_eq_one_iff_a P Q h hbad s hs]
  constructor
  · intro H
    obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (ROOTS_a P Q s) hk0
    have : NeZero (k : AlgebraicClosure (ZMod p)) := ⟨hkL⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) k
    have h1 : (ζ * w0) ^ k = ROOTS_a P Q s := by rw [mul_pow, hζ.pow_eq_one, one_mul, hw0]
    have h3 := H _ hw0
    have h4 := H _ h1
    rw [mul_pow, h3, mul_one] at h4
    have hdvd : k ∣ tcard P Q p := hζ.dvd_of_pow_eq_one _ h4
    refine ⟨hdvd, ?_⟩
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.mul_div_cancel_left t hk0]
    show ROOTS_a P Q s ^ t = 1
    rw [← hw0, ← pow_mul, ← ht]
    exact h3
  · rintro ⟨⟨t, ht⟩, H⟩ w hw
    rw [ht, Nat.mul_div_cancel_left t hk0] at H
    rw [ht, pow_mul, hw]
    exact H

end LucasArtin

#print axioms LucasArtin.divPolySeparableMod
#print axioms LucasArtin.torusRootsMod