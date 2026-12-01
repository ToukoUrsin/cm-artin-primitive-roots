/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part CROOTS: the pieces DivPolySeparableMod and CircleRootsMod, and the by-product
CROOTS_rot_pow_circleCard (the point P has order dividing circleCard p).

Method: in an algebraically closed field L of characteristic p (p prime, p ∤ 10 k) with
ι² = -1 put a = 3/5 + ι 4/5.  The roots of D_k(X, 25) - 6·5^(k-1) in L are the k distinct
elements 5 (w + w⁻¹), w^k = a; such a root lies in F_p iff w ^ circleCard p = 1.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CROOTSA

open Polynomial

namespace CircleArtin

/-! ### The roots in an algebraically closed field -/

section roots

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- The roots of F = D_k(X, 25) - 6·5^(k-1) are the k distinct elements 5 (w + w⁻¹),
w^k = a. -/
theorem CROOTS_roots (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (h5 : (5 : L) ≠ 0)
    (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1) (h6 : 5 * (a + a⁻¹) = 6) :
    (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots.Nodup ∧
    Multiset.card (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots = k ∧
    ∀ x : L, x ∈ (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots ↔
      ∃ w : L, w ^ k = a ∧ 5 * (w + w⁻¹) = x := by
  classical
  have hF : dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1)) ≠ 0 := CROOTS_divPoly_ne_zero k hk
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
  have hRcard : (W.image (fun w => 5 * (w + w⁻¹))).card = k := by
    rw [Finset.card_image_of_injOn, hWcard]
    intro w hw w' hw' h
    have hw1 := (hW w).mp (Finset.mem_coe.mp hw)
    have hw1' := (hW w').mp (Finset.mem_coe.mp hw')
    have h' : w + w⁻¹ = w' + w'⁻¹ := mul_left_cancel₀ h5 h
    rcases CROOTS_add_inv_eq (hne w hw1) (hne w' hw1') h' with h1 | h1
    · exact h1
    · exfalso
      apply haa
      calc a * a = w ^ k * w' ^ k := by rw [hw1, hw1']
        _ = 1 := by rw [← mul_pow, h1, one_pow]
  have hRsub : W.image (fun w => 5 * (w + w⁻¹)) ⊆
      (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots.toFinset := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hF]
    exact CROOTS_eval_root k hk a ha h6 w ((hW w).mp hw)
  have hcard_le : Multiset.card (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots ≤ k :=
    (card_roots' _).trans (CROOTS_divPoly_natDegree_le k)
  have htf := Multiset.toFinset_card_le (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots
  have hRle := Finset.card_le_card hRsub
  have heq := Finset.eq_of_subset_of_card_le hRsub (by omega)
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), by omega, fun x => ?_⟩
  rw [← Multiset.mem_toFinset, ← heq, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hW w).mp hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hW w).mpr hw, rfl⟩

theorem CROOTS_separable (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0) (h5 : (5 : L) ≠ 0)
    (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1) (h6 : 5 * (a + a⁻¹) = 6) :
    (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).Separable :=
  (nodup_roots_iff_of_splits (CROOTS_divPoly_ne_zero k hk) (IsAlgClosed.splits _)).mp
    (CROOTS_roots k hk hkL h5 a ha haa h6).1

end roots

/-! ### Rational roots -/

section rational

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]

theorem CROOTS_map_map (k : ℕ) :
    ((divPolyZ k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) L) =
      dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1)) := by
  rw [Polynomial.map_map, ← CROOTS_map_divPolyZ,
    show (algebraMap (ZMod p) L).comp (Int.castRingHom (ZMod p)) = Int.castRingHom L from
      RingHom.ext_int _ _]

/-- All roots are rational iff all w with w^k = a satisfy w^n = 1, when rationality of
5 (w + w⁻¹) is equivalent to w^n = 1. -/
theorem CROOTS_hasAllRoots_iff [IsAlgClosed L] (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0)
    (h5 : (5 : L) ≠ 0) (a : L) (ha : a ≠ 0) (haa : a * a ≠ 1) (h6 : 5 * (a + a⁻¹) = 6) (n : ℕ)
    (H : ∀ w : L, w ^ k = a →
      ((∃ y : ZMod p, algebraMap (ZMod p) L y = 5 * (w + w⁻¹)) ↔ w ^ n = 1)) :
    HasAllRootsMod k p ↔ ∀ w : L, w ^ k = a → w ^ n = 1 := by
  classical
  obtain ⟨hnd, hc, hmem⟩ := CROOTS_roots k hk hkL h5 a ha haa h6
  have hF : dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1)) ≠ 0 := CROOTS_divPoly_ne_zero k hk
  have hinj := (algebraMap (ZMod p) L).injective
  have hroot : ∀ y : ZMod p, ((divPolyZ k).map (Int.castRingHom (ZMod p))).IsRoot y ↔
      algebraMap (ZMod p) L y ∈ (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots := by
    intro y
    have e : eval (algebraMap (ZMod p) L y)
        (((divPolyZ k).map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) L)) =
        algebraMap (ZMod p) L (eval y ((divPolyZ k).map (Int.castRingHom (ZMod p)))) := by
      rw [eval_map, eval₂_at_apply]
    rw [mem_roots hF, ← CROOTS_map_map (p := p), IsRoot.def, IsRoot.def, e, map_eq_zero]
  have htc : (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  constructor
  · rintro ⟨s, hs, hsr⟩ w hw
    have hsub : s.image (algebraMap (ZMod p) L) ⊆
        (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots.toFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset]
      exact (hroot y).mp (hsr y hy)
    have hcs : (s.image (algebraMap (ZMod p) L)).card = k := by
      rw [Finset.card_image_of_injective _ hinj, hs]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx : 5 * (w + w⁻¹) ∈ s.image (algebraMap (ZMod p) L) := by
      rw [heq, Multiset.mem_toFinset, hmem]
      exact ⟨w, hw, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx
    exact (H w hw).mp ⟨y, hy⟩
  · intro h
    refine ⟨Finset.univ.filter (fun y : ZMod p => algebraMap (ZMod p) L y ∈
      (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).roots), ?_, ?_⟩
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

/-- 5 (w + w⁻¹) lies in the prime field iff w^n = 1 (n = p - 1 or p + 1 according to the
action of Frobenius on a). -/
theorem CROOTS_rational_iff [CharP L p] (h5 : (5 : L) ≠ 0) (n : ℕ) (a : L) (ha : a ≠ 0)
    (haa : a * a ≠ 1)
    (hfrob : (a ^ p = a ∧ n = p - 1) ∨ (a ^ p = a⁻¹ ∧ n = p + 1)) (k : ℕ) (hk : k ≠ 0)
    (w : L) (hw : w ^ k = a) :
    (∃ y : ZMod p, algebraMap (ZMod p) L y = 5 * (w + w⁻¹)) ↔ w ^ n = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at hw
    exact ha hw.symm
  have hwp0 : w ^ p ≠ 0 := pow_ne_zero _ hw0
  have h5m : algebraMap (ZMod p) L 5 = 5 := map_ofNat _ 5
  have h5p : (5 : L) ^ p = 5 := by
    calc (5 : L) ^ p = (algebraMap (ZMod p) L 5) ^ p := by rw [h5m]
      _ = algebraMap (ZMod p) L (5 ^ p) := (map_pow _ _ _).symm
      _ = 5 := by rw [ZMod.pow_card, h5m]
  have e : (5 * (w + w⁻¹)) ^ p = 5 * (w ^ p + (w ^ p)⁻¹) := by
    rw [mul_pow, add_pow_char, inv_pow, h5p]
  have key : 5 * (w ^ p + (w ^ p)⁻¹) = 5 * (w + w⁻¹) ↔ (w ^ p = w ∨ w ^ p * w = 1) := by
    constructor
    · intro h
      exact CROOTS_add_inv_eq hwp0 hw0 (mul_left_cancel₀ h5 h)
    · rintro (h | h)
      · rw [h]
      · have h1 : w ^ p = w⁻¹ := eq_inv_of_mul_eq_one_left h
        rw [h1, inv_inv, add_comm]
  rw [CROOTS_mem_range_iff, e, key]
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

/-- The element a = 3/5 + ι 4/5. -/
noncomputable def CROOTS_a (p : ℕ) {L : Type*} [Field L] [Algebra (ZMod p) L] (ι : L) : L :=
  algebraMap (ZMod p) L (3 * 5⁻¹) + ι * algebraMap (ZMod p) L (4 * 5⁻¹)

theorem CROOTS_setup [CharP L p] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (ι : L) (hι : ι ^ 2 = -1) :
    (2 : L) ≠ 0 ∧ (5 : L) ≠ 0 ∧ CROOTS_a p ι ≠ 0 ∧
    CROOTS_a p ι *
      (algebraMap (ZMod p) L (3 * 5⁻¹) - ι * algebraMap (ZMod p) L (4 * 5⁻¹)) = 1 ∧
    CROOTS_a p ι * CROOTS_a p ι ≠ 1 ∧ 5 * (CROOTS_a p ι + (CROOTS_a p ι)⁻¹) = 6 ∧
    ((CROOTS_a p ι ^ p = CROOTS_a p ι ∧ circleCard p = p - 1) ∨
      (CROOTS_a p ι ^ p = (CROOTS_a p ι)⁻¹ ∧ circleCard p = p + 1)) := by
  have hpp : p.Prime := Fact.out
  have h2 : (2 : L) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : L) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff L p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h')
  have h5 : (5 : L) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : L) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff L p] at h'
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp h')
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  have e5 : (5 : L) * 5⁻¹ = 1 := mul_inv_cancel₀ h5
  have hc : algebraMap (ZMod p) L (3 * 5⁻¹) = 3 * 5⁻¹ := by
    rw [map_mul, map_inv₀, map_ofNat, map_ofNat]
  have hs : algebraMap (ZMod p) L (4 * 5⁻¹) = 4 * 5⁻¹ := by
    rw [map_mul, map_inv₀, map_ofNat, map_ofNat]
  have hmul : CROOTS_a p ι *
      (algebraMap (ZMod p) L (3 * 5⁻¹) - ι * algebraMap (ZMod p) L (4 * 5⁻¹)) = 1 := by
    rw [CROOTS_a, hc, hs]
    linear_combination (-16 * (5 : L)⁻¹ ^ 2) * hι + (5 * (5 : L)⁻¹ + 1) * e5
  have ha0 : CROOTS_a p ι ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : (CROOTS_a p ι)⁻¹ =
      algebraMap (ZMod p) L (3 * 5⁻¹) - ι * algebraMap (ZMod p) L (4 * 5⁻¹) :=
    inv_eq_of_mul_eq_one_right hmul
  have haa : CROOTS_a p ι * CROOTS_a p ι ≠ 1 := by
    intro h
    have h1 : CROOTS_a p ι =
        algebraMap (ZMod p) L (3 * 5⁻¹) - ι * algebraMap (ZMod p) L (4 * 5⁻¹) :=
      mul_left_cancel₀ ha0 (h.trans hmul.symm)
    rw [CROOTS_a, hs] at h1
    have h3 : (2 : L) * 2 * 2 * ι * 5⁻¹ = 0 := by linear_combination h1
    simp [h2, hι0, h5] at h3
  have h6 : 5 * (CROOTS_a p ι + (CROOTS_a p ι)⁻¹) = 6 := by
    rw [hinv, CROOTS_a, hc]
    linear_combination 6 * e5
  have hap : CROOTS_a p ι ^ p =
      algebraMap (ZMod p) L (3 * 5⁻¹) + ι ^ p * algebraMap (ZMod p) L (4 * 5⁻¹) := by
    rw [CROOTS_a, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hι4 : ι ^ 4 = 1 := by linear_combination (ι ^ 2 - 1) * hι
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  refine ⟨h2, h5, ha0, hmul, haa, h6, ?_⟩
  rcases hodd with h1 | h3
  · left
    refine ⟨?_, by simp [circleCard, h1]⟩
    have hp4 : p = 4 * (p / 4) + 1 := by omega
    have hιp : ι ^ p = ι := by
      rw [hp4, pow_succ, pow_mul, hι4, one_pow, one_mul]
    rw [hap, hιp, CROOTS_a]
  · right
    refine ⟨?_, by simp [circleCard, h3]⟩
    have hp4 : p = 4 * (p / 4) + 3 := by omega
    have hιp : ι ^ p = -ι := by
      rw [hp4, pow_add, pow_mul, hι4, one_pow, one_mul]
      linear_combination ι * hι
    rw [hap, hιp, hinv]
    ring

end rational

/-! ### The pieces -/

/-- The point P = (3/5, 4/5) has order dividing circleCard p. -/
theorem CROOTS_rot_pow_circleCard :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → rot p ^ circleCard p = 1 := by
  intro p hp hp2 hp5
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, h5, ha0, hmul, haa, h6, hfrob⟩ := CROOTS_setup hp2 hp5 ι hι
  rw [CROOTS_rot_pow_eq_one_iff h2 ι hι hmul]
  show CROOTS_a p ι ^ circleCard p = 1
  rcases hfrob with ⟨hf, hn⟩ | ⟨hf, hn⟩
  · rw [hn]
    have h1 : CROOTS_a p ι ^ (p - 1) * CROOTS_a p ι = CROOTS_a p ι := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      exact hf
    exact mul_right_cancel₀ ha0 (h1.trans (one_mul _).symm)
  · rw [hn, pow_succ, hf]
    exact inv_mul_cancel₀ ha0

theorem divPolySeparableMod : DivPolySeparableMod := by
  intro k p hk hp hdiv
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hpk : ¬ p ∣ k := fun h => hdiv (dvd_mul_of_dvd_right h 10)
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, h5, ha0, hmul, haa, h6, hfrob⟩ := CROOTS_setup hp2 hp5 ι hι
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  rw [← separable_map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), CROOTS_map_map]
  exact CROOTS_separable k hk hkL h5 _ ha0 haa h6

theorem circleRootsMod : CircleRootsMod := by
  intro k p hk hp hdiv
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hdiv (dvd_mul_of_dvd_left (by norm_num) k)
  have hpk : ¬ p ∣ k := fun h => hdiv (dvd_mul_of_dvd_right h 10)
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, h5, ha0, hmul, haa, h6, hfrob⟩ := CROOTS_setup hp2 hp5 ι hι
  have hkL : (k : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpk
  rw [CROOTS_hasAllRoots_iff k hk hkL h5 (CROOTS_a p ι) ha0 haa h6 (circleCard p)
    (fun w hw => CROOTS_rational_iff h5 (circleCard p) (CROOTS_a p ι) ha0 haa hfrob k hk w hw),
    CROOTS_rot_pow_eq_one_iff h2 ι hι hmul]
  constructor
  · intro h
    obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (CROOTS_a p ι) hk0
    have : NeZero (k : AlgebraicClosure (ZMod p)) := ⟨hkL⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) k
    have h1 : (ζ * w0) ^ k = CROOTS_a p ι := by rw [mul_pow, hζ.pow_eq_one, one_mul, hw0]
    have h3 := h _ hw0
    have h4 := h _ h1
    rw [mul_pow, h3, mul_one] at h4
    have hdvd : k ∣ circleCard p := hζ.dvd_of_pow_eq_one _ h4
    refine ⟨hdvd, ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_div_cancel_left m hk0]
    show CROOTS_a p ι ^ m = 1
    rw [← hw0, ← pow_mul, ← hm]
    exact h3
  · rintro ⟨⟨m, hm⟩, h⟩ w hw
    rw [hm, Nat.mul_div_cancel_left m hk0] at h
    rw [hm, pow_mul, hw]
    exact h

end CircleArtin

#print axioms CircleArtin.divPolySeparableMod
#print axioms CircleArtin.circleRootsMod
#print axioms CircleArtin.CROOTS_rot_pow_circleCard
