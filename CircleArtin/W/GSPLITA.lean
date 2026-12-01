/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part GSPLIT, helper file A: generic lemmas for the piece GaussSplitting.
The polynomial Y^(2k) - 6·5^(k-1) Y^k + 25^k: reduction, degree, separability, its roots
(y/5)^k = a or a⁻¹ where 5 (a + a⁻¹) = 6, and the criterion "all roots of a separable polynomial
over F_p lie in F_p" in terms of Frobenius on an algebraically closed extension.
-/
import Mathlib
import CircleArtin.InterfacesG
import CircleArtin.W.CROOTSA

open Polynomial

namespace CircleArtin

/-! ### The polynomial -/

/-- The reduction of kumPolyZ k in any commutative ring. -/
theorem GSPLIT_map_kumPolyZ {R : Type*} [CommRing R] (k : ℕ) :
    (kumPolyZ k).map (Int.castRingHom R) =
      X ^ (2 * k) - C ((6 : R) * 5 ^ (k - 1)) * X ^ k + C ((25 : R) ^ k) := by
  rw [kumPolyZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, map_X, map_C, map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem GSPLIT_eval {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    ((kumPolyZ k).map (Int.castRingHom R)).eval y =
      y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k := by
  rw [GSPLIT_map_kumPolyZ]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]

theorem GSPLIT_kumPolyZ_eq (k : ℕ) :
    kumPolyZ k = X ^ (2 * k) + (C ((25 : ℤ) ^ k) - C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k) := by
  rw [kumPolyZ]; ring

theorem GSPLIT_degree_lt {k : ℕ} (hk : k ≠ 0) :
    (C ((25 : ℤ) ^ k) - C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k).degree < ((2 * k : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < 2 * k))
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le k _) (by exact_mod_cast (by omega : k < 2 * k))

/-- kumPolyZ k is monic (k ≥ 1). -/
theorem GSPLIT_kumPolyZ_monic {k : ℕ} (hk : k ≠ 0) : (kumPolyZ k).Monic := by
  rw [GSPLIT_kumPolyZ_eq]
  exact monic_X_pow_add (GSPLIT_degree_lt hk)

/-- kumPolyZ k has degree 2k (k ≥ 1). -/
theorem GSPLIT_kumPolyZ_natDegree {k : ℕ} (hk : k ≠ 0) : (kumPolyZ k).natDegree = 2 * k := by
  rw [GSPLIT_kumPolyZ_eq, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact GSPLIT_degree_lt hk

/-- Y^(2k) - c Y^k + d is separable when k, d, 4d - c² are nonzero. -/
theorem GSPLIT_separable_gen {F : Type*} [Field F] (k : ℕ) (hk : k ≠ 0) (hkF : (k : F) ≠ 0)
    (c d : F) (hd : d ≠ 0) (he : 4 * d - c ^ 2 ≠ 0) :
    (X ^ (2 * k) - C c * X ^ k + C d : F[X]).Separable := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one] at *
  rw [separable_def]
  have e : (X ^ (2 * (j + 1)) - C c * X ^ (j + 1) + C d : F[X]) =
      X ^ (j + 1) * X ^ (j + 1) - C c * X ^ (j + 1) + C d := by ring
  have hder : derivative (X ^ (2 * (j + 1)) - C c * X ^ (j + 1) + C d : F[X]) =
      C ((j + 1 : ℕ) : F) * (X ^ j * (2 * X ^ (j + 1) - C c)) := by
    rw [e]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      Nat.add_sub_cancel, zero_mul, zero_add, add_zero]
    ring
  rw [hder]
  have hCd : (C d⁻¹ * C d : F[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  have hCe : (C (4 * d - c ^ 2)⁻¹ * (4 * C d - C c ^ 2) : F[X]) = 1 := by
    have : (4 * C d - C c ^ 2 : F[X]) = C (4 * d - c ^ 2) := by
      rw [C_sub, C_mul, C_pow]; rfl
    rw [this, ← C_mul, inv_mul_cancel₀ he, C_1]
  refine IsCoprime.mul_right ?_ (IsCoprime.mul_right ?_ ?_)
  · exact ⟨0, C (((j + 1 : ℕ) : F)⁻¹), by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hkF, C_1]⟩
  · refine IsCoprime.pow_right ?_
    refine ⟨C d⁻¹, -(C d⁻¹ * (X ^ (2 * j + 1) - C c * X ^ j)), ?_⟩
    linear_combination hCd
  · refine ⟨C (4 * d - c ^ 2)⁻¹ * 4, -(C (4 * d - c ^ 2)⁻¹ * (2 * X ^ (j + 1) - C c)), ?_⟩
    linear_combination hCe

theorem GSPLIT_pow25 {R : Type*} [CommRing R] (j : ℕ) : (25 : R) ^ j = (5 ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- The reduction of kumPolyZ k is separable over a field in which 2, 5, k are nonzero. -/
theorem GSPLIT_separable {F : Type*} [Field F] (k : ℕ) (hk : k ≠ 0) (hkF : (k : F) ≠ 0)
    (h2 : (2 : F) ≠ 0) (h5 : (5 : F) ≠ 0) :
    ((kumPolyZ k).map (Int.castRingHom F)).Separable := by
  rw [GSPLIT_map_kumPolyZ]
  refine GSPLIT_separable_gen k hk hkF _ _ (pow_ne_zero _ ?_) ?_
  · have : (25 : F) = 5 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h5
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have e : (4 : F) * 25 ^ (j + 1) - (6 * 5 ^ j) ^ 2 = 2 ^ 6 * (5 ^ j) ^ 2 := by
      rw [pow_succ, GSPLIT_pow25]; ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ (pow_ne_zero _ h5))

/-! ### The roots -/

/-- y is a root of Y^(2k) - 6·5^(k-1) Y^k + 25^k iff (y/5)^k is a or a⁻¹, where
5 (a + a⁻¹) = 6. -/
theorem GSPLIT_root_iff {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0) (h5 : (5 : L) ≠ 0)
    (a : L) (ha : a ≠ 0) (h6 : 5 * (a + a⁻¹) = 6) (y : L) :
    y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k = 0 ↔
      ((y / 5) ^ k = a ∨ (y / 5) ^ k = a⁻¹) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h25 : (25 : L) ^ j = (5 ^ j) ^ 2 := GSPLIT_pow25 j
  have e5 : 5 * (y / 5) = y := by field_simp
  have hy : y ^ (j + 1) = 5 ^ j * 5 * (y / 5) ^ (j + 1) := by
    rw [← pow_succ, ← mul_pow, e5]
  have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have key : y ^ (2 * (j + 1)) - 6 * 5 ^ j * y ^ (j + 1) + 25 ^ (j + 1) =
      25 * (5 ^ j) ^ 2 * (((y / 5) ^ (j + 1) - a) * ((y / 5) ^ (j + 1) - a⁻¹)) := by
    linear_combination (y ^ (j + 1) + 5 ^ j * 5 * (y / 5) ^ (j + 1) - 6 * 5 ^ j) * hy + 25 * h25 +
      (5 * (5 ^ j) ^ 2 * (y / 5) ^ (j + 1)) * h6 - (25 * (5 ^ j) ^ 2) * haa
  have hne : (25 : L) * (5 ^ j) ^ 2 ≠ 0 := by
    have : (25 : L) = 5 ^ 2 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h5) (pow_ne_zero _ (pow_ne_zero _ h5))
  rw [key, mul_eq_zero, or_iff_right hne, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- All roots of Y^(2k) - 6·5^(k-1) Y^k + 25^k are fixed by Frobenius iff every w with
w^k = a or a⁻¹ has w^(p-1) = 1. -/
theorem GSPLIT_rational_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (k : ℕ) (hk : k ≠ 0) (h5 : (5 : L) ≠ 0) (a : L) (ha : a ≠ 0) (h6 : 5 * (a + a⁻¹) = 6) :
    (∀ y : L, y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k = 0 → y ^ p = y) ↔
      ∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ^ (p - 1) = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h5m : algebraMap (ZMod p) L 5 = 5 := map_ofNat _ 5
  have h5p : (5 : L) ^ p = 5 := by
    calc (5 : L) ^ p = (algebraMap (ZMod p) L 5) ^ p := by rw [h5m]
      _ = algebraMap (ZMod p) L (5 ^ p) := (map_pow _ _ _).symm
      _ = 5 := by rw [ZMod.pow_card, h5m]
  have hw0 : ∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ≠ 0 := by
    rintro w h rfl
    rw [zero_pow hk] at h
    rcases h with h | h
    · exact ha h.symm
    · exact inv_ne_zero ha h.symm
  constructor
  · intro H w hw
    have hroot : (5 * w) ^ (2 * k) - 6 * 5 ^ (k - 1) * (5 * w) ^ k + 25 ^ k = 0 := by
      rw [GSPLIT_root_iff k hk h5 a ha h6, mul_div_cancel_left₀ w h5]
      exact hw
    have h1 := H _ hroot
    rw [mul_pow, h5p] at h1
    have h2 : w ^ p = w := mul_left_cancel₀ h5 h1
    have h3 : w ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul]
      exact h2
    exact mul_right_cancel₀ (hw0 w hw) h3
  · intro H y hy
    rw [GSPLIT_root_iff k hk h5 a ha h6] at hy
    have h1 := H _ hy
    have h2 : (y / 5) ^ p = y / 5 := by
      calc (y / 5) ^ p = (y / 5) ^ (p - 1) * (y / 5) := by
            rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = y / 5 := by rw [h1, one_mul]
    rw [div_pow, h5p] at h2
    exact (div_left_inj₀ h5).mp h2

/-! ### Rational roots of a separable polynomial over the prime field -/

/-- A separable polynomial over F_p has deg-many roots in F_p iff all its roots in an algebraically
closed extension are fixed by Frobenius. -/
theorem GSPLIT_allRoots_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    [IsAlgClosed L] (g : (ZMod p)[X]) (hsep : g.Separable) :
    (∃ s : Finset (ZMod p), s.card = g.natDegree ∧ ∀ x ∈ s, g.IsRoot x) ↔
      ∀ y : L, (g.map (algebraMap (ZMod p) L)).eval y = 0 → y ^ p = y := by
  classical
  have hinj := (algebraMap (ZMod p) L).injective
  have hg0 : g ≠ 0 := hsep.ne_zero
  have hgL0 : g.map (algebraMap (ZMod p) L) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hg0
  have hnd : (g.map (algebraMap (ZMod p) L)).roots.Nodup := nodup_roots hsep.map
  have hc : Multiset.card (g.map (algebraMap (ZMod p) L)).roots = g.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have htc : (g.map (algebraMap (ZMod p) L)).roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  have hroot : ∀ y : ZMod p, g.IsRoot y ↔
      algebraMap (ZMod p) L y ∈ (g.map (algebraMap (ZMod p) L)).roots := by
    intro y
    rw [mem_roots hgL0, IsRoot.def, IsRoot.def, eval_map, eval₂_at_apply, map_eq_zero]
  constructor
  · rintro ⟨s, hs, hsr⟩ y hy
    have hsub : s.image (algebraMap (ZMod p) L) ⊆
        (g.map (algebraMap (ZMod p) L)).roots.toFinset := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset]
      exact (hroot z).mp (hsr z hz)
    have hcs : (s.image (algebraMap (ZMod p) L)).card = g.natDegree := by
      rw [Finset.card_image_of_injective _ hinj, hs]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx : y ∈ s.image (algebraMap (ZMod p) L) := by
      rw [heq, Multiset.mem_toFinset, mem_roots hgL0]
      exact hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    rw [← map_pow, ZMod.pow_card]
  · intro h
    refine ⟨Finset.univ.filter (fun y : ZMod p => algebraMap (ZMod p) L y ∈
      (g.map (algebraMap (ZMod p) L)).roots), ?_, ?_⟩
    · rw [← Finset.card_image_of_injective _ hinj]
      refine (congrArg Finset.card ?_).trans htc
      ext x
      rw [Finset.mem_image, Multiset.mem_toFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
      · intro hx
        obtain ⟨y, hy⟩ := (CROOTS_mem_range_iff x).mpr (h x ((mem_roots hgL0).mp hx))
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy]; exact hx⟩, hy⟩
    · intro x hx
      exact (hroot x).mpr (Finset.mem_filter.mp hx).2

end CircleArtin
