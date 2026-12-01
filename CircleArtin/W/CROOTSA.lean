/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part CROOTS, helper file A: generic lemmas for the pieces DivPolySeparableMod and
CircleRootsMod (Dickson polynomials D_n(X, c), the link between the rotation matrix and
a = c + ι s, elements of the prime field inside a field of characteristic p).
-/
import Mathlib
import CircleArtin.Interfaces

open Polynomial

namespace CircleArtin

/-! ### Dickson polynomials -/

/-- D_n(u + b, u b) = u^n + b^n. -/
theorem CROOTS_dickson_eval {R : Type*} [CommRing R] (c u b : R) (h : u * b = c) :
    ∀ n : ℕ, (dickson 1 c n).eval (u + b) = u ^ n + b ^ n
  | 0 => by
    simp only [pow_zero, dickson_zero]; norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, CROOTS_dickson_eval c u b h _, eval_X, dickson_add_two, eval_C]
    rw [← h]; ring

theorem CROOTS_dickson_natDegree_le {R : Type*} [CommRing R] (c : R) :
    ∀ n : ℕ, (dickson 1 c n).natDegree ≤ n
  | 0 => by
    rw [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | 1 => by simp [natDegree_X_le]
  | n + 2 => by
    rw [dickson_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := CROOTS_dickson_natDegree_le c (n + 1)
      have h1 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    · exact (natDegree_C_mul_le _ _).trans ((CROOTS_dickson_natDegree_le c n).trans (by omega))

theorem CROOTS_dickson_coeff {R : Type*} [CommRing R] (c : R) :
    ∀ n : ℕ, 1 ≤ n → (dickson 1 c n).coeff n = 1
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [dickson_add_two, coeff_sub, coeff_X_mul, coeff_C_mul,
      CROOTS_dickson_coeff c (n + 1) (by omega),
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (CROOTS_dickson_natDegree_le c n) (by omega))]
    simp

/-- The reduction of divPolyZ k in any commutative ring. -/
theorem CROOTS_map_divPolyZ {R : Type*} [CommRing R] (k : ℕ) :
    (divPolyZ k).map (Int.castRingHom R) = dickson 1 (25 : R) k - C ((6 : R) * 5 ^ (k - 1)) := by
  rw [divPolyZ, Polynomial.map_sub, map_dickson, map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem CROOTS_divPoly_natDegree_le {R : Type*} [CommRing R] (k : ℕ) :
    (dickson 1 (25 : R) k - C ((6 : R) * 5 ^ (k - 1))).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le (CROOTS_dickson_natDegree_le _ k) (by rw [natDegree_C]; exact Nat.zero_le _))

theorem CROOTS_divPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) (hk : k ≠ 0) :
    dickson 1 (25 : R) k - C ((6 : R) * 5 ^ (k - 1)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : R[X] => q.coeff k) h
  simp only [coeff_sub, CROOTS_dickson_coeff (25 : R) k (by omega), coeff_C, hk, ↓reduceIte,
    sub_zero, coeff_zero] at h1
  exact one_ne_zero h1

/-- x = 5 (w + w⁻¹) is a root when w^k = a and 5 (a + a⁻¹) = 6. -/
theorem CROOTS_eval_root {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0)
    (a : L) (ha : a ≠ 0) (h6 : 5 * (a + a⁻¹) = 6) (w : L) (hw : w ^ k = a) :
    (dickson 1 (25 : L) k - C ((6 : L) * 5 ^ (k - 1))).eval (5 * (w + w⁻¹)) = 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at hw
    exact ha hw.symm
  have e : (5 : L) * (w + w⁻¹) = 5 * w + 5 * w⁻¹ := by ring
  have hprod : (5 * w) * (5 * w⁻¹) = (25 : L) := by
    have : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    linear_combination 25 * this
  rw [eval_sub, eval_C, e, CROOTS_dickson_eval (25 : L) (5 * w) (5 * w⁻¹) hprod k, mul_pow,
    mul_pow, inv_pow, hw]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  linear_combination (5 : L) ^ j * h6

/-! ### Elementary field facts -/

theorem CROOTS_add_inv_eq {L : Type*} [Field L] {w w' : L} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : w + w⁻¹ = w' + w'⁻¹) : w = w' ∨ w * w' = 1 := by
  have e1 : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
  have e2 : w'⁻¹ * w' = 1 := inv_mul_cancel₀ hw'
  have : (w - w') * (w * w' - 1) = 0 := by
    linear_combination (w * w') * h - w' * e1 + w * e2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- An element of a field of characteristic p lies in the prime field iff it is fixed by
Frobenius. -/
theorem CROOTS_mem_range_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (x : L) : (∃ y : ZMod p, algebraMap (ZMod p) L y = x) ↔ x ^ p = x := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_pow, ZMod.pow_card]
  · intro hx
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hne : (X ^ p - X : L[X]) ≠ 0 := by
      intro h
      have := natDegree_X_pow_sub_X (R := L) hp1
      rw [h, natDegree_zero] at this
      omega
    set S : Finset L := Finset.univ.image (algebraMap (ZMod p) L) with hS
    have hcardS : S.card = p := by
      rw [hS, Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective,
        Finset.card_univ, ZMod.card]
    have hsub : S ⊆ (X ^ p - X : L[X]).roots.toFinset := by
      intro z hz
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hne]
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X]
      rw [← map_pow, ZMod.pow_card, sub_self]
    have hle : (X ^ p - X : L[X]).roots.toFinset.card ≤ S.card := by
      rw [hcardS]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [natDegree_X_pow_sub_X hp1]
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have hxm : x ∈ S := by
      rw [heq, Multiset.mem_toFinset, mem_roots hne]
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X]
      rw [hx, sub_self]
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hxm
    exact ⟨y, hy⟩

/-! ### The rotation matrix and a = c + ι s -/

theorem CROOTS_mat_pow {F L : Type*} [CommRing F] [CommRing L] (φ : F →+* L) (ι : L)
    (hι : ι ^ 2 = -1) (c s : F) (m : ℕ) :
    ∃ x y : F, (!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) F) ^ m = !![x, -y; y, x] ∧
      φ x + ι * φ y = (φ c + ι * φ s) ^ m ∧ φ x - ι * φ y = (φ c - ι * φ s) ^ m := by
  induction m with
  | zero =>
    refine ⟨1, 0, ?_, by simp, by simp⟩
    rw [pow_zero, Matrix.one_fin_two, neg_zero]
  | succ m ih =>
    obtain ⟨x, y, h1, h2, h3⟩ := ih
    refine ⟨x * c - y * s, x * s + y * c, ?_, ?_, ?_⟩
    · rw [pow_succ, h1, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · rw [pow_succ, ← h2]
      simp only [map_sub, map_add, map_mul]
      linear_combination (-(φ y * φ s)) * hι
    · rw [pow_succ, ← h3]
      simp only [map_sub, map_add, map_mul]
      linear_combination (-(φ y * φ s)) * hι

/-- rot p ^ m = 1 iff a ^ m = 1, a = c + ι s in an extension L of F_p with ι² = -1. -/
theorem CROOTS_rot_pow_eq_one_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] (h2 : (2 : L) ≠ 0) (ι : L) (hι : ι ^ 2 = -1)
    (hmul : (algebraMap (ZMod p) L (3 * 5⁻¹) + ι * algebraMap (ZMod p) L (4 * 5⁻¹)) *
      (algebraMap (ZMod p) L (3 * 5⁻¹) - ι * algebraMap (ZMod p) L (4 * 5⁻¹)) = 1) (m : ℕ) :
    rot p ^ m = 1 ↔
      (algebraMap (ZMod p) L (3 * 5⁻¹) + ι * algebraMap (ZMod p) L (4 * 5⁻¹)) ^ m = 1 := by
  obtain ⟨x, y, h1, h3, h4⟩ :=
    CROOTS_mat_pow (algebraMap (ZMod p) L) ι hι (3 * 5⁻¹ : ZMod p) (4 * 5⁻¹) m
  have hrot : rot p = !![3 * 5⁻¹, -(4 * 5⁻¹); 4 * 5⁻¹, 3 * 5⁻¹] := rfl
  rw [hrot, h1, ← h3]
  have hinj := (algebraMap (ZMod p) L).injective
  have hι0 : ι ≠ 0 := by
    rintro rfl
    norm_num at hι
  constructor
  · intro h
    have hx : x = 1 := by
      have := congrFun (congrFun h 0) 0
      simpa using this
    have hy : y = 0 := by
      have := congrFun (congrFun h 1) 0
      simpa using this
    rw [hx, hy]; simp
  · intro h
    have h' : algebraMap (ZMod p) L x - ι * algebraMap (ZMod p) L y = 1 := by
      have := congrArg (fun t => t ^ m) hmul
      simp only [mul_pow, one_pow] at this
      rw [← h3, h, one_mul, ← h4] at this
      exact this
    have hx1 : algebraMap (ZMod p) L x = 1 := by
      have : (2 : L) * (algebraMap (ZMod p) L x - 1) = 0 := by linear_combination h + h'
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h2
      · exact sub_eq_zero.mp h0
    have hy0 : algebraMap (ZMod p) L y = 0 := by
      have : ι * algebraMap (ZMod p) L y = 0 := by linear_combination h - hx1
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hι0
      · exact h0
    have hx : x = 1 := hinj (by rw [hx1, map_one])
    have hy : y = 0 := hinj (by rw [hy0, map_zero])
    rw [hx, hy, neg_zero, Matrix.one_fin_two]

end CircleArtin
