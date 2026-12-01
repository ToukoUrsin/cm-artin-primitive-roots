/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PROOTS, helper file for GaussSplitting (port of CircleArtin/W/GSPLITA.lean to pi = m + n i,
30 November 2026).  The polynomial Y^(2k) - 2A·l^(k-1) Y^k + (l²)^k: reduction, degree,
separability, its roots (y/l)^k = a or a⁻¹ where l (a + a⁻¹) = 2A.  The generic lemmas
GSPLIT_separable_gen and GSPLIT_allRoots_iff are used from CircleArtin/W/GSPLITA.lean.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.GSPLITA
import PiArtin.W.ROOTSA

open Polynomial

namespace PiArtin

/-! ### The polynomial -/

/-- The reduction of kumPolyZ m n k in any commutative ring. -/
theorem GSPLIT_map_kumPolyZ {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) :
    (kumPolyZ m n k).map (Int.castRingHom R) =
      X ^ (2 * k) - C (2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1)) * X ^ k +
        C ((((ell m n : ℤ) : R) ^ 2) ^ k) := by
  rw [kumPolyZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, map_X, map_C, map_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem GSPLIT_eval {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) (y : R) :
    ((kumPolyZ m n k).map (Int.castRingHom R)).eval y =
      y ^ (2 * k) - 2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1) * y ^ k +
        (((ell m n : ℤ) : R) ^ 2) ^ k := by
  rw [GSPLIT_map_kumPolyZ]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]

theorem GSPLIT_kumPolyZ_eq (m n : ℤ) (k : ℕ) :
    kumPolyZ m n k = X ^ (2 * k) +
      (C ((ell m n ^ 2) ^ k) - C (2 * reA m n * ell m n ^ (k - 1)) * X ^ k) := by
  rw [kumPolyZ]; ring

theorem GSPLIT_degree_lt {k : ℕ} (hk : k ≠ 0) (c d : ℤ) :
    (C d - C c * X ^ k : ℤ[X]).degree < ((2 * k : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < 2 * k))
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le k _) (by exact_mod_cast (by omega : k < 2 * k))

/-- kumPolyZ m n k is monic (k ≥ 1). -/
theorem GSPLIT_kumPolyZ_monic (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : (kumPolyZ m n k).Monic := by
  rw [GSPLIT_kumPolyZ_eq]
  exact monic_X_pow_add (GSPLIT_degree_lt hk _ _)

/-- kumPolyZ m n k has degree 2k (k ≥ 1). -/
theorem GSPLIT_kumPolyZ_natDegree (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ m n k).natDegree = 2 * k := by
  rw [GSPLIT_kumPolyZ_eq, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact GSPLIT_degree_lt hk _ _

/-- The reduction of kumPolyZ m n k is separable over a field in which 2, l, B, k are nonzero:
4 (l²)^k - (2A l^(k-1))² = (2 l^(k-1) B)². -/
theorem GSPLIT_separable (m n : ℤ) {F : Type*} [Field F] (k : ℕ) (hk : k ≠ 0)
    (hkF : (k : F) ≠ 0) (h2 : (2 : F) ≠ 0) (hl : ((ell m n : ℤ) : F) ≠ 0)
    (hB : ((imB m n : ℤ) : F) ≠ 0) :
    ((kumPolyZ m n k).map (Int.castRingHom F)).Separable := by
  rw [GSPLIT_map_kumPolyZ]
  refine CircleArtin.GSPLIT_separable_gen k hk hkF _ _ (pow_ne_zero _ (pow_ne_zero _ hl)) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have e : (4 : F) * (((ell m n : ℤ) : F) ^ 2) ^ (j + 1) -
      (2 * ((reA m n : ℤ) : F) * ((ell m n : ℤ) : F) ^ j) ^ 2 =
      (2 * ((ell m n : ℤ) : F) ^ j * ((imB m n : ℤ) : F)) ^ 2 := by
    linear_combination (-4 * (((ell m n : ℤ) : F) ^ j) ^ 2) * ROOTS_AB_sq (R := F) m n
  rw [e]
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hl)) hB)

/-! ### The roots -/

/-- y is a root of Y^(2k) - 2A·l^(k-1) Y^k + (l²)^k iff (y/l)^k is a or a⁻¹, where
l (a + a⁻¹) = 2A. -/
theorem GSPLIT_root_iff {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0) (l A : L) (hl : l ≠ 0)
    (a : L) (ha : a ≠ 0) (h6 : l * (a + a⁻¹) = 2 * A) (y : L) :
    y ^ (2 * k) - 2 * A * l ^ (k - 1) * y ^ k + (l ^ 2) ^ k = 0 ↔
      ((y / l) ^ k = a ∨ (y / l) ^ k = a⁻¹) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have e5 : l * (y / l) = y := mul_div_cancel₀ y hl
  have hy : y ^ (j + 1) = l ^ j * l * (y / l) ^ (j + 1) := by
    rw [← pow_succ, ← mul_pow, e5]
  have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have key : y ^ (2 * (j + 1)) - 2 * A * l ^ j * y ^ (j + 1) + (l ^ 2) ^ (j + 1) =
      l ^ 2 * (l ^ j) ^ 2 * (((y / l) ^ (j + 1) - a) * ((y / l) ^ (j + 1) - a⁻¹)) := by
    linear_combination (y ^ (j + 1) + l ^ j * l * (y / l) ^ (j + 1) - 2 * A * l ^ j) * hy +
      (l * (l ^ j) ^ 2 * (y / l) ^ (j + 1)) * h6 - (l ^ 2 * (l ^ j) ^ 2) * haa
  have hne : l ^ 2 * (l ^ j) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ (pow_ne_zero _ hl))
  rw [key, mul_eq_zero, or_iff_right hne, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- All roots of Y^(2k) - 2A·l^(k-1) Y^k + (l²)^k are fixed by Frobenius iff every w with
w^k = a or a⁻¹ has w^(p-1) = 1 (l is fixed by Frobenius). -/
theorem GSPLIT_rational_iff {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    (k : ℕ) (hk : k ≠ 0) (l A : L) (hl : l ≠ 0) (hlp : l ^ p = l) (a : L) (ha : a ≠ 0)
    (h6 : l * (a + a⁻¹) = 2 * A) :
    (∀ y : L, y ^ (2 * k) - 2 * A * l ^ (k - 1) * y ^ k + (l ^ 2) ^ k = 0 → y ^ p = y) ↔
      ∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ^ (p - 1) = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hw0 : ∀ w : L, (w ^ k = a ∨ w ^ k = a⁻¹) → w ≠ 0 := by
    rintro w h rfl
    rw [zero_pow hk] at h
    rcases h with h | h
    · exact ha h.symm
    · exact inv_ne_zero ha h.symm
  constructor
  · intro H w hw
    have hroot : (l * w) ^ (2 * k) - 2 * A * l ^ (k - 1) * (l * w) ^ k + (l ^ 2) ^ k = 0 := by
      rw [GSPLIT_root_iff k hk l A hl a ha h6, mul_div_cancel_left₀ w hl]
      exact hw
    have h1 := H _ hroot
    rw [mul_pow, hlp] at h1
    have h2 : w ^ p = w := mul_left_cancel₀ hl h1
    have h3 : w ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul]
      exact h2
    exact mul_right_cancel₀ (hw0 w hw) h3
  · intro H y hy
    rw [GSPLIT_root_iff k hk l A hl a ha h6] at hy
    have h1 := H _ hy
    have h2 : (y / l) ^ p = y / l := by
      calc (y / l) ^ p = (y / l) ^ (p - 1) * (y / l) := by
            rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = y / l := by rw [h1, one_mul]
    rw [div_pow, hlp] at h2
    exact (div_left_inj₀ hl).mp h2

end PiArtin

#print axioms PiArtin.GSPLIT_separable
#print axioms PiArtin.GSPLIT_rational_iff
