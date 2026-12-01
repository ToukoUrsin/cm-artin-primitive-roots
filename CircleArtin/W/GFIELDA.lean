/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELDA: basic facts on the Kummer polynomial `kumPolyZ k = Y^(2k) - 6·5^(k-1) Y^k + 25^k`:
monic of degree `2k`, its values, separable over every field in which `2·5·k ≠ 0`, roots are nonzero.
-/
import Mathlib
import CircleArtin.InterfacesG

open Polynomial

namespace CircleArtin

/-- `kumPolyZ k` is monic of degree `2k` (`k ≠ 0`). -/
theorem GFIELD_kumPolyZ_monic_natDegree {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ k).Monic ∧ (kumPolyZ k).natDegree = 2 * k := by
  have he : kumPolyZ k =
      X ^ (2 * k) - (C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k - C ((25 : ℤ) ^ k)) := by
    rw [kumPolyZ]; ring
  have hn : (C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k - C ((25 : ℤ) ^ k)).natDegree ≤ k := by
    compute_degree
  have hd : (C ((6 : ℤ) * 5 ^ (k - 1)) * X ^ k - C ((25 : ℤ) ^ k)).degree < ((2 * k : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (degree_le_of_natDegree_le hn) (by exact_mod_cast (by omega : k < 2 * k))
  rw [he]
  refine ⟨monic_X_pow_sub hd, ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem GFIELD_kumPolyZ_monic {k : ℕ} (hk : k ≠ 0) : (kumPolyZ k).Monic :=
  (GFIELD_kumPolyZ_monic_natDegree hk).1

theorem GFIELD_kumPolyZ_natDegree {k : ℕ} (hk : k ≠ 0) : (kumPolyZ k).natDegree = 2 * k :=
  (GFIELD_kumPolyZ_monic_natDegree hk).2

/-- `kumPolyZ k` over any commutative ring. -/
theorem GFIELD_map {R : Type*} [CommRing R] (k : ℕ) :
    (kumPolyZ k).map (Int.castRingHom R) =
      X ^ (2 * k) - C ((6 : R) * 5 ^ (k - 1)) * X ^ k + C ((25 : R) ^ k) := by
  rw [kumPolyZ]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul, map_pow, map_ofNat]

/-- The value of `kumPolyZ k` at a point of a commutative ring (`eval₂` form). -/
theorem GFIELD_eval {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    (kumPolyZ k).eval₂ (Int.castRingHom R) y = y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k := by
  rw [eval₂_eq_eval_map, GFIELD_map]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

/-- The value of `kumPolyZ k` at a point of a commutative ring (`map` + `eval` form). -/
theorem GFIELD_eval_map {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    ((kumPolyZ k).map (Int.castRingHom R)).eval y =
      y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k := by
  rw [eval_map, GFIELD_eval]

/-- The value of `kumPolyZ k` at a point of a commutative ring (`aeval` form). -/
theorem GFIELD_aeval {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    aeval y (kumPolyZ k) = y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k := by
  rw [aeval_def, algebraMap_int_eq, GFIELD_eval]

/-- The value of `kumPoly k` at a point of a `ℚ`-algebra. -/
theorem GFIELD_aeval_kumPoly {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (y : R) :
    aeval y (kumPoly k) = y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k := by
  rw [kumPoly, ← algebraMap_int_eq, aeval_map_algebraMap, GFIELD_aeval]

theorem GFIELD_kumPoly_monic {k : ℕ} (hk : k ≠ 0) : (kumPoly k).Monic :=
  (GFIELD_kumPolyZ_monic hk).map _

theorem GFIELD_kumPoly_natDegree {k : ℕ} (hk : k ≠ 0) : (kumPoly k).natDegree = 2 * k := by
  rw [kumPoly, (GFIELD_kumPolyZ_monic hk).natDegree_map, GFIELD_kumPolyZ_natDegree hk]

/-- The Bezout identity behind the separability of `kumPolyZ (m + 1)`: with `z = Y^(m+1)`,
`c = 5^m`, `f = z² - 6cz + 25c²`:
`(32(m+1)c + 6(m+1)z) f - Y (3z + 7c) f' = 800 (m+1) c³`. -/
theorem GFIELD_bezout {R : Type*} [CommRing R] (m : ℕ) :
    (C ((32 : R) * (m + 1) * 5 ^ m) + C ((6 : R) * (m + 1)) * X ^ (m + 1)) *
        (X ^ (2 * (m + 1)) - C ((6 : R) * 5 ^ (m + 1 - 1)) * X ^ (m + 1) + C ((25 : R) ^ (m + 1))) -
      X * (C (3 : R) * X ^ (m + 1) + C ((7 : R) * 5 ^ m)) *
        derivative (X ^ (2 * (m + 1)) - C ((6 : R) * 5 ^ (m + 1 - 1)) * X ^ (m + 1) +
          C ((25 : R) ^ (m + 1))) =
      C ((800 : R) * (m + 1) * (5 ^ m) ^ 3) := by
  have h25 : (25 : R[X]) ^ (m + 1) = 25 * (5 ^ m) ^ 2 := by
    rw [pow_succ, show (25 : R[X]) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    ring
  have h21 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simp only [Nat.add_sub_cancel, derivative_add, derivative_sub, derivative_C, derivative_C_mul,
    derivative_X_pow, h21, add_zero]
  simp only [map_mul, map_pow, map_add, map_ofNat, map_natCast, map_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, h25]
  ring

/-- `kumPolyZ k` is separable over every field in which `2·5·k ≠ 0`. -/
theorem GFIELD_separable {L : Type*} [Field L] (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0)
    (h2 : (2 : L) ≠ 0) (h5 : (5 : L) ≠ 0) :
    ((kumPolyZ k).map (Int.castRingHom L)).Separable := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk
  have hm : ((m : L) + 1) ≠ 0 := by exact_mod_cast hkL
  have hu : (800 : L) * (m + 1) * (5 ^ m) ^ 3 ≠ 0 := by
    have h800 : (800 : L) = 2 ^ 5 * 5 ^ 2 := by norm_num
    rw [h800]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h5)) hm)
      (pow_ne_zero _ (pow_ne_zero _ h5))
  rw [GFIELD_map]
  have hb := GFIELD_bezout (R := L) m
  refine ⟨C ((800 : L) * (m + 1) * (5 ^ m) ^ 3)⁻¹ *
      (C ((32 : L) * (m + 1) * 5 ^ m) + C ((6 : L) * (m + 1)) * X ^ (m + 1)),
    -(C ((800 : L) * (m + 1) * (5 ^ m) ^ 3)⁻¹ *
      (X * (C (3 : L) * X ^ (m + 1) + C ((7 : L) * 5 ^ m)))), ?_⟩
  have h1 : C ((800 : L) * (m + 1) * (5 ^ m) ^ 3)⁻¹ * C ((800 : L) * (m + 1) * (5 ^ m) ^ 3) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hu, C_1]
  rw [← h1, ← hb]
  ring

/-- A root of `kumPolyZ k` (`k ≠ 0`) in a field in which `5 ≠ 0` is not zero. -/
theorem GFIELD_root_ne_zero {L : Type*} [Field L] {k : ℕ} (hk : k ≠ 0) (h5 : (5 : L) ≠ 0) {y : L}
    (hy : y ^ (2 * k) - 6 * 5 ^ (k - 1) * y ^ k + 25 ^ k = 0) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega), zero_pow hk] at hy
  have h25 : (25 : L) = 5 ^ 2 := by norm_num
  have : (25 : L) ^ k ≠ 0 := by rw [h25]; exact pow_ne_zero _ (pow_ne_zero _ h5)
  apply this
  linear_combination hy

/-- The same for a root of the polynomial mapped to `L`. -/
theorem GFIELD_root_ne_zero' {L : Type*} [Field L] {k : ℕ} (hk : k ≠ 0) (h5 : (5 : L) ≠ 0) {y : L}
    (hy : ((kumPolyZ k).map (Int.castRingHom L)).IsRoot y) : y ≠ 0 := by
  rw [IsRoot.def, GFIELD_eval_map] at hy
  exact GFIELD_root_ne_zero hk h5 hy

/-- The same for a root of `kumPoly k` in a field of characteristic zero. -/
theorem GFIELD_root_ne_zero_Q {L : Type*} [Field L] [Algebra ℚ L] {k : ℕ} (hk : k ≠ 0) {y : L}
    (hy : aeval y (kumPoly k) = 0) : y ≠ 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rw [GFIELD_aeval_kumPoly] at hy
  exact GFIELD_root_ne_zero hk (by norm_num) hy

end CircleArtin

#print axioms CircleArtin.GFIELD_kumPolyZ_monic_natDegree
#print axioms CircleArtin.GFIELD_separable
#print axioms CircleArtin.GFIELD_root_ne_zero_Q
