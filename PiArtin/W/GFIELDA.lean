/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELDA (port of `CircleArtin/W/GFIELDA.lean` to the parameters `(m, n)`; part PFIELD,
30 November 2026): basic facts on the Kummer polynomial
`kumPolyZ m n k = Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)`: monic of degree `2k`, its values, separable over
every field in which `2·ℓ·B·k ≠ 0`, roots are nonzero.

Names: `GFIELD_kumPolyZ_* ↦ PFIELD_kumPolyZ_*`, `GFIELD_map ↦ PFIELD_kumPolyZ_map`,
`GFIELD_eval ↦ PFIELD_kumPolyZ_eval`, `GFIELD_eval_map ↦ PFIELD_kumPolyZ_eval_map`,
`GFIELD_aeval ↦ PFIELD_kumPolyZ_aeval`, `GFIELD_aeval_kumPoly ↦ PFIELD_kumPoly_aeval`,
`GFIELD_kumPoly_* ↦ PFIELD_kumPoly_*`, `GFIELD_bezout ↦ PFIELD_bezout`,
`GFIELD_separable ↦ PFIELD_separable`, `GFIELD_root_ne_zero* ↦ PFIELD_root_ne_zero*`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic

open Polynomial

namespace PiArtin

/-- `kumPolyZ m n k` is monic of degree `2k` (`k ≠ 0`). -/
theorem PFIELD_kumPolyZ_monic_natDegree (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ m n k).Monic ∧ (kumPolyZ m n k).natDegree = 2 * k := by
  have he : kumPolyZ m n k =
      X ^ (2 * k) - (C (2 * reA m n * ell m n ^ (k - 1)) * X ^ k - C ((ell m n ^ 2) ^ k)) := by
    rw [kumPolyZ]; ring
  have hn : (C (2 * reA m n * ell m n ^ (k - 1)) * X ^ k - C ((ell m n ^ 2) ^ k) : ℤ[X]).natDegree
      ≤ k := by
    compute_degree
  have hd : (C (2 * reA m n * ell m n ^ (k - 1)) * X ^ k - C ((ell m n ^ 2) ^ k) : ℤ[X]).degree <
      ((2 * k : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (degree_le_of_natDegree_le hn) (by exact_mod_cast (by omega : k < 2 * k))
  rw [he]
  refine ⟨monic_X_pow_sub hd, ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem PFIELD_kumPolyZ_monic (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : (kumPolyZ m n k).Monic :=
  (PFIELD_kumPolyZ_monic_natDegree m n hk).1

theorem PFIELD_kumPolyZ_natDegree (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ m n k).natDegree = 2 * k :=
  (PFIELD_kumPolyZ_monic_natDegree m n hk).2

/-- `kumPolyZ m n k` over any commutative ring. -/
theorem PFIELD_kumPolyZ_map {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) :
    (kumPolyZ m n k).map (Int.castRingHom R) =
      X ^ (2 * k) - C (2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1)) * X ^ k +
        C ((((ell m n : ℤ) : R) ^ 2) ^ k) := by
  rw [kumPolyZ]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul, map_pow, map_ofNat, eq_intCast]

/-- The value of `kumPolyZ m n k` at a point of a commutative ring (`eval₂` form). -/
theorem PFIELD_kumPolyZ_eval {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) (y : R) :
    (kumPolyZ m n k).eval₂ (Int.castRingHom R) y =
      y ^ (2 * k) - 2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1) * y ^ k +
        (((ell m n : ℤ) : R) ^ 2) ^ k := by
  rw [eval₂_eq_eval_map, PFIELD_kumPolyZ_map]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

/-- The value of `kumPolyZ m n k` at a point of a commutative ring (`map` + `eval` form). -/
theorem PFIELD_kumPolyZ_eval_map {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) (y : R) :
    ((kumPolyZ m n k).map (Int.castRingHom R)).eval y =
      y ^ (2 * k) - 2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1) * y ^ k +
        (((ell m n : ℤ) : R) ^ 2) ^ k := by
  rw [eval_map, PFIELD_kumPolyZ_eval]

/-- The value of `kumPolyZ m n k` at a point of a commutative ring (`aeval` form). -/
theorem PFIELD_kumPolyZ_aeval {R : Type*} [CommRing R] (m n : ℤ) (k : ℕ) (y : R) :
    aeval y (kumPolyZ m n k) =
      y ^ (2 * k) - 2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1) * y ^ k +
        (((ell m n : ℤ) : R) ^ 2) ^ k := by
  rw [aeval_def, algebraMap_int_eq, PFIELD_kumPolyZ_eval]

/-- The value of `kumPoly m n k` at a point of a `ℚ`-algebra. -/
theorem PFIELD_kumPoly_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℤ) (k : ℕ) (y : R) :
    aeval y (kumPoly m n k) =
      y ^ (2 * k) - 2 * ((reA m n : ℤ) : R) * ((ell m n : ℤ) : R) ^ (k - 1) * y ^ k +
        (((ell m n : ℤ) : R) ^ 2) ^ k := by
  rw [kumPoly, ← algebraMap_int_eq, aeval_map_algebraMap, PFIELD_kumPolyZ_aeval]

theorem PFIELD_kumPoly_monic (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : (kumPoly m n k).Monic :=
  (PFIELD_kumPolyZ_monic m n hk).map _

theorem PFIELD_kumPoly_natDegree (m n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPoly m n k).natDegree = 2 * k := by
  rw [kumPoly, (PFIELD_kumPolyZ_monic m n hk).natDegree_map, PFIELD_kumPolyZ_natDegree m n hk]

theorem PFIELD_kumPoly_ne_zero (m n : ℤ) {k : ℕ} (hk : k ≠ 0) : kumPoly m n k ≠ 0 :=
  (PFIELD_kumPoly_monic m n hk).ne_zero

/-- The Bezout identity behind the separability of `kumPolyZ m n (j + 1)`: with `z = Y^(j+1)`,
`c = l^j`, `f = z² - 2acz + l²c²`:
`(2(l² - a²)(j+1)c + 2a(j+1)z) f - Y (a z + (l² - 2a²)c) f' = 2 (l² - a²) l² (j+1) c³`.
(For `a = 3`, `l = 5`: `(32(j+1)c + 6(j+1)z) f - Y (3z + 7c) f' = 800 (j+1) c³`.) -/
theorem PFIELD_bezout {R : Type*} [CommRing R] (a l : R) (j : ℕ) :
    (C (2 * (l ^ 2 - a ^ 2) * (j + 1) * l ^ j) + C (2 * a * (j + 1)) * X ^ (j + 1)) *
        (X ^ (2 * (j + 1)) - C (2 * a * l ^ (j + 1 - 1)) * X ^ (j + 1) + C ((l ^ 2) ^ (j + 1))) -
      X * (C a * X ^ (j + 1) + C ((l ^ 2 - 2 * a ^ 2) * l ^ j)) *
        derivative (X ^ (2 * (j + 1)) - C (2 * a * l ^ (j + 1 - 1)) * X ^ (j + 1) +
          C ((l ^ 2) ^ (j + 1))) =
      C (2 * (l ^ 2 - a ^ 2) * l ^ 2 * (j + 1) * (l ^ j) ^ 3) := by
  have h21 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  simp only [Nat.add_sub_cancel, derivative_add, derivative_sub, derivative_C, derivative_C_mul,
    derivative_X_pow, h21, add_zero]
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, map_natCast, map_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- `Y^(2k) - 2 a l^(k-1) Y^k + l^(2k)`, `k = j + 1`, is separable over a field in which
`2 (l² - a²) l k ≠ 0`. -/
theorem PFIELD_separable_aux {L : Type*} [Field L] (a l : L) (j : ℕ)
    (hu : 2 * (l ^ 2 - a ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3 ≠ 0) :
    (X ^ (2 * (j + 1)) - C (2 * a * l ^ (j + 1 - 1)) * X ^ (j + 1) + C ((l ^ 2) ^ (j + 1)) :
      L[X]).Separable := by
  have hb := PFIELD_bezout a l j
  refine ⟨C (2 * (l ^ 2 - a ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      (C (2 * (l ^ 2 - a ^ 2) * (j + 1) * l ^ j) + C (2 * a * (j + 1)) * X ^ (j + 1)),
    -(C (2 * (l ^ 2 - a ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      (X * (C a * X ^ (j + 1) + C ((l ^ 2 - 2 * a ^ 2) * l ^ j)))), ?_⟩
  have h1 : C (2 * (l ^ 2 - a ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      C (2 * (l ^ 2 - a ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hu, C_1]
  rw [← h1, ← hb]
  ring

/-- `kumPolyZ m n k` is separable over every field in which `2·ℓ·B·k ≠ 0`. -/
theorem PFIELD_separable {L : Type*} [Field L] (m n : ℤ) (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0)
    (h2 : (2 : L) ≠ 0) (hl : ((ell m n : ℤ) : L) ≠ 0) (hB : ((imB m n : ℤ) : L) ≠ 0) :
    ((kumPolyZ m n k).map (Int.castRingHom L)).Separable := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
  have hj : ((j : L) + 1) ≠ 0 := by exact_mod_cast hkL
  have hBA : ((ell m n : ℤ) : L) ^ 2 - ((reA m n : ℤ) : L) ^ 2 = ((imB m n : ℤ) : L) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → L) (A_sq_add_B_sq m n)
    push_cast at h
    linear_combination -h
  rw [PFIELD_kumPolyZ_map]
  apply PFIELD_separable_aux
  rw [hBA]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hB))
    (pow_ne_zero _ hl)) hj) (pow_ne_zero _ (pow_ne_zero _ hl))

/-- A root of `kumPolyZ m n k` (`k ≠ 0`) in a field in which `ℓ ≠ 0` is not zero. -/
theorem PFIELD_root_ne_zero {L : Type*} [Field L] (m n : ℤ) {k : ℕ} (hk : k ≠ 0)
    (hl : ((ell m n : ℤ) : L) ≠ 0) {y : L}
    (hy : y ^ (2 * k) - 2 * ((reA m n : ℤ) : L) * ((ell m n : ℤ) : L) ^ (k - 1) * y ^ k +
      (((ell m n : ℤ) : L) ^ 2) ^ k = 0) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega), zero_pow hk] at hy
  have : (((ell m n : ℤ) : L) ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hl)
  apply this
  linear_combination hy

/-- The same for a root of the polynomial mapped to `L`. -/
theorem PFIELD_root_ne_zero' {L : Type*} [Field L] (m n : ℤ) {k : ℕ} (hk : k ≠ 0)
    (hl : ((ell m n : ℤ) : L) ≠ 0) {y : L}
    (hy : ((kumPolyZ m n k).map (Int.castRingHom L)).IsRoot y) : y ≠ 0 := by
  rw [IsRoot.def, PFIELD_kumPolyZ_eval_map] at hy
  exact PFIELD_root_ne_zero m n hk hl hy

/-- The same for a root of `kumPoly m n k` in a field of characteristic zero. -/
theorem PFIELD_root_ne_zero_Q {L : Type*} [Field L] [Algebra ℚ L] (m n : ℤ) (h : Good m n) {k : ℕ}
    (hk : k ≠ 0) {y : L} (hy : aeval y (kumPoly m n k) = 0) : y ≠ 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rw [PFIELD_kumPoly_aeval] at hy
  exact PFIELD_root_ne_zero m n hk (Int.cast_ne_zero.mpr h.ell_ne_zero) hy

end PiArtin

#print axioms PiArtin.PFIELD_kumPolyZ_monic_natDegree
#print axioms PiArtin.PFIELD_separable
#print axioms PiArtin.PFIELD_root_ne_zero_Q
