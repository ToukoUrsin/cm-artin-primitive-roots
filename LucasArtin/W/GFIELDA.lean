/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GFIELDA (port of PiArtin/W/GFIELDA.lean, itself a port of CircleArtin/W/GFIELDA.lean, to the parameters
(P, Q); part LFIELD, 1 December 2026): basic facts on the Kummer polynomial
kumPolyZ P Q k = Y^(2k) - V Q^(k-1) Y^k + Q^(2k): monic of degree 2k, its values, separable over
every field in which P·Q·D·k ≠ 0, roots are nonzero.

Changed against PiArtin/W/GFIELDA.lean (1 December 2026): parameters (m, n) ↦ (P, Q), 2A ↦ V, ℓ ↦ Q;
the Bezout identity is stated with the middle coefficient c = V (not 2a), i.e. it is twice the old one,
so that no division by 2 is needed; the separability condition 2·ℓ·B·k ≠ 0 becomes P·Q·D·k ≠ 0
(4Q² - V² = -P² D), and the hypothesis 2 ≠ 0 is no longer needed.

Names: PFIELD_* ↦ LFIELD_*.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic

open Polynomial

namespace LucasArtin

/-- kumPolyZ P Q k is monic of degree 2k (k ≠ 0). -/
theorem LFIELD_kumPolyZ_monic_natDegree (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ P Q k).Monic ∧ (kumPolyZ P Q k).natDegree = 2 * k := by
  have he : kumPolyZ P Q k =
      X ^ (2 * k) - (C (vv P Q * Q ^ (k - 1)) * X ^ k - C ((Q ^ 2) ^ k)) := by
    rw [kumPolyZ]; ring
  have hn : (C (vv P Q * Q ^ (k - 1)) * X ^ k - C ((Q ^ 2) ^ k) : ℤ[X]).natDegree
      ≤ k := by
    compute_degree
  have hd : (C (vv P Q * Q ^ (k - 1)) * X ^ k - C ((Q ^ 2) ^ k) : ℤ[X]).degree <
      ((2 * k : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (degree_le_of_natDegree_le hn) (by exact_mod_cast (by omega : k < 2 * k))
  rw [he]
  refine ⟨monic_X_pow_sub hd, ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem LFIELD_kumPolyZ_monic (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) : (kumPolyZ P Q k).Monic :=
  (LFIELD_kumPolyZ_monic_natDegree P Q hk).1

theorem LFIELD_kumPolyZ_natDegree (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPolyZ P Q k).natDegree = 2 * k :=
  (LFIELD_kumPolyZ_monic_natDegree P Q hk).2

/-- kumPolyZ P Q k over any commutative ring. -/
theorem LFIELD_kumPolyZ_map {R : Type*} [CommRing R] (P Q : ℤ) (k : ℕ) :
    (kumPolyZ P Q k).map (Int.castRingHom R) =
      X ^ (2 * k) - C (((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1)) * X ^ k +
        C ((((Q : ℤ) : R) ^ 2) ^ k) := by
  rw [kumPolyZ]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul, map_pow, eq_intCast]

/-- The value of kumPolyZ P Q k at a point of a commutative ring (eval₂ form). -/
theorem LFIELD_kumPolyZ_eval {R : Type*} [CommRing R] (P Q : ℤ) (k : ℕ) (y : R) :
    (kumPolyZ P Q k).eval₂ (Int.castRingHom R) y =
      y ^ (2 * k) - ((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1) * y ^ k +
        (((Q : ℤ) : R) ^ 2) ^ k := by
  rw [eval₂_eq_eval_map, LFIELD_kumPolyZ_map]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

/-- The value of kumPolyZ P Q k at a point of a commutative ring (map + eval form). -/
theorem LFIELD_kumPolyZ_eval_map {R : Type*} [CommRing R] (P Q : ℤ) (k : ℕ) (y : R) :
    ((kumPolyZ P Q k).map (Int.castRingHom R)).eval y =
      y ^ (2 * k) - ((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1) * y ^ k +
        (((Q : ℤ) : R) ^ 2) ^ k := by
  rw [eval_map, LFIELD_kumPolyZ_eval]

/-- The value of kumPolyZ P Q k at a point of a commutative ring (aeval form). -/
theorem LFIELD_kumPolyZ_aeval {R : Type*} [CommRing R] (P Q : ℤ) (k : ℕ) (y : R) :
    aeval y (kumPolyZ P Q k) =
      y ^ (2 * k) - ((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1) * y ^ k +
        (((Q : ℤ) : R) ^ 2) ^ k := by
  rw [aeval_def, algebraMap_int_eq, LFIELD_kumPolyZ_eval]

/-- The value of kumPoly P Q k at a point of a ℚ-algebra. -/
theorem LFIELD_kumPoly_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (P Q : ℤ) (k : ℕ) (y : R) :
    aeval y (kumPoly P Q k) =
      y ^ (2 * k) - ((vv P Q : ℤ) : R) * ((Q : ℤ) : R) ^ (k - 1) * y ^ k +
        (((Q : ℤ) : R) ^ 2) ^ k := by
  rw [kumPoly, ← algebraMap_int_eq, aeval_map_algebraMap, LFIELD_kumPolyZ_aeval]

theorem LFIELD_kumPoly_monic (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) : (kumPoly P Q k).Monic :=
  (LFIELD_kumPolyZ_monic P Q hk).map _

theorem LFIELD_kumPoly_natDegree (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (kumPoly P Q k).natDegree = 2 * k := by
  rw [kumPoly, (LFIELD_kumPolyZ_monic P Q hk).natDegree_map, LFIELD_kumPolyZ_natDegree P Q hk]

theorem LFIELD_kumPoly_ne_zero (P Q : ℤ) {k : ℕ} (hk : k ≠ 0) : kumPoly P Q k ≠ 0 :=
  (LFIELD_kumPoly_monic P Q hk).ne_zero

/-- The Bezout identity behind the separability of kumPolyZ P Q (j + 1): with z = Y^(j+1),
e = l^j, f = z² - c e z + l² e²:
((4l² - c²)(j+1) e + 2c(j+1) z) f - Y (c z + (2l² - c²) e) f' = (4l² - c²) l² (j+1) e³.
(Twice the identity of PiArtin/W/GFIELDA.lean with c = 2a.) -/
theorem LFIELD_bezout {R : Type*} [CommRing R] (c l : R) (j : ℕ) :
    (C ((4 * l ^ 2 - c ^ 2) * (j + 1) * l ^ j) + C (2 * c * (j + 1)) * X ^ (j + 1)) *
        (X ^ (2 * (j + 1)) - C (c * l ^ (j + 1 - 1)) * X ^ (j + 1) + C ((l ^ 2) ^ (j + 1))) -
      X * (C c * X ^ (j + 1) + C ((2 * l ^ 2 - c ^ 2) * l ^ j)) *
        derivative (X ^ (2 * (j + 1)) - C (c * l ^ (j + 1 - 1)) * X ^ (j + 1) +
          C ((l ^ 2) ^ (j + 1))) =
      C ((4 * l ^ 2 - c ^ 2) * l ^ 2 * (j + 1) * (l ^ j) ^ 3) := by
  have h21 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  simp only [Nat.add_sub_cancel, derivative_add, derivative_sub, derivative_C, derivative_C_mul,
    derivative_X_pow, h21, add_zero]
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, map_natCast, map_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Y^(2k) - c l^(k-1) Y^k + l^(2k), k = j + 1, is separable over a field in which
(4l² - c²) l k ≠ 0. -/
theorem LFIELD_separable_aux {L : Type*} [Field L] (c l : L) (j : ℕ)
    (hu : (4 * l ^ 2 - c ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3 ≠ 0) :
    (X ^ (2 * (j + 1)) - C (c * l ^ (j + 1 - 1)) * X ^ (j + 1) + C ((l ^ 2) ^ (j + 1)) :
      L[X]).Separable := by
  have hb := LFIELD_bezout c l j
  refine ⟨C ((4 * l ^ 2 - c ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      (C ((4 * l ^ 2 - c ^ 2) * (j + 1) * l ^ j) + C (2 * c * (j + 1)) * X ^ (j + 1)),
    -(C ((4 * l ^ 2 - c ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      (X * (C c * X ^ (j + 1) + C ((2 * l ^ 2 - c ^ 2) * l ^ j)))), ?_⟩
  have h1 : C ((4 * l ^ 2 - c ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3)⁻¹ *
      C ((4 * l ^ 2 - c ^ 2) * l ^ 2 * ((j : L) + 1) * (l ^ j) ^ 3) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hu, C_1]
  rw [← h1, ← hb]
  ring

/-- 4Q² - V² = -P² D in every commutative ring. -/
theorem LFIELD_four_sub {R : Type*} [CommRing R] (P Q : ℤ) :
    4 * ((Q : ℤ) : R) ^ 2 - ((vv P Q : ℤ) : R) ^ 2 = -(((P : ℤ) : R) ^ 2 * ((disc P Q : ℤ) : R)) := by
  have h := congrArg (Int.cast : ℤ → R) (vv_sq_sub P Q)
  push_cast at h
  linear_combination -h

/-- kumPolyZ P Q k is separable over every field in which P·Q·D·k ≠ 0. -/
theorem LFIELD_separable {L : Type*} [Field L] (P Q : ℤ) (k : ℕ) (hk : k ≠ 0) (hkL : (k : L) ≠ 0)
    (hQ : ((Q : ℤ) : L) ≠ 0) (hP : ((P : ℤ) : L) ≠ 0) (hD : ((disc P Q : ℤ) : L) ≠ 0) :
    ((kumPolyZ P Q k).map (Int.castRingHom L)).Separable := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
  have hj : ((j : L) + 1) ≠ 0 := by exact_mod_cast hkL
  rw [LFIELD_kumPolyZ_map]
  apply LFIELD_separable_aux
  rw [LFIELD_four_sub]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hP) hD))
    (pow_ne_zero _ hQ)) hj) (pow_ne_zero _ (pow_ne_zero _ hQ))

/-- kumPolyZ P Q k is separable over every field of characteristic p ∤ bad P Q · k. -/
theorem LFIELD_separable_of_not_dvd {L : Type*} [Field L] (P Q : ℤ) {k p : ℕ} [CharP L p]
    (hk : k ≠ 0) (_hp : p.Prime) (hbad : ¬ p ∣ bad P Q * k) :
    ((kumPolyZ P Q k).map (Int.castRingHom L)).Separable := by
  have hb : ¬ p ∣ bad P Q := fun hd => hbad (hd.mul_right k)
  have hkL : (k : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    exact fun hd => hbad (hd.mul_left _)
  obtain ⟨-, hP, hQ, hD⟩ := cast_ne_zero_of_not_dvd_bad P Q (L := L) hb
  exact LFIELD_separable P Q k hk hkL hQ hP hD

/-- A root of kumPolyZ P Q k (k ≠ 0) in a field in which Q ≠ 0 is not zero. -/
theorem LFIELD_root_ne_zero {L : Type*} [Field L] (P Q : ℤ) {k : ℕ} (hk : k ≠ 0)
    (hl : ((Q : ℤ) : L) ≠ 0) {y : L}
    (hy : y ^ (2 * k) - ((vv P Q : ℤ) : L) * ((Q : ℤ) : L) ^ (k - 1) * y ^ k +
      (((Q : ℤ) : L) ^ 2) ^ k = 0) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega), zero_pow hk] at hy
  have : (((Q : ℤ) : L) ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hl)
  apply this
  linear_combination hy

/-- The same for a root of the polynomial mapped to L. -/
theorem LFIELD_root_ne_zero' {L : Type*} [Field L] (P Q : ℤ) {k : ℕ} (hk : k ≠ 0)
    (hl : ((Q : ℤ) : L) ≠ 0) {y : L}
    (hy : ((kumPolyZ P Q k).map (Int.castRingHom L)).IsRoot y) : y ≠ 0 := by
  rw [IsRoot.def, LFIELD_kumPolyZ_eval_map] at hy
  exact LFIELD_root_ne_zero P Q hk hl hy

/-- The same for a root of kumPoly P Q k in a field of characteristic zero. -/
theorem LFIELD_root_ne_zero_Q {L : Type*} [Field L] [Algebra ℚ L] (P Q : ℤ) (h : NonDeg P Q) {k : ℕ}
    (hk : k ≠ 0) {y : L} (hy : aeval y (kumPoly P Q k) = 0) : y ≠ 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rw [LFIELD_kumPoly_aeval] at hy
  exact LFIELD_root_ne_zero P Q hk (Int.cast_ne_zero.mpr h.Q_ne_zero) hy

end LucasArtin

#print axioms LucasArtin.LFIELD_kumPolyZ_monic_natDegree
#print axioms LucasArtin.LFIELD_separable
#print axioms LucasArtin.LFIELD_separable_of_not_dvd
#print axioms LucasArtin.LFIELD_root_ne_zero_Q
