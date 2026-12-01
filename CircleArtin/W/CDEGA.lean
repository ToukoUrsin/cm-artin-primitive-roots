/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CDEG, part A: Dickson polynomial identities and the Eisenstein polynomial `auxPolyZ q`.
-/
import Mathlib
import CircleArtin.Interfaces

open Polynomial

namespace CircleArtin

section dickson

variable {R : Type*} [CommRing R]

/-- `D_n(u + b, u b) = u^n + b^n`. -/
theorem CDEG_dickson_one_eval (a u b : R) (h : u * b = a) :
    ∀ n, (dickson 1 a n).eval (u + b) = u ^ n + b ^ n
  | 0 => by simp only [pow_zero, dickson_zero]; norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, CDEG_dickson_one_eval a u b h _, eval_X, dickson_add_two,
      eval_C]
    subst h; ring

/-- `E_n(u + b, u b) (u - b) = u^(n+1) - b^(n+1)`. -/
theorem CDEG_dickson_two_eval (a u b : R) (h : u * b = a) :
    ∀ n, (dickson 2 a n).eval (u + b) * (u - b) = u ^ (n + 1) - b ^ (n + 1)
  | 0 => by simp only [dickson_zero]; norm_num
  | 1 => by simp only [dickson_one, eval_X]; ring
  | n + 2 => by
    have h1 := CDEG_dickson_two_eval a u b h (n + 1)
    have h0 := CDEG_dickson_two_eval a u b h n
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C]
    subst h
    linear_combination (u + b) * h1 - u * b * h0

/-- `D_n(0, a) = 0` for odd `n`. -/
theorem CDEG_dickson_one_eval_zero (a : R) : ∀ k, (dickson 1 a (2 * k + 1)).eval 0 = 0
  | 0 => by simp
  | k + 1 => by
    have h := CDEG_dickson_one_eval_zero a k
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, dickson_add_two]
    simp [h]

/-- `D_n(X, 0) = X^n` for `n ≥ 1`. -/
theorem CDEG_dickson_one_zero : ∀ n, dickson 1 (0 : R) (n + 1) = X ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [dickson_add_two, CDEG_dickson_one_zero n, C_0, zero_mul, sub_zero, ← pow_succ']

/-- `D_n(X, a)` is monic of degree `n` for `n ≥ 1`. -/
theorem CDEG_dickson_one_monic_aux [Nontrivial R] (a : R) (n : ℕ) :
    (dickson 1 a (n + 1)).Monic ∧ (dickson 1 a (n + 1)).natDegree = n + 1 ∧
      (dickson 1 a n).natDegree ≤ n := by
  induction n with
  | zero =>
    refine ⟨by simp [monic_X], by simp, ?_⟩
    simp only [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | succ n ih =>
    obtain ⟨hm, hd, hle⟩ := ih
    rw [dickson_add_two]
    have hX : (X * dickson 1 a (n + 1)).Monic := monic_X.mul hm
    have hXd : (X * dickson 1 a (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd]; ring
    have hlt : (C a * dickson 1 a n).natDegree < (X * dickson 1 a (n + 1)).natDegree := by
      rw [hXd]; exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    exact ⟨hX.sub_of_left (degree_lt_degree hlt),
      by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXd], hd.le⟩

theorem CDEG_dickson_one_monic [Nontrivial R] (a : R) (n : ℕ) :
    (dickson 1 a (n + 1)).Monic ∧ (dickson 1 a (n + 1)).natDegree = n + 1 :=
  ⟨(CDEG_dickson_one_monic_aux a n).1, (CDEG_dickson_one_monic_aux a n).2.1⟩

theorem CDEG_sub_C_monic [Nontrivial R] (a c : R) {n : ℕ} (hn : n ≠ 0) :
    (dickson 1 a n - C c).Monic ∧ (dickson 1 a n - C c).natDegree = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨hm, hd⟩ := CDEG_dickson_one_monic a m
  refine ⟨hm.sub_of_left (degree_lt_degree ?_), by rw [natDegree_sub_C, hd]⟩
  rw [natDegree_C, hd]; omega

theorem CDEG_aeval_dickson {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (k : ℕ)
    (a : A) (n : ℕ) (x : B) :
    aeval x (dickson k a n) = (dickson k (algebraMap A B a) n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_dickson]

end dickson

theorem CDEG_auxPolyZ_monic {q : ℕ} (hq : q ≠ 0) :
    (auxPolyZ q).Monic ∧ (auxPolyZ q).natDegree = q :=
  CDEG_sub_C_monic (5 : ℤ) (10 * (gaussPow (q - 2)).1) hq

/-- `auxPolyZ q` is Eisenstein at `5`. -/
theorem CDEG_auxPolyZ_irreducible {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hA : ¬ (5 : ℤ) ∣ (gaussPow (q - 2)).1) : Irreducible (auxPolyZ q) := by
  obtain ⟨hmon, hdeg⟩ := CDEG_auxPolyZ_monic hq.ne_zero
  have hmap : (auxPolyZ q).map (Int.castRingHom (ZMod 5)) = X ^ q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    have e1 : (Int.castRingHom (ZMod 5)) 5 = 0 := by
      rw [eq_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (dvd_refl _)
    have e2 : (Int.castRingHom (ZMod 5)) (10 * (gaussPow (m + 1 - 2)).1) = 0 := by
      rw [eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr ⟨2 * (gaussPow (m + 1 - 2)).1, by
        push_cast; ring⟩
    rw [auxPolyZ, Polynomial.map_sub, map_dickson, map_C, e1, e2, C_0, sub_zero,
      CDEG_dickson_one_zero]
  have h5P : ∀ z : ℤ, z ∈ Ideal.span {(5 : ℤ)} ↔ (5 : ℤ) ∣ z := fun z =>
    Ideal.mem_span_singleton
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(5 : ℤ)})
  · exact (Ideal.span_singleton_prime (by norm_num)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by norm_num))
  · rw [hmon.leadingCoeff, h5P]; norm_num
  · intro n hn
    rw [h5P]
    have hn' : n < q := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg] at hn; exact_mod_cast hn
    have := congrArg (fun p => p.coeff n) hmap
    simp only [coeff_map, coeff_X_pow, eq_intCast] at this
    simp only [hn'.ne, ↓reduceIte] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  · rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hq.pos
  · intro hmem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero, auxPolyZ,
      eval_sub, eval_C] at hmem
    obtain ⟨k, hk⟩ := hq.eq_two_or_odd'.resolve_left hq2
    apply hA
    rw [show dickson 1 (5 : ℤ) q = dickson 1 (5 : ℤ) (2 * k + 1) by rw [hk],
      CDEG_dickson_one_eval_zero] at hmem
    generalize (gaussPow (q - 2)).1 = A at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    norm_num at hc
    omega
  · exact hmon.isPrimitive

/-- A root of `auxPolyZ q` in a field of characteristic zero has degree `q` over `ℚ`. -/
theorem CDEG_aux_minpoly {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hA : ¬ (5 : ℤ) ∣ (gaussPow (q - 2)).1) {L : Type*} [Field L] [Algebra ℚ L] (t : L)
    (ht : aeval t (auxPolyZ q) = 0) : (minpoly ℚ t).natDegree = q := by
  obtain ⟨hmon, hdeg⟩ := CDEG_auxPolyZ_monic hq.ne_zero
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp
    (CDEG_auxPolyZ_irreducible hq hq2 hA)
  have hroot : aeval t ((auxPolyZ q).map (Int.castRingHom ℚ)) = 0 := by
    rw [← ht]; exact aeval_map_algebraMap ℚ t (auxPolyZ q)
  rw [← minpoly.eq_of_irreducible_of_monic hirr hroot (hmon.map _), hmon.natDegree_map, hdeg]

end CircleArtin
