/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

KUMA (part DKUM, 1 December 2026): helpers for `PiClosed.gaussDegreeAssembly`.
Elementary facts (`ℓ ≡ 1 mod 4`, `φ(lcm(4,k)) = 2 φ(k)`, `i` is a primitive 4th root of unity) and the
roots of `kumPoly m n k` in its splitting field: `ζ^j ℓ w^(±1)` with `w^k = (m + n i)/(m - n i)`.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.DEGASMA
import PiArtin.Interfaces
import PiArtin.W.GFIELDA
import PiArtin.W.DEGA
import PiClosed.Interfaces

open Polynomial

namespace PiClosed

open PiArtin

/-- `ℓ = m² + n²` odd prime is `≡ 1 mod 4`. -/
theorem DKUM_ell_mod_four (m n : ℤ) (h : Good m n) : ell m n ≡ 1 [ZMOD 4] := by
  have hodd : ¬ (2 : ℤ) ∣ ell m n := by
    intro hd
    have h2 : (2 : ℤ).natAbs ∣ (ell m n).natAbs := Int.natAbs_dvd_natAbs.mpr hd
    have h3 : (2 : ℤ).natAbs = (ell m n).natAbs :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_two h.1).mp h2
    have hpos := PDEG_ell_pos m n h
    have h4 : ell m n = 2 := by
      have : (2 : ℤ).natAbs = 2 := rfl
      omega
    exact h.2 h4
  rw [Int.modEq_iff_dvd]
  unfold ell at hodd ⊢
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' m <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n
  · exact absurd ⟨2 * a ^ 2 + 2 * b ^ 2, by ring⟩ hodd
  · exact ⟨-(a ^ 2 + b ^ 2 + b), by ring⟩
  · exact ⟨-(a ^ 2 + a + b ^ 2), by ring⟩
  · exact absurd ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1, by ring⟩ hodd

/-- `φ(lcm(4, k)) = 2 φ(k)` for squarefree `k`. -/
theorem DKUM_totient_lcm {k : ℕ} (hk : Squarefree k) :
    Nat.totient (Nat.lcm 4 k) = 2 * Nat.totient k := by
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hc4 : ∀ j : ℕ, Odd j → Nat.Coprime 4 j := fun j hj =>
    Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hj)
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · have hjodd : Odd j := by
      rcases Nat.even_or_odd j with ⟨r, hr⟩ | hj'
      · exfalso
        have h22 : 2 * 2 ∣ k := ⟨r, by rw [hj, hr]; ring⟩
        exact absurd (Nat.isUnit_iff.mp (hk 2 h22)) (by norm_num)
      · exact hj'
    have hcop := hc4 j hjodd
    have hkj : k = 2 * j := by rw [hj]; ring
    have hl : Nat.lcm 4 k = 4 * j := by
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (dvd_mul_right 4 j) ⟨2, by rw [hkj]; ring⟩
      · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left 4 _)
          ((Dvd.intro_left 2 hkj.symm).trans (Nat.dvd_lcm_right 4 _))
    rw [hl, Nat.totient_mul hcop, hkj, Nat.totient_mul (Nat.coprime_two_left.mpr hjodd), h4,
      Nat.totient_two, one_mul]
  · have hcop := hc4 k hodd
    rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, h4]

/-- A square root of `-1` in a field of characteristic zero is a primitive 4th root of unity. -/
theorem DKUM_prim4 {L : Type*} [Field L] [CharZero L] {I : L} (hI : I ^ 2 = -1) :
    IsPrimitiveRoot I 4 := by
  have h4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI
  refine IsPrimitiveRoot.mk_of_lt I (by norm_num) h4 ?_
  intro l hl0 hl4 hl
  have h2 : (2 : L) = 0 := by
    interval_cases l
    · linear_combination (-(I + 1)) * hl + hI
    · linear_combination hI - hl
    · linear_combination (I - 1) * hl + (-I ^ 2 + I + 1) * hI
  exact two_ne_zero h2

/-- `z + z̄` and `z z̄` for `z = ℓ^(k-1) (A + B i)`. -/
theorem DKUM_sum_prod {L : Type*} [Field L] {A B l I : L} {k : ℕ} (hk : k ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hI : I ^ 2 = -1) :
    l ^ (k - 1) * (A + B * I) + l ^ (k - 1) * (A - B * I) = 2 * A * l ^ (k - 1) ∧
    (l ^ (k - 1) * (A + B * I)) * (l ^ (k - 1) * (A - B * I)) = (l ^ 2) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine ⟨by ring, ?_⟩
  linear_combination (l ^ j) ^ 2 * hAB - (l ^ j) ^ 2 * B ^ 2 * hI

/-- A root `Y` of `Y^(2k) - 2 A ℓ^(k-1) Y^k + ℓ^(2k)` gives a square root `i` of `-1` with
`Y^k = ℓ^(k-1) (A + B i)`. -/
theorem DKUM_root_I {L : Type*} [Field L] {A B l Y : L} {k : ℕ} (hk : k ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hB : B ≠ 0) (hl : l ≠ 0)
    (hY : Y ^ (2 * k) - 2 * A * l ^ (k - 1) * Y ^ k + (l ^ 2) ^ k = 0) :
    ∃ I : L, I ^ 2 = -1 ∧ Y ^ k = l ^ (k - 1) * (A + B * I) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hY ⊢
  have hBl : B * l ^ j ≠ 0 := mul_ne_zero hB (pow_ne_zero _ hl)
  refine ⟨(Y ^ (j + 1) - A * l ^ j) / (B * l ^ j), ?_, ?_⟩
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 hBl)]
    linear_combination hY + (l ^ j) ^ 2 * hAB
  · field_simp
    ring

/-- The two cases for a root. -/
theorem DKUM_root_cases {L : Type*} [Field L] {A B l I α : L} {k : ℕ} (hk : k ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hI : I ^ 2 = -1)
    (hα : α ^ (2 * k) - 2 * A * l ^ (k - 1) * α ^ k + (l ^ 2) ^ k = 0) :
    α ^ k = l ^ (k - 1) * (A + B * I) ∨ α ^ k = l ^ (k - 1) * (A - B * I) := by
  obtain ⟨hs, hp⟩ := DKUM_sum_prod (k := k) hk hAB hI
  have : (α ^ k - l ^ (k - 1) * (A + B * I)) * (α ^ k - l ^ (k - 1) * (A - B * I)) = 0 := by
    linear_combination hα - α ^ k * hs + hp
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The factorization of the Kummer polynomial over a field containing `i`. -/
theorem DKUM_kum_factor {L : Type*} [Field L] {A B l I : L} {k : ℕ} (hk : k ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = l ^ 2) (hI : I ^ 2 = -1) :
    (X ^ (2 * k) - C (2 * A * l ^ (k - 1)) * X ^ k + C ((l ^ 2) ^ k) : L[X]) =
      (X ^ k - C (l ^ (k - 1) * (A + B * I))) * (X ^ k - C (l ^ (k - 1) * (A - B * I))) := by
  obtain ⟨hs, hp⟩ := DKUM_sum_prod (k := k) hk hAB hI
  have e1 : (C (2 * A * l ^ (k - 1)) : L[X]) =
      C (l ^ (k - 1) * (A + B * I)) + C (l ^ (k - 1) * (A - B * I)) := by rw [← C_add, hs]
  have e2 : (C ((l ^ 2) ^ k) : L[X]) =
      C (l ^ (k - 1) * (A + B * I)) * C (l ^ (k - 1) * (A - B * I)) := by rw [← C_mul, hp]
  rw [e1, e2]
  ring

/-- `kumPoly` over a field of characteristic zero. -/
theorem DKUM_kumPoly_map {F : Type*} [Field F] [Algebra ℚ F] (m n : ℤ) (k : ℕ) :
    (kumPoly m n k).map (algebraMap ℚ F) = (kumPolyZ m n k).map (Int.castRingHom F) := by
  rw [kumPoly, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The roots of `kumPoly m n k` in `K_k`: there are `i`, `w` with `w^k = (m + n i)/(m - n i)` and
a primitive `k`-th root of unity `ζ` such that every root is `ζ^j ℓ w` or `ζ^j ℓ w⁻¹`. -/
theorem DKUM_roots (m n : ℤ) (h : Good m n) {k : ℕ} (hk0 : k ≠ 0) :
    ∃ I w ζ : GaussField m n k, I ^ 2 = -1 ∧ w ≠ 0 ∧
      w ^ k * ((m : GaussField m n k) - (n : GaussField m n k) * I) =
        (m : GaussField m n k) + (n : GaussField m n k) * I ∧
      IsPrimitiveRoot ζ k ∧
      ∀ α : GaussField m n k, aeval α (kumPoly m n k) = 0 →
        ∃ j : ℕ, α = ζ ^ j * (((ell m n : ℤ) : GaussField m n k) * w) ∨
          α = ζ ^ j * (((ell m n : ℤ) : GaussField m n k) * w⁻¹) := by
  have : NeZero k := ⟨hk0⟩
  set L := GaussField m n k with hL
  have hl0 : ((ell m n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_ell_ne_zero m n h)
  have hB0 : ((imB m n : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_imB_ne_zero m n h)
  have hAB : ((reA m n : ℤ) : L) ^ 2 + ((imB m n : ℤ) : L) ^ 2 = ((ell m n : ℤ) : L) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → L) (PDEG_sq_add_sq m n)
  have hsp : Splits ((kumPoly m n k).map (algebraMap ℚ L)) :=
    SplittingField.splits (kumPoly m n k)
  have hdeg : ((kumPoly m n k).map (algebraMap ℚ L)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree (PFIELD_kumPoly_ne_zero m n hk0),
      PFIELD_kumPoly_natDegree m n hk0]
    exact_mod_cast (by omega : 2 * k ≠ 0)
  obtain ⟨Y, hY⟩ := hsp.exists_eval_eq_zero hdeg
  rw [eval_map_algebraMap, PFIELD_kumPoly_aeval] at hY
  have hY0 : Y ≠ 0 := PFIELD_root_ne_zero m n hk0 hl0 hY
  obtain ⟨I, hI, hYk⟩ := DKUM_root_I hk0 hAB hB0 hl0 hY
  obtain ⟨hs, hp⟩ := DKUM_sum_prod (k := k) hk0 hAB hI
  have hmap : (kumPoly m n k).map (algebraMap ℚ L) =
      (X ^ k - C (((ell m n : ℤ) : L) ^ (k - 1) * (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * I))) *
        (X ^ k - C (((ell m n : ℤ) : L) ^ (k - 1) *
          (((reA m n : ℤ) : L) - ((imB m n : ℤ) : L) * I))) := by
    refine (DKUM_kumPoly_map m n k).trans ?_
    rw [PFIELD_kumPolyZ_map]
    exact DKUM_kum_factor hk0 hAB hI
  have hz0 : ((ell m n : ℤ) : L) ^ (k - 1) * (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * I) ≠ 0 := by
    rw [← hYk]; exact pow_ne_zero _ hY0
  have hsplz : Splits (X ^ k -
      C (((ell m n : ℤ) : L) ^ (k - 1) * (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * I))) := by
    refine Splits.of_dvd hsp ?_ (hmap ▸ Dvd.intro _ rfl)
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (PFIELD_kumPoly_ne_zero m n hk0)
  obtain ⟨ζ, hζ⟩ := Artin.DEGASM.exists_isPrimitiveRoot_of_splits hk0 hz0 hsplz
  have hkey : (((reA m n : ℤ) : L) + ((imB m n : ℤ) : L) * I) * ((m : L) - (n : L) * I) =
      ((ell m n : ℤ) : L) * ((m : L) + (n : L) * I) := by
    have hA : ((reA m n : ℤ) : L) = (m : L) ^ 2 - (n : L) ^ 2 := by unfold reA; push_cast; ring
    have hB : ((imB m n : ℤ) : L) = 2 * (m : L) * (n : L) := by unfold imB; push_cast; ring
    have hl : ((ell m n : ℤ) : L) = (m : L) ^ 2 + (n : L) ^ 2 := by unfold ell; push_cast; ring
    rw [hA, hB, hl]
    linear_combination (-2 * (m : L) * (n : L) ^ 2) * hI
  have hkk : ((ell m n : ℤ) : L) ^ k = ((ell m n : ℤ) : L) ^ (k - 1) * ((ell m n : ℤ) : L) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
  refine ⟨I, Y / ((ell m n : ℤ) : L), ζ, hI, div_ne_zero hY0 hl0, ?_, hζ, ?_⟩
  · rw [div_pow, hYk, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero k hl0), hkk]
    linear_combination ((ell m n : ℤ) : L) ^ (k - 1) * hkey
  · intro α hα
    rw [PFIELD_kumPoly_aeval] at hα
    rcases DKUM_root_cases hk0 hAB hI hα with h1 | h1
    · have hω : (α / Y) ^ k = 1 := by rw [div_pow, h1, hYk, div_self hz0]
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hω
      refine ⟨j, Or.inl ?_⟩
      rw [hj]; field_simp
    · have hω : (α * Y / ((ell m n : ℤ) : L) ^ 2) ^ k = 1 := by
        rw [div_pow, mul_pow, h1, hYk, mul_comm, hp, div_self (pow_ne_zero _ (pow_ne_zero _ hl0))]
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hω
      refine ⟨j, Or.inr ?_⟩
      rw [hj]; field_simp

end PiClosed

#print axioms PiClosed.DKUM_roots
#print axioms PiClosed.DKUM_totient_lcm
#print axioms PiClosed.DKUM_ell_mod_four
#print axioms PiClosed.DKUM_prim4
