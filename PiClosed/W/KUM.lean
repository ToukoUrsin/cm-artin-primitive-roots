/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

KUM (part DKUM, 1 December 2026): `PiClosed.gaussDegreeAssembly`,
`NoOddRoot m n → SqrtIff m n → [K_k : ℚ] ε = 2 k φ(k)` for squarefree `k`.
Adapted from `ArtinPrimitiveRoots/W/DEGASM.lean` (`Artin.kummerDegreeAssembly`): the base field
`ℚ(ζ_k)` is replaced by `ℚ(i, ζ_k) = ℚ(ζ_lcm(4,k))`, the polynomial `X^k - a` over `ℚ` by
`kumPoly m n k`, and the exponent `h` is `1` (1 December 2026).
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.DEGASMA
import PiArtin.Interfaces
import PiArtin.W.DEGA
import PiClosed.Interfaces
import PiClosed.W.KUMA

open Polynomial

namespace PiClosed

open PiArtin

theorem gaussDegreeAssembly (m n : ℤ) (h : PiArtin.Good m n) : GaussDegreeAssembly m n := by
  intro hNO hSq k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have : NeZero k := ⟨hk0⟩
  obtain ⟨I, w, ζ, hI, hw0, hw, hζ, hroots⟩ := DKUM_roots m n h hk0
  -- the cyclotomic subfield `ℚ(i, ζ_k) = ℚ(ζ_lcm(4,k))`
  set N := Nat.lcm 4 k with hN
  have hN0 : N ≠ 0 := Nat.lcm_ne_zero (by norm_num) hk0
  have : NeZero N := ⟨hN0⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : (GaussField m n k), IsPrimitiveRoot ζ' N :=
    ⟨_, (DKUM_prim4 hI).pow_mul_pow_lcm hζ (by norm_num) hk0⟩
  set K₀ : IntermediateField ℚ (GaussField m n k) := IntermediateField.adjoin ℚ {ζ'} with hK₀def
  have hcyc : IsCyclotomicExtension {N} ℚ K₀ :=
    hζ'.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap ℚ K₀).injective
  have hK₀ : Module.finrank ℚ K₀ = 2 * k.totient := by
    rw [IsCyclotomicExtension.finrank K₀ (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hN0)), hN,
      DKUM_totient_lcm hk]
  have hζ'K : ζ' ∈ K₀ := IntermediateField.mem_adjoin_simple_self ℚ ζ'
  have hIK : I ∈ K₀ := by
    have hI4 : I ^ N = 1 := by
      obtain ⟨c, hc⟩ := Nat.dvd_lcm_left 4 k
      rw [hN, hc, pow_mul, (DKUM_prim4 hI).pow_eq_one, one_pow]
    obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one hI4
    rw [← hj]; exact pow_mem hζ'K j
  have hζK : ζ ∈ K₀ := by
    have h1 : ζ ^ N = 1 := by
      obtain ⟨c, hc⟩ := Nat.dvd_lcm_right 4 k
      rw [hN, hc, pow_mul, hζ.pow_eq_one, one_pow]
    obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one h1
    rw [← hj]; exact pow_mem hζ'K j
  let I0 : K₀ := ⟨I, hIK⟩
  let ζ0 : K₀ := ⟨ζ, hζK⟩
  have hI0L : algebraMap K₀ (GaussField m n k) I0 = I := rfl
  have hI0 : I0 ^ 2 = -1 :=
    (algebraMap K₀ (GaussField m n k)).injective (by rw [map_pow, map_neg, map_one, hI0L]; exact hI)
  have hl0 : ((ell m n : ℤ) : (GaussField m n k)) ≠ 0 := Int.cast_ne_zero.mpr (PDEG_ell_ne_zero m n h)
  have hmI : (m : (GaussField m n k)) - (n : (GaussField m n k)) * I ≠ 0 := by
    intro h0
    apply hl0
    have hl : ((ell m n : ℤ) : (GaussField m n k)) = (m : (GaussField m n k)) ^ 2 + (n : (GaussField m n k)) ^ 2 := by unfold ell; push_cast; ring
    rw [hl]
    linear_combination ((m : (GaussField m n k)) + (n : (GaussField m n k)) * I) * h0 + (n : (GaussField m n k)) ^ 2 * hI
  have hmI0 : (m : K₀) - (n : K₀) * I0 ≠ 0 := by
    intro h0
    apply hmI
    have := congrArg (algebraMap K₀ (GaussField m n k)) h0
    rw [map_sub, map_mul, map_intCast, map_intCast, map_zero, hI0L] at this
    exact this
  set a0 : K₀ := ((m : K₀) + (n : K₀) * I0) / ((m : K₀) - (n : K₀) * I0) with ha0
  have hwK : w ^ k = algebraMap K₀ (GaussField m n k) a0 := by
    rw [ha0, map_div₀, map_add, map_sub, map_mul, map_intCast, map_intCast, hI0L, eq_div_iff hmI]
    exact hw
  have hint : IsIntegral K₀ w := Artin.DEGASM.isIntegral_of_pow_eq hk0 hwK
  -- (GaussField m n k) = K₀(w)
  have htop : IntermediateField.adjoin K₀ {w} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((kumPoly m n k).rootSet (GaussField m n k)) := by
      rw [SplittingField.adjoin_rootSet]; trivial
    have hle : Algebra.adjoin ℚ ((kumPoly m n k).rootSet (GaussField m n k)) ≤
        ((IntermediateField.adjoin K₀ {w}).restrictScalars ℚ).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      intro α hα
      rw [mem_rootSet] at hα
      have hwmem : w ∈ IntermediateField.adjoin K₀ {w} :=
        IntermediateField.mem_adjoin_simple_self K₀ w
      have hζmem : ζ ∈ IntermediateField.adjoin K₀ {w} :=
        IntermediateField.algebraMap_mem _ ζ0
      have hlmem : ((ell m n : ℤ) : (GaussField m n k)) ∈ IntermediateField.adjoin K₀ {w} := intCast_mem _ _
      rw [SetLike.mem_coe, IntermediateField.mem_toSubalgebra,
        IntermediateField.mem_restrictScalars]
      obtain ⟨j, hj | hj⟩ := hroots α hα.2
      · rw [hj]
        exact mul_mem (pow_mem hζmem _) (mul_mem hlmem hwmem)
      · rw [hj]
        exact mul_mem (pow_mem hζmem _) (mul_mem hlmem (inv_mem hwmem))
    exact hle hx
  have hfr : Module.finrank K₀ (GaussField m n k) = (minpoly K₀ w).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have htower := Module.finrank_mul_finrank ℚ K₀ (GaussField m n k)
  -- non-powers in K₀
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ y : K₀, y ^ p ≠ a0 := by
    intro p hp hp2 y hy
    refine @hNO p N hp hp2 hN0 K₀ _ _ (by convert hcyc) I0 hI0 ⟨y, ?_⟩
    rw [hy, ha0, div_mul_cancel₀ _ hmI0]
  have hSqK := @hSq k hk K₀ _ _ (by convert hcyc) I0 hI0
  have hsqiff : (∃ y : K₀, y ^ 2 = a0) ↔ ell m n ∣ (k : ℤ) := by
    rw [← hSqK]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hy, ha0, div_mul_cancel₀ _ hmI0]⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [ha0, eq_div_iff hmI0, hy]⟩
  have hentiff : Artin.entangled (ell m n) k ↔ 2 ∣ k ∧ ell m n ∣ (k : ℤ) :=
    ⟨fun he => ⟨he.1, he.2.2⟩, fun he => ⟨he.1, DKUM_ell_mod_four m n h, he.2⟩⟩
  rw [← htower, hK₀, hfr]
  by_cases h2k : 2 ∣ k
  · obtain ⟨k1, hk1⟩ := h2k
    have hm : Odd k1 := by
      rcases Nat.even_or_odd k1 with ⟨r, hr⟩ | hm
      · exfalso
        have h4 : 2 * 2 ∣ k := ⟨r, by rw [hk1, hr]; ring⟩
        exact absurd (Nat.isUnit_iff.mp (hk 2 h4)) (by norm_num)
      · exact hm
    have hne2 : ∀ p : ℕ, p ∣ k1 → p ≠ 2 := by
      rintro p hpm rfl; exact hm.not_two_dvd_nat hpm
    have hwK' : w ^ (2 * k1) = algebraMap K₀ (GaussField m n k) a0 := by rw [← hk1]; exact hwK
    have hkt : k * k.totient = 2 * k1 * k.totient := by rw [← hk1]
    by_cases hsq : ∃ y : K₀, y ^ 2 = a0
    · obtain ⟨y, hy⟩ := hsq
      have hent : Artin.entangled (ell m n) k := hentiff.mpr ⟨⟨k1, hk1⟩, hsqiff.mp ⟨y, hy⟩⟩
      have hd : (minpoly K₀ w).natDegree = k1 := by
        refine Artin.DEGASM.natDegree_minpoly_sq hm (δ := y) ?_ (by rw [hy]; exact hwK')
        intro p hp hpm z hz
        exact hodd p hp (hne2 p hpm) z (hz.trans hy)
      rw [hd, ite_eq_left hent, hkt]; ring
    · have hent : ¬ Artin.entangled (ell m n) k :=
        fun he => hsq (hsqiff.mpr (hentiff.mp he).2)
      have hd : (minpoly K₀ w).natDegree = 2 * k1 :=
        Artin.DEGASM.natDegree_minpoly_two_mul hm (fun p hp hpm => hodd p hp (hne2 p hpm))
          (fun y hy => hsq ⟨y, hy⟩) hwK'
      rw [hd, ite_eq_right hent, hkt]; ring
  · have hent : ¬ Artin.entangled (ell m n) k := fun he => h2k (hentiff.mp he).1
    have hkodd : Odd k := Nat.not_even_iff_odd.mp (fun he => h2k he.two_dvd)
    have hd : (minpoly K₀ w).natDegree = k :=
      Artin.DEGASM.natDegree_minpoly_eq (irreducible_X_pow_sub_C_of_odd hkodd (fun p hp hpk =>
        hodd p hp (by rintro rfl; exact h2k hpk))) hwK
    rw [hd, ite_eq_right hent]; ring

end PiClosed

#print axioms PiClosed.gaussDegreeAssembly
