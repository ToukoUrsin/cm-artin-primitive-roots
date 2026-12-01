/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
RBD: `RankArtin.radicalBridgeDensity : RadicalBridgeDensity`.

From `SplitThetaAsympQ σ` at `K = ℚ(ζ_k, S^{1/k})` and at `K₁ = ℚ` (where every prime splits),
the elementary squeeze `ABD1.squeeze` gives `splitCount K N · log N / N → 1/n` and
`π'(N) log N / N → 1`; `RadicalSplitting` and `GIndexLemmas` move from `splitCount` to
`#{p < N : k ∣ gindex S p}` (the two counts differ at most at the primes dividing `k ∏ S`);
dividing gives `RadicalDensity S`.
-/
import Mathlib
import RankArtin.Interfaces
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

theorem radicalBridgeDensity : RadicalBridgeDensity := by
  intro σ hAsymp hZF hGal hSplit hG S hne hS k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (RadicalField S k) := hGal S k
  have hT := hAsymp (RadicalField S k) (hZF (RadicalField S k))
  set n : ℝ := (Module.finrank ℚ (RadicalField S k) : ℝ) with hn
  have hn0 : n ≠ 0 := by
    rw [hn]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := RadicalField S k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (RadicalField S k) N / N) atTop (𝓝 n⁻¹) := by
    have h1 := hT.const_mul n⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hS' : Tendsto (fun N : ℕ => (splitCount (RadicalField S k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 n⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (RadicalField S k) p) n⁻¹ hT'
  -- the field K₁ = ℚ: prime counting
  have : IsGalois ℚ (KummerField 1 1) := kummerGalois 1 1
  have hT1 := hAsymp (KummerField 1 1) (hZF (KummerField 1 1))
  have hT1' : Tendsto (fun N : ℕ => splitTheta (KummerField 1 1) N / N) atTop (𝓝 1) := by
    refine hT1.congr (fun N => ?_)
    rw [kummerField_finrank_one, Nat.cast_one, one_mul]
  have hP0 := ABD1.squeeze (fun p => SplitsCompletely (KummerField 1 1) p) 1 hT1'
  have hP : Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ) * (Real.log N / N)) atTop (𝓝 1) := by
    refine hP0.congr (fun N => ?_)
    rw [Finset.filter_true_of_mem
      (fun p hp => ABD1.splitsCompletely_one 1 p (Nat.prime_of_mem_primesBelow hp)),
      Nat.primesBelow_card_eq_primeCounting']
  -- the count vs splitCount
  set m : ℕ := k * ∏ ℓ ∈ S, ℓ with hm
  have hm0 : m ≠ 0 :=
    Nat.mul_ne_zero hk0 (Finset.prod_ne_zero_iff.mpr (fun ℓ hℓ => (hS ℓ hℓ).ne_zero))
  have hagree : ∀ N : ℕ, ∀ p ∈ N.primesBelow, ¬ (p ∣ m) →
      (k ∣ gindex S p ↔ SplitsCompletely (RadicalField S k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hnk : ¬ p ∣ k := fun h => hnd (dvd_mul_of_dvd_left h _)
    have hnl : ∀ ℓ ∈ S, ¬ p ∣ ℓ := fun ℓ hℓ h =>
      hnd (dvd_mul_of_dvd_right (dvd_trans h (Finset.dvd_prod_of_mem _ hℓ)) _)
    rw [hSplit S k p hne hk0 hpp hnk hnl]
    exact (hG S p hpp hnl).2.2 k
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) ≤ #m.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hm0⟩
  have hDiff : ∀ N : ℕ, |(#{p ∈ N.primesBelow | k ∣ gindex S p} : ℝ) -
      splitCount (RadicalField S k) N| ≤ (#m.primeFactors : ℝ) := by
    intro N
    have h1 : #{p ∈ N.primesBelow | k ∣ gindex S p} ≤ splitCount (RadicalField S k) N +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (RadicalField S k) N ≤ #{p ∈ N.primesBelow | k ∣ gindex S p} +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (#{p ∈ N.primesBelow | k ∣ gindex S p} : ℝ) ≤
        splitCount (RadicalField S k) N + #m.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (RadicalField S k) N : ℝ) ≤
        #{p ∈ N.primesBelow | k ∣ gindex S p} + #m.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((#{p ∈ N.primesBelow | k ∣ gindex S p} : ℝ) - splitCount (RadicalField S k) N) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#m.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#m.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | k ∣ gindex S p} : ℝ) *
      (Real.log N / N)) atTop (𝓝 n⁻¹) := by
    have h1 := hS'.add hD
    rw [add_zero] at h1
    refine h1.congr (fun N => ?_)
    ring
  -- divide
  have hQ := hK.div hP one_ne_zero
  rw [div_one] at hQ
  refine hQ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hne' : Real.log N / N ≠ 0 := div_ne_zero (Real.log_pos hN1).ne' (by positivity)
  exact mul_div_mul_right _ _ hne'

end

end RankArtin

#print axioms RankArtin.radicalBridgeDensity
