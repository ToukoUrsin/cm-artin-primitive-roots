/-
GBD: `CircleArtin.gaussBridgeDensity : GaussBridgeDensity`.

From `SplitThetaAsympQ (1/2)` at `K = GaussField k` (Galois; complex conjugation is central by
`GaussCentralConj`, hence zero-free by `CentralConjZeroFree`) and at `K₁ = KummerField 1 1 = ℚ`
(degree 1: every element is rational, so conjugation is trivial under every embedding; every prime
splits), the elementary squeeze `ABD1.squeeze` gives `splitCount K N · log N / N → 1/n` and
`π'(N) log N / N → 1`; `GaussSplitting` and `CIndexLemmas` move from `splitCount` to
`#{p < N : p ≡ 1 mod 4, k ∣ cindex p}` (the two counts differ at most at the primes dividing
`10 k`); dividing gives `GaussDensity`.

Adapted from `CircleArtin/W/CBD.lean`, which is adapted from `RankArtin/W/RBD.lean` (which follows
`ArtinPrimitiveRoots/W/ABD1.lean`, Copyright 2026 Touko Ursin, released under the Apache License,
Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBD): radical field → `CircleField k`, `gindex S p` → `cindex p`,
`ZeroFreeAll σ` → `TotallyRealZeroFree` (with the totally-real instances), bad primes `p ∣ 10 k`.
Changed 30 November 2026 (part GBRIDGE): `CircleField k` → `GaussField k`, `TotallyRealZeroFree` →
`CentralConjZeroFree` (with `GaussCentralConj`, and the degree-one case done by hand), the counted
predicate is `p % 4 = 1 ∧ k ∣ cindex p`.
-/
import Mathlib
import CircleArtin.InterfacesG
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

/-- On a number field of degree `1` complex conjugation is trivial under every embedding. -/
theorem GBRIDGE_centralConj_of_finrank_one (K : Type) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1) :
    ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x) := by
  intro x
  have hbt : (⊥ : Subalgebra ℚ K) = ⊤ := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h
  have hx : x ∈ (⊥ : Subalgebra ℚ K) := by rw [hbt]; exact Algebra.mem_top
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
  refine ⟨algebraMap ℚ K r, fun φ => ?_⟩
  rw [eq_ratCast (algebraMap ℚ K) r, map_ratCast φ r, star_ratCast]

theorem gaussBridgeDensity : GaussBridgeDensity := by
  intro hAsymp hZF hGal hConj hSplit hC k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (GaussField k) := hGal k
  have hT := hAsymp (GaussField k) (hZF (GaussField k) (hConj k hk0))
  set n : ℝ := (Module.finrank ℚ (GaussField k) : ℝ) with hn
  have hn0 : n ≠ 0 := by
    rw [hn]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := GaussField k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (GaussField k) N / N) atTop (𝓝 n⁻¹) := by
    have h1 := hT.const_mul n⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hS' : Tendsto (fun N : ℕ => (splitCount (GaussField k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 n⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (GaussField k) p) n⁻¹ hT'
  -- the field K₁ = ℚ: prime counting
  have : IsGalois ℚ (KummerField 1 1) := kummerGalois 1 1
  have hT1 := hAsymp (KummerField 1 1) (hZF (KummerField 1 1)
    (GBRIDGE_centralConj_of_finrank_one _ (kummerField_finrank_one 1)))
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
  set m : ℕ := 10 * k with hm
  have hm0 : m ≠ 0 := Nat.mul_ne_zero (by norm_num) hk0
  have hagree : ∀ N : ℕ, ∀ p ∈ N.primesBelow, ¬ (p ∣ m) →
      ((p % 4 = 1 ∧ k ∣ cindex p) ↔ SplitsCompletely (GaussField k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnd (Dvd.dvd.mul_right (by norm_num) k)
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact hnd (Dvd.dvd.mul_right (by norm_num) k)
    rw [hSplit k p hk0 hpp hnd, (hC p hpp hp2 hp5).2.2 k]
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) ≤ #m.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hm0⟩
  have hDiff : ∀ N : ℕ, |(#{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} : ℝ) -
      splitCount (GaussField k) N| ≤ (#m.primeFactors : ℝ) := by
    intro N
    have h1 : #{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} ≤ splitCount (GaussField k) N +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (GaussField k) N ≤ #{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ m)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (#{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} : ℝ) ≤
        splitCount (GaussField k) N + #m.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (GaussField k) N : ℝ) ≤
        #{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} + #m.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((#{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} : ℝ) - splitCount (GaussField k) N) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#m.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#m.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | p % 4 = 1 ∧ k ∣ cindex p} : ℝ) *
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

end CircleArtin

#print axioms CircleArtin.gaussBridgeDensity
