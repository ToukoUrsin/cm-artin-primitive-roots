/-
BD: `PiArtin.circleBridgeDensity (m n) (h : Good m n) : CircleBridgeDensity m n`.

Port of `CircleArtin/W/CBD.lean` (the case `(m, n) = (2, 1)`) to `π = m + n i`.
From `SplitThetaAsympQ (1/2)` at `K = CircleField m n k` (Galois, totally real, hence zero-free by
`TotallyRealZeroFree`) and at `K₁ = KummerField 1 1 = ℚ`, the elementary squeeze `ABD1.squeeze`
gives `splitCount K N · log N / N → 1/d` and `π'(N) log N / N → 1`; `CircleSplitting m n` and
`CIndexLemmas m n` move from `splitCount` to `#{p < N : k ∣ cindex m n p}` (the two counts differ
at most at the primes dividing `bad m n * k`, a non-zero number); dividing gives `CircleDensity m n`.

Adapted from `CircleArtin/W/CBD.lean`, which is adapted from `RankArtin/W/RBD.lean` (which follows
`ArtinPrimitiveRoots/W/ABD1.lean`, Copyright 2026 Touko Ursin, released under the Apache License,
Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBD): radical field → `CircleField k`, `gindex S p` → `cindex p`,
`ZeroFreeAll σ` → `TotallyRealZeroFree` (with the totally-real instances), bad primes `p ∣ 10 k`.
Changed 30 November 2026 (part PBRIDGE): parameters `(m n : ℤ)`, bad primes `p ∣ bad m n * k`
(with `PBRIDGE_bad_ne_zero`), the degree is called `d`.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.W.CBD
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace PiArtin

noncomputable section
open scoped Classical

/-- `bad m n = |2 m n ℓ| ≠ 0` for `Good m n`. -/
theorem PBRIDGE_bad_ne_zero (m n : ℤ) (h : Good m n) : bad m n ≠ 0 := by
  obtain ⟨hp, -⟩ := h
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_add, Int.natAbs_pow] at hp
    exact Nat.Prime.not_prime_pow le_rfl hp
  have hn : n ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, add_zero, Int.natAbs_pow] at hp
    exact Nat.Prime.not_prime_pow le_rfl hp
  have hl : m ^ 2 + n ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hp
    exact Nat.not_prime_zero hp
  unfold bad
  rw [Int.natAbs_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) hn) hl

theorem circleBridgeDensity (m n : ℤ) (h : Good m n) : CircleBridgeDensity m n := by
  intro hAsymp hZF hGal hTR hSplit hC k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (CircleField m n k) := hGal k
  have : NumberField.IsTotallyReal (CircleField m n k) := hTR k hk0
  have hT := hAsymp (CircleField m n k) (hZF (CircleField m n k))
  set d : ℝ := (Module.finrank ℚ (CircleField m n k) : ℝ) with hd
  have hd0 : d ≠ 0 := by
    rw [hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := CircleField m n k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (CircleField m n k) N / N) atTop (𝓝 d⁻¹) := by
    have h1 := hT.const_mul d⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  have hS' : Tendsto (fun N : ℕ => (splitCount (CircleField m n k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 d⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (CircleField m n k) p) d⁻¹ hT'
  -- the field K₁ = ℚ: prime counting
  have : IsGalois ℚ (KummerField 1 1) := kummerGalois 1 1
  have : NumberField.IsTotallyReal (KummerField 1 1) :=
    CircleArtin.CBRIDGE_totallyReal_of_finrank_one _ (kummerField_finrank_one 1)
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
  set M : ℕ := bad m n * k with hM
  have hM0 : M ≠ 0 := Nat.mul_ne_zero (PBRIDGE_bad_ne_zero m n h) hk0
  have hagree : ∀ N : ℕ, ∀ p ∈ N.primesBelow, ¬ (p ∣ M) →
      (k ∣ cindex m n p ↔ SplitsCompletely (CircleField m n k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hpb : ¬ p ∣ bad m n := fun hb => hnd (Dvd.dvd.mul_right hb k)
    rw [hSplit k p hk0 hpp hnd]
    exact (hC p hpp hpb).2.2 k
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) ≤ #M.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hM0⟩
  have hDiff : ∀ N : ℕ, |(#{p ∈ N.primesBelow | k ∣ cindex m n p} : ℝ) -
      splitCount (CircleField m n k) N| ≤ (#M.primeFactors : ℝ) := by
    intro N
    have h1 : #{p ∈ N.primesBelow | k ∣ cindex m n p} ≤ splitCount (CircleField m n k) N +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (CircleField m n k) N ≤ #{p ∈ N.primesBelow | k ∣ cindex m n p} +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (#{p ∈ N.primesBelow | k ∣ cindex m n p} : ℝ) ≤
        splitCount (CircleField m n k) N + #M.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (CircleField m n k) N : ℝ) ≤
        #{p ∈ N.primesBelow | k ∣ cindex m n p} + #M.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((#{p ∈ N.primesBelow | k ∣ cindex m n p} : ℝ) - splitCount (CircleField m n k) N) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#M.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#M.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | k ∣ cindex m n p} : ℝ) *
      (Real.log N / N)) atTop (𝓝 d⁻¹) := by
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

end PiArtin

#print axioms PiArtin.PBRIDGE_bad_ne_zero
#print axioms PiArtin.circleBridgeDensity
