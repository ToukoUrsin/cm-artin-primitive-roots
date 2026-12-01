/-
BD: `LucasArtin.torusBridgeDensity (P Q) (h : NonDeg P Q) : TorusBridgeDensity P Q`.

Port of `PiArtin/W/BD.lean` (the case `P = 2m`, `Q = m² + n²` an odd prime) to all `(P, Q)` with
`NonDeg P Q`.
From `SplitThetaAsympQ (1/2)` at `K = TorusField P Q k` (Galois, totally real, hence zero-free by
`TotallyRealZeroFree`) and at `K₁ = KummerField 1 1 = ℚ`, the elementary squeeze `ABD1.squeeze`
gives `splitCount K N · log N / N → 1/d` and `π'(N) log N / N → 1`; `TorusSplitting P Q` and
`TIndexLemmas P Q` move from `splitCount` to `#{p < N : k ∣ tindex P Q p}` (the two counts differ
at most at the primes dividing `bad P Q * k`, a non-zero number); dividing gives `TorusDensity P Q`.

Adapted from `PiArtin/W/BD.lean`, which is adapted from `CircleArtin/W/CBD.lean`, which is adapted
from `RankArtin/W/RBD.lean` (which follows
`ArtinPrimitiveRoots/W/ABD1.lean`, Copyright 2026 Touko Ursin, released under the Apache License,
Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBD): radical field → `CircleField k`, `gindex S p` → `cindex p`,
`ZeroFreeAll σ` → `TotallyRealZeroFree` (with the totally-real instances), bad primes `p ∣ 10 k`.
Changed 30 November 2026 (part PBRIDGE): parameters `(m n : ℤ)`, bad primes `p ∣ bad m n * k`
(with `PBRIDGE_bad_ne_zero`), the degree is called `d`.
Changed 1 December 2026 (part LBRIDGE): parameters `(P Q : ℤ)` with `NonDeg P Q`,
`CircleField m n` → `TorusField P Q`, `cindex m n` → `tindex P Q`, `circleCard p` → `tcard P Q p`,
bad primes `p ∣ bad P Q * k` (with `LBRIDGE_bad_ne_zero`, from `NonDeg` alone: no primality of `Q`).
-/
import Mathlib
import LucasArtin.Interfaces
import CircleArtin.W.CBD
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

/-- `bad P Q = |2 P Q D| ≠ 0` for `NonDeg P Q` (`P ≠ 0`, `0 ≤ P² < 4Q`, `D = P² - 4Q < 0`). -/
theorem LBRIDGE_bad_ne_zero (P Q : ℤ) (h : NonDeg P Q) : bad P Q ≠ 0 := by
  obtain ⟨hlt, hP, -⟩ := h
  have hQ : Q ≠ 0 := by
    have := sq_nonneg P
    intro h0
    rw [h0] at hlt
    linarith
  have hD : P ^ 2 - 4 * Q ≠ 0 := by
    intro h0
    linarith
  unfold bad
  rw [Int.natAbs_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hQ) hD

/-- `0 < tcard P Q p ≤ p + 1`. -/
theorem LBRIDGE_tcard_bounds (P Q : ℤ) (p : ℕ) (hp : 2 ≤ p) :
    0 < tcard P Q p ∧ tcard P Q p ≤ p + 1 := by
  unfold tcard
  split_ifs <;> constructor <;> omega

theorem torusBridgeDensity (P Q : ℤ) (h : NonDeg P Q) : TorusBridgeDensity P Q := by
  intro hAsymp hZF hGal hTR hSplit hC k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (TorusField P Q k) := hGal k
  have : NumberField.IsTotallyReal (TorusField P Q k) := hTR k hk0
  have hT := hAsymp (TorusField P Q k) (hZF (TorusField P Q k))
  set d : ℝ := (Module.finrank ℚ (TorusField P Q k) : ℝ) with hd
  have hd0 : d ≠ 0 := by
    rw [hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := TorusField P Q k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (TorusField P Q k) N / N) atTop (𝓝 d⁻¹) := by
    have h1 := hT.const_mul d⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  have hS' : Tendsto (fun N : ℕ => (splitCount (TorusField P Q k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 d⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (TorusField P Q k) p) d⁻¹ hT'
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
  set M : ℕ := bad P Q * k with hM
  have hM0 : M ≠ 0 := Nat.mul_ne_zero (LBRIDGE_bad_ne_zero P Q h) hk0
  have hagree : ∀ N : ℕ, ∀ p ∈ N.primesBelow, ¬ (p ∣ M) →
      (k ∣ tindex P Q p ↔ SplitsCompletely (TorusField P Q k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hpb : ¬ p ∣ bad P Q := fun hb => hnd (Dvd.dvd.mul_right hb k)
    rw [hSplit k p hk0 hpp hnd]
    exact (hC p hpp hpb).2.2 k
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) ≤ #M.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hM0⟩
  have hDiff : ∀ N : ℕ, |(#{p ∈ N.primesBelow | k ∣ tindex P Q p} : ℝ) -
      splitCount (TorusField P Q k) N| ≤ (#M.primeFactors : ℝ) := by
    intro N
    have h1 : #{p ∈ N.primesBelow | k ∣ tindex P Q p} ≤ splitCount (TorusField P Q k) N +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (TorusField P Q k) N ≤ #{p ∈ N.primesBelow | k ∣ tindex P Q p} +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (#{p ∈ N.primesBelow | k ∣ tindex P Q p} : ℝ) ≤
        splitCount (TorusField P Q k) N + #M.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (TorusField P Q k) N : ℝ) ≤
        #{p ∈ N.primesBelow | k ∣ tindex P Q p} + #M.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((#{p ∈ N.primesBelow | k ∣ tindex P Q p} : ℝ) - splitCount (TorusField P Q k) N) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#M.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#M.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | k ∣ tindex P Q p} : ℝ) *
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

end LucasArtin

#print axioms LucasArtin.LBRIDGE_bad_ne_zero
#print axioms LucasArtin.LBRIDGE_tcard_bounds
#print axioms LucasArtin.torusBridgeDensity
