/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
GBD: `LucasArtin.cmBridgeDensity (P Q) (h : NonDeg P Q) : CMBridgeDensity P Q`.

Port of `PiArtin/W/GBD.lean` (the case `P = 2m`, `Q = m² + n²` an odd prime) to all `(P, Q)` with
`NonDeg P Q`.
From `SplitThetaAsympQ (1/2)` at `K = CMField P Q k` (Galois; complex conjugation is central by
`CMCentralConj P Q`, hence zero-free by `CentralConjZeroFree`) and at `K₁ = KummerField 1 1 = ℚ`,
the elementary squeeze `ABD1.squeeze` gives `splitCount K N · log N / N → 1/d` and
`π'(N) log N / N → 1`; `CMSplitting P Q` and `TIndexLemmas P Q` move from `splitCount` to
`#{p < N : D is a square mod p, k ∣ tindex P Q p}` (the two counts differ at most at the primes
dividing `bad P Q * k`); dividing gives `CMDensity P Q`.

Adapted from `PiArtin/W/GBD.lean`, which is adapted from `CircleArtin/W/GBD.lean`, which is adapted
from `CircleArtin/W/CBD.lean`, which is
adapted from `RankArtin/W/RBD.lean` (which follows `ArtinPrimitiveRoots/W/ABD1.lean`,
Copyright 2026 Touko Ursin, released under the Apache License, Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBD): radical field → `CircleField k`, `gindex S p` → `cindex p`,
`ZeroFreeAll σ` → `TotallyRealZeroFree` (with the totally-real instances), bad primes `p ∣ 10 k`.
Changed 30 November 2026 (part GBRIDGE): `CircleField k` → `GaussField k`, `TotallyRealZeroFree` →
`CentralConjZeroFree` (with `GaussCentralConj`, and the degree-one case done by hand), the counted
predicate is `p % 4 = 1 ∧ k ∣ cindex p`.
Changed 30 November 2026 (part PBRIDGE): parameters `(m n : ℤ)`, bad primes `p ∣ bad m n * k`
(with `PBRIDGE_bad_ne_zero`), the degree is called `d`.
Changed 1 December 2026 (part LBRIDGE): parameters `(P Q : ℤ)` with `NonDeg P Q`,
`GaussField m n` → `CMField P Q`, `cindex m n` → `tindex P Q`, the counted predicate is
`IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p`, bad primes `p ∣ bad P Q * k`.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.BD
import CircleArtin.W.GBD
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

theorem cmBridgeDensity (P Q : ℤ) (h : NonDeg P Q) : CMBridgeDensity P Q := by
  intro hAsymp hZF hGal hConj hSplit hC k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (CMField P Q k) := hGal k
  have hT := hAsymp (CMField P Q k) (hZF (CMField P Q k) (hConj k hk0))
  set d : ℝ := (Module.finrank ℚ (CMField P Q k) : ℝ) with hd
  have hd0 : d ≠ 0 := by
    rw [hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := CMField P Q k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (CMField P Q k) N / N) atTop (𝓝 d⁻¹) := by
    have h1 := hT.const_mul d⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  have hS' : Tendsto (fun N : ℕ => (splitCount (CMField P Q k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 d⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (CMField P Q k) p) d⁻¹ hT'
  -- the field K₁ = ℚ: prime counting
  have : IsGalois ℚ (KummerField 1 1) := kummerGalois 1 1
  have hT1 := hAsymp (KummerField 1 1) (hZF (KummerField 1 1)
    (CircleArtin.GBRIDGE_centralConj_of_finrank_one _ (kummerField_finrank_one 1)))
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
      ((IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p) ↔ SplitsCompletely (CMField P Q k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hpb : ¬ p ∣ bad P Q := fun hb => hnd (Dvd.dvd.mul_right hb k)
    rw [hSplit k p hk0 hpp hnd, (hC p hpp hpb).2.2 k]
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) ≤ #M.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, hp.2, hM0⟩
  have hDiff : ∀ N : ℕ, |(#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} : ℝ) -
      splitCount (CMField P Q k) N| ≤ (#M.primeFactors : ℝ) := by
    intro N
    have h1 : #{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} ≤ splitCount (CMField P Q k) N +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (CMField P Q k) N ≤ #{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} +
        #(N.primesBelow.filter (fun p : ℕ => p ∣ M)) := by
      unfold splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} : ℝ) ≤
        splitCount (CMField P Q k) N + #M.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (CMField P Q k) N : ℝ) ≤
        #{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} + #M.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} : ℝ) - splitCount (CMField P Q k) N) *
        (Real.log N / N)) atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#M.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#M.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p} : ℝ) *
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

#print axioms LucasArtin.cmBridgeDensity
