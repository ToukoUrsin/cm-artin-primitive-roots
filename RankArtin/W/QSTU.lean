/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

QSTU: `RankArtin.quasiSmoothed : QuasiSmoothed` and `RankArtin.quasiUpper : QuasiUpper`, the smoothed
explicit formula and the uniform upper bound for split primes from a zero-free half-plane
`Re s > σ` (`1/2 ≤ σ < 1`) of the Dedekind zeta function, from `OMA.H0Q.qhfQ` and `OMA.H0Q.qkgQ`.
Uses (by import) code adapted from lefttosolve2/open-math-agents (Apache-2.0), proofs/…parts.i.lean @ f9b050ed.
-/
import Mathlib
import RankArtin.Interfaces
import RankArtin.Port.H0cQ
import ArtinPrimitiveRoots.W.STU

open Finset NumberField
open scoped Classical
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section

/-- A zero-free half-plane `Re s > σ` for the Dedekind zeta function of `K` gives `q5 K s ≠ 0`
there (`q5 K s = (s - 1) ζ_K(s)`, and `q5 K 1 ≠ 0`). -/
theorem QSTU.q5_ne_zero {σ : ℝ} (K : Type) [Field K] [NumberField K] (hZ : ZetaZeroFree σ K)
    (s : ℂ) (hs : σ < s.re) : OMA.H0.q5 K s ≠ 0 := by
  by_cases he : s = 1
  · exact he ▸ OMA.H0.qnm K
  rw [OMA.H0.qhw K he]
  exact mul_ne_zero (sub_ne_zero.mpr he) (hZ _ (OMA.H0.qd0 K) s hs he)

theorem QSTU.v4_nonneg (K : Type) [Field K] [NumberField K] (δ : ℝ) : 0 ≤ OMA.H0.v4 K δ := by
  have hd : 0 ≤ Real.log (discr K).natAbs := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
  unfold OMA.H0.v4
  positivity

theorem quasiSmoothed : QuasiSmoothed := by
  intro σ hσ hσ1 K _ _ hZ
  have hnz := QSTU.q5_ne_zero K hZ
  have hδ : 0 < min ((1 - σ) / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hδ' : min ((1 - σ) / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hδ2 : min ((1 - σ) / 2) (1 / 4) ≤ (1 - σ) / 2 := min_le_left _ _
  refine ⟨σ + min ((1 - σ) / 2) (1 / 4), OMA.H0.v4 K (min ((1 - σ) / 2) (1 / 4)), by linarith,
    QSTU.v4_nonneg K _, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := OMA.H0Q.qhfQ K hσ hσ1 hnz hδ hδ' hN
  have h3 : 0 ≤ (N : ℝ) ^ (σ + min ((1 - σ) / 2) (1 / 4)) *
      OMA.H0.v4 K (min ((1 - σ) / 2) (1 / 4)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (QSTU.v4_nonneg K _)
  rw [abs_le]
  constructor <;> linarith

theorem quasiUpper : QuasiUpper := by
  intro σ hσ hσ1
  obtain ⟨C, _hC, hq⟩ := OMA.H0Q.qkgQ hσ hσ1
  refine ⟨8 / 3, C, 55, fun K _ _ hZ N hN => ?_⟩
  have hlog : 4 ≤ Real.log N := by
    have h55 : (55 : ℝ) ≤ N := by exact_mod_cast hN
    have he : Real.exp 4 ≤ 55 := by
      have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := Real.exp_one_lt_d9
      rw [h1]
      calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 4
        _ ≤ 55 := by norm_num
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have key := hq K (QSTU.q5_ne_zero K hZ) N hlog
  have hsub : {p ∈ N.primesBelow | SplitsCompletely K p} ⊆ Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.1.2.one_lt.le, hp.1.1.le⟩
  calc (Module.finrank ℚ K : ℝ) * splitTheta K N
      = ∑ p ∈ {p ∈ N.primesBelow | SplitsCompletely K p}, L0.qh K p := by
        rw [splitTheta, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
        rw [STU.qh_of_splits K p hp.1.2 hp.2]
    _ ≤ ∑ m ∈ Icc 1 N, L0.qh K m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => L0.v5 K m)
    _ ≤ _ := key

end

end RankArtin

#print axioms RankArtin.quasiSmoothed
#print axioms RankArtin.quasiUpper
