/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

HTH (part CH2): `CMArtin.homThetaUpper : HomQh → HomThetaUpper` and
`CMArtin.homThetaAsymp : HomQh → HomThetaAsymp`: the prime ideal theorem (upper bound uniform in the
field, and asymptotic) for the prime ideals of degree one of an arbitrary number field with zero-free
zeta function, in the form of counts of ring homomorphisms `𝓞 K →+* ZMod p`.
Port of `RankArtin.quasiUpper` (RankArtin/W/QSTU.lean) and of `Artin.STA1_key`, `Artin.STA1_main`
(ArtinPrimitiveRoots/W/STA1A.lean; see the provenance header of that file) without `IsGalois ℚ K`:
1 December 2026, the split primes are replaced by all primes `p` weighted with `L0.qh K p`, so the
discriminant term of `STA1_key` disappears.
-/
import Mathlib
import CMArtin.Interfaces
import RankArtin.W.QSTU
import RankArtin.W.QSTA

open Filter Finset NumberField
open scoped Topology Classical

namespace CMArtin

noncomputable section

lemma CH2_homTheta_eq (hq : HomQh) (K : Type) [Field K] [NumberField K] (N : ℕ) :
    homTheta K N = ∑ p ∈ N.primesBelow, L0.qh K p := by
  unfold homTheta
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hq K p (Nat.mem_primesBelow.mp hp).2]

lemma CH2_primesBelow_subset (N : ℕ) : N.primesBelow ⊆ Icc 1 N := by
  intro p hp
  rw [Nat.mem_primesBelow] at hp
  rw [Finset.mem_Icc]
  exact ⟨hp.2.one_lt.le, hp.1.le⟩

theorem homThetaUpper (hq : HomQh) : HomThetaUpper := by
  obtain ⟨C, _hC, hqk⟩ := OMA.H0Q.qkgQ (σ := 1 / 2) le_rfl (by norm_num)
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
  have key := hqk K (RankArtin.QSTU.q5_ne_zero K hZ) N hlog
  calc homTheta K N = ∑ p ∈ N.primesBelow, L0.qh K p := CH2_homTheta_eq hq K N
    _ ≤ ∑ m ∈ Icc 1 N, L0.qh K m :=
        Finset.sum_le_sum_of_subset_of_nonneg (CH2_primesBelow_subset N) (fun m _ _ => L0.v5 K m)
    _ ≤ _ := key

/-- `0 ≤ ∑_{n ≤ N} qh K n - ∑_{p < N} qh K p ≤ [K:ℚ] ∑_{n ≤ N, n not prime} Λ(n) + [K:ℚ] log N`. -/
lemma CH2_key (K : Type) [Field K] [NumberField K] (N : ℕ) :
    0 ≤ (∑ n ∈ Icc 1 N, L0.qh K n) - ∑ p ∈ N.primesBelow, L0.qh K p ∧
    (∑ n ∈ Icc 1 N, L0.qh K n) - ∑ p ∈ N.primesBelow, L0.qh K p ≤
      (Module.finrank ℚ K : ℝ) *
        (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n)
      + (Module.finrank ℚ K : ℝ) * Real.log N := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hsplit : ∑ n ∈ Icc 1 N, L0.qh K n =
      ∑ n ∈ Icc 1 N \ N.primesBelow, L0.qh K n + ∑ p ∈ N.primesBelow, L0.qh K p :=
    (Finset.sum_sdiff (CH2_primesBelow_subset N)).symm
  rw [hsplit, add_sub_cancel_right]
  refine ⟨Finset.sum_nonneg fun n _ => L0.v5 K n, ?_⟩
  have hlogN : 0 ≤ d * Real.log N := mul_nonneg hd0 (Real.log_natCast_nonneg N)
  have hpt : ∀ n ∈ Icc 1 N \ N.primesBelow, L0.qh K n ≤
      (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) +
        (if n = N then d * Real.log N else 0) := by
    intro n hn
    have hn' := Finset.mem_sdiff.mp hn
    have hnI := Finset.mem_Icc.mp hn'.1
    have g1 : 0 ≤ (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) := by
      split_ifs <;> first | exact le_rfl | exact mul_nonneg hd0 ArithmeticFunction.vonMangoldt_nonneg
    have g2 : 0 ≤ (if n = N then d * Real.log N else 0) := by
      split_ifs
      · exact hlogN
      · exact le_rfl
    by_cases hpr : n.Prime
    · have hnN : n = N := by
        by_contra hne
        exact hn'.2 (Nat.mem_primesBelow.mpr ⟨lt_of_le_of_ne hnI.2 hne, hpr⟩)
      have h : L0.qh K n ≤ d * Real.log N := by
        rw [← hnN]
        exact Artin.STA1_qhN_le K n
      rw [if_pos hnN]
      linarith
    · have h := L0.qdl K n
      rw [if_pos hpr]
      linarith
  calc ∑ n ∈ Icc 1 N \ N.primesBelow, L0.qh K n
      ≤ ∑ n ∈ Icc 1 N \ N.primesBelow,
          ((if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) +
            (if n = N then d * Real.log N else 0)) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ Icc 1 N \ N.primesBelow,
          (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0)) +
        (∑ n ∈ Icc 1 N \ N.primesBelow, (if n = N then d * Real.log N else 0)) := by
        rw [Finset.sum_add_distrib]
    _ ≤ d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n)
        + d * Real.log N := by
        gcongr ?_ + ?_
        · calc (∑ n ∈ Icc 1 N \ N.primesBelow,
                (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0))
              ≤ ∑ n ∈ Icc 1 N, (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun n _ _ => ?_
                split_ifs <;> first | exact le_rfl | exact mul_nonneg hd0 ArithmeticFunction.vonMangoldt_nonneg
            _ = d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) := by
                rw [Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                split_ifs <;> simp
        · rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact hlogN

/-- `∑_{p < N} qh K p / N → 1` from the prime ideal theorem `∑_{n ≤ N} qh K n / N → 1`. -/
lemma CH2_main (K : Type) [Field K] [NumberField K]
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, L0.qh K n) / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow, L0.qh K p) / (N : ℝ)) atTop (𝓝 1) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, Real.rpow_one] using h1
  have hU : Tendsto (fun N : ℕ => (d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) + d * Real.log N) / N) atTop (𝓝 0) := by
    have h2 := (Artin.STA1_nonprime.const_mul d).add (hlog.const_mul d)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun N => ?_
    ring
  have hE : Tendsto (fun N : ℕ => ((∑ n ∈ Icc 1 N, L0.qh K n) - ∑ p ∈ N.primesBelow, L0.qh K p) / N)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun N => ?_) (fun N => ?_)
    · exact div_nonneg (CH2_key K N).1 (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (CH2_key K N).2 (Nat.cast_nonneg _)
  have h3 := h.sub hE
  rw [sub_zero] at h3
  refine h3.congr fun N => ?_
  ring

theorem homThetaAsymp (hq : HomQh) : HomThetaAsymp := by
  intro K _ _ hZ
  obtain ⟨κ, E, hκ, hE, hbd⟩ := RankArtin.quasiSmoothed (1 / 2) le_rfl (by norm_num) K hZ
  have h := CH2_main K (RankArtin.QSTA_pit K κ E hκ hE hbd)
  refine h.congr fun N => ?_
  rw [CH2_homTheta_eq hq K N]

end

end CMArtin

#print axioms CMArtin.homThetaUpper
#print axioms CMArtin.homThetaAsymp
