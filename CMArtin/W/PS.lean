/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV5.lean for `CMArtin.PairSieve` (several indices above each prime: every count of
primes becomes a sum of `Multiset.countP` over the primes), 1 December 2026.
-/
import Mathlib
import CMArtin.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA
import CMArtin.W.PSA
import CMArtin.W.PSS
import CMArtin.W.PSW

/-! PS: the sieve for `PairSieve` (`PairSieveDensity`): several indices above each prime (at
most `m`), group order `n p ≤ p + 1`, error `N^θ`, order exponent `ρ > 1`, `θ ρ ≤ 1`, middle
range `(N^(1-θ) / log⁵ N, N^(1-θ) log N]`.  Adapted from RankArtin/W/SV5. -/

open Filter Finset Real
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-- The density of the pairs with index `1` is any limit `D` of the levels lying below all of them. -/
theorem CS_density_tendsto (S : PairSieve) (D : ℝ) (hlim : Tendsto S.level atTop (𝓝 D))
    (hDle : ∀ y, D ≤ S.level y) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => i = 1) (S.idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) := by
  have hg := fun y : ℕ => CS_level_tendsto S y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y₁, hy₁⟩ :=
    (Filter.Tendsto.eventually_lt_const (show D < D + ε / 2 by linarith) hlim).exists
  obtain ⟨y₀, hsmall⟩ := CS_small S (ε / 5) (by linarith)
  have hBc : Tendsto (fun N : ℕ => ((S.m : ℝ) * ((S.B : ℝ) + 1)) / (Nat.primeCounting' N : ℝ))
      atTop (𝓝 0) := by
    apply SWHOLE.tendsto_div_pi'_of_le (K := ((S.m : ℝ) * ((S.B : ℝ) + 1)) * 4)
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [abs_of_nonneg (by positivity), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (SWHOLE.one_le_div_log_sq hN)
  have hmid := S.middle.const_mul (S.m : ℝ)
  rw [mul_zero] at hmid
  have e1 : ∀ᶠ N : ℕ in atTop,
      ((∑ p ∈ N.primesBelow,
        Multiset.countP (fun i => ∀ q ∈ y₁.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ) < D + ε :=
    Filter.Tendsto.eventually_lt_const (by linarith) (hg y₁)
  have e2 : ∀ᶠ N : ℕ in atTop, D - ε / 5 <
      ((∑ p ∈ N.primesBelow,
        Multiset.countP (fun i => ∀ q ∈ y₀.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ) :=
    Filter.Tendsto.eventually_const_lt (by linarith [hDle y₀]) (hg y₀)
  have e3 : ∀ᶠ N : ℕ in atTop, (S.m : ℝ) *
      ((#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p} : ℝ) /
          (Nat.primeCounting' N : ℝ)) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hmid
  have e4 : ∀ᶠ N : ℕ in atTop,
      ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => S.B < p ∧ ∃ q : ℕ, q.Prime ∧
        (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ i) (S.idx p) : ℕ) : ℝ) /
          (Nat.primeCounting' N : ℝ) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) (CS_large S)
  have e5 : ∀ᶠ N : ℕ in atTop,
      ((S.m : ℝ) * ((S.B : ℝ) + 1)) / (Nat.primeCounting' N : ℝ) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hBc
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (hsmall.and (eventually_ge_atTop 5)))))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hN₀ N hN
  have hpp := SWHOLE.pi'_pos h7
  rw [← mul_div_assoc] at h3
  rw [div_lt_iff₀ hpp] at h1 h3 h4 h5 h6
  rw [lt_div_iff₀ hpp] at h2
  have hF1 : ∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (S.idx p) ≤
      ∑ p ∈ N.primesBelow,
        Multiset.countP (fun i => ∀ q ∈ y₁.primesBelow, ¬ q ∣ i) (S.idx p) := by
    refine CS_sum_mono fun p _ i _ hi q hq hqd => ?_
    rw [hi] at hqd
    exact (Nat.mem_primesBelow.1 hq).2.ne_one (Nat.dvd_one.1 hqd)
  have hBs : ∑ p ∈ N.primesBelow, Multiset.countP (fun _ => p ≤ S.B) (S.idx p) ≤
      S.m * (S.B + 1) :=
    (CS_sum_const_le N.primesBelow S.idx S.m S.card_le (fun p => p ≤ S.B)).trans
      (Nat.mul_le_mul_left _
        ((card_le_card (fun p hp => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hp).2))).trans
          (card_range _).le))
  have hMid : ∑ p ∈ N.primesBelow, Multiset.countP (fun _ => ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p) (S.idx p) ≤
      S.m * #{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p} :=
    CS_sum_const_le N.primesBelow S.idx S.m S.card_le (fun p => ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p)
  have hcov : ∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ y₀.primesBelow, ¬ q ∣ i) (S.idx p) ≤
      ∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (S.idx p) +
      (∑ p ∈ N.primesBelow, Multiset.countP (fun _ => p ≤ S.B) (S.idx p) +
      (∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∃ q : ℕ, q.Prime ∧ y₀ ≤ q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 ∧ q ∣ i) (S.idx p) +
      (∑ p ∈ N.primesBelow, Multiset.countP (fun _ => ∃ q : ℕ, q.Prime ∧
        (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p) (S.idx p) +
      ∑ p ∈ N.primesBelow, Multiset.countP (fun i => S.B < p ∧ ∃ q : ℕ, q.Prime ∧
        (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ i) (S.idx p)))) := by
    refine CS_sum_cover5 N.primesBelow S.idx
      (fun _ i => ∀ q ∈ y₀.primesBelow, ¬ q ∣ i) (fun _ i => i = 1) (fun p _ => p ≤ S.B)
      (fun _ i => ∃ q : ℕ, q.Prime ∧ y₀ ≤ q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 ∧ q ∣ i)
      (fun p _ => ∃ q : ℕ, q.Prime ∧ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p)
      (fun p i => S.B < p ∧ ∃ q : ℕ, q.Prime ∧
        (N : ℝ) ^ (1 - S.θ) * Real.log N < q ∧ q ∣ i) ?_
    intro p hpN i hi hpy
    have hpp := (Nat.mem_primesBelow.1 hpN).2
    by_cases hi1 : i = 1
    · exact Or.inl hi1
    by_cases hB : p ≤ S.B
    · exact Or.inr (Or.inl hB)
    rw [not_le] at hB
    have hdvd := S.i_dvd p hpp hB i hi
    obtain ⟨q, hqdef⟩ : ∃ q, q = i.minFac := ⟨_, rfl⟩
    have hq : q.Prime := by rw [hqdef]; exact Nat.minFac_prime hi1
    have hqd : q ∣ i := by rw [hqdef]; exact Nat.minFac_dvd _
    have hyq : y₀ ≤ q := by
      by_contra hlt
      rw [not_le] at hlt
      exact hpy q (Nat.mem_primesBelow.2 ⟨hlt, hq⟩) hqd
    have hqn : q ∣ S.n p := hqd.trans hdvd
    by_cases hX : (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5
    · exact Or.inr (Or.inr (Or.inl ⟨q, hq, hyq, hX, hqd⟩))
    rw [not_le] at hX
    by_cases hY : (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, hX, hY, hqn⟩)))
    rw [not_le] at hY
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hB, q, hq, hY, hqd⟩)))
  have hF1' : ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (S.idx p) : ℕ) : ℝ) ≤
      ((∑ p ∈ N.primesBelow,
        Multiset.countP (fun i => ∀ q ∈ y₁.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) :=
    Nat.cast_le.2 hF1
  have hBs' : ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun _ => p ≤ S.B) (S.idx p) : ℕ) : ℝ) ≤ (S.m : ℝ) * ((S.B : ℝ) + 1) := by
    exact_mod_cast hBs
  have hMid' : ((∑ p ∈ N.primesBelow, Multiset.countP (fun _ => ∃ q : ℕ, q.Prime ∧
      (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p) (S.idx p) : ℕ) : ℝ) ≤
      (S.m : ℝ) * (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧
        (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) * Real.log N ∧ q ∣ S.n p} : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 hMid
  have hcov' := (Nat.cast_le (α := ℝ)).2 hcov
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at hcov'
  have hup : ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (S.idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ) < D + ε := by
    rw [div_lt_iff₀ hpp]; linarith
  have hlow : D - ε < ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => i = 1) (S.idx p) : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ) := by
    rw [lt_div_iff₀ hpp]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The sieve for `PairSieve`: the pairs with index `1` have density `lim_y level y` (relative to
the number of primes), which is at least `w ∅ - ∑_q w {q}`. -/
theorem pairSieveDensity : PairSieveDensity := by
  unfold PairSieveDensity
  intro S
  have hg : ∀ y : ℕ, Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ y.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := fun y => CS_level_tendsto S y
  have hanti : Antitone S.level := by
    intro y y' hyy'
    refine le_of_tendsto_of_tendsto' (hg y') (hg y) fun N => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Nat.cast_le.2 (CS_sum_mono fun p _ i _ hp q hq => ?_)
    exact hp q (Nat.mem_primesBelow.2
      ⟨lt_of_lt_of_le (Nat.mem_primesBelow.1 hq).1 hyy', (Nat.mem_primesBelow.1 hq).2⟩)
  have hnn : ∀ y, 0 ≤ S.level y := fun y => ge_of_tendsto' (hg y) fun N => by positivity
  have hbdd : BddBelow (Set.range S.level) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hnn y⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  obtain ⟨D, hD⟩ : ∃ D, D = ⨅ y, S.level y := ⟨_, rfl⟩
  rw [← hD] at hlim
  have hDle : ∀ y, D ≤ S.level y := fun y => hD ▸ ciInf_le hbdd y
  exact ⟨D, hlim, CS_density_tendsto S D hlim hDle, CS_w_summable S,
    ge_of_tendsto' hlim fun y => CS_level_ge_tsum S y⟩

end

end CMArtin

#print axioms CMArtin.pairSieveDensity
