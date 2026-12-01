/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV5W.lean for `CMArtin.PairSieve` (several indices above each prime: every count of
primes becomes a sum of `Multiset.countP` over the primes), 1 December 2026.
-/
import Mathlib
import CMArtin.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA
import RankArtin.W.SV3A
import CMArtin.W.PSA

/-! PS, part W: the single-prime densities `w {q}`: non-negative, `≤ const · u q`, and the
union bound `level y ≥ w ∅ - ∑_{q < y} w {q}` (`w ∅` is the density of all pairs). -/

open Filter Finset Real
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-- `w {q}` is the density of the pairs with `q ∣ i`. -/
theorem CS_single_tendsto (S : PairSieve) {q : ℕ} (hq : q.Prime) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.w {q})) := by
  have h := S.dens {q} (fun q' hq' => by rw [mem_singleton.1 hq']; exact hq)
  refine h.congr fun N => ?_
  have e : (∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q' ∈ ({q} : Finset ℕ), q' ∣ i) (S.idx p)) =
      ∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (S.idx p) :=
    sum_congr rfl fun p _ => Multiset.countP_congr rfl (fun i _ => by simp)
  rw [e]

theorem CS_w_single_nonneg (S : PairSieve) {q : ℕ} (hq : q.Prime) : 0 ≤ S.w {q} :=
  ge_of_tendsto' (CS_single_tendsto S hq) fun N => by positivity

/-- `w {q} ≤ |A| (2 / log 2) u q`. -/
theorem CS_w_single_le (S : PairSieve) {q : ℕ} (hq : q.Prime) :
    S.w {q} ≤ |S.A| * (2 / Real.log 2) * S.u q := by
  have hθ : 0 < 1 - S.θ := sub_pos.2 (CS_theta_lt_one S)
  have herr : Tendsto (fun N : ℕ => (|S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2)) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    apply SWHOLE.tendsto_div_pi'_of_le (K := |S.C| * (4 / (1 - S.θ)) ^ 4)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h1 := RankArtin.SV3.rpow_mul_log_sq_le hθ hN
    rw [sub_sub_cancel] at h1
    have h4 : (0 : ℝ) ≤ |S.C| := abs_nonneg _
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 h4
    linarith
  have hg : Tendsto (fun N : ℕ => |S.A| * (2 / Real.log 2) * S.u q +
      (|S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2)) / (Nat.primeCounting' N : ℝ)) atTop
      (𝓝 (|S.A| * (2 / Real.log 2) * S.u q + 0)) := tendsto_const_nhds.add herr
  rw [add_zero] at hg
  refine le_of_tendsto_of_tendsto (CS_single_tendsto S hq) hg ?_
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop S.N₀] with N h5 hN₀
  have hpp := SWHOLE.pi'_pos h5
  have h1 := CS_single_le S hN₀ (by omega : 3 ≤ N) hq
  have h2 := RankArtin.SV3.div_log_le h5
  have hu := S.u_nonneg q
  have h3 : |S.A| * ((N : ℝ) / Real.log N) * S.u q ≤
      |S.A| * (2 / Real.log 2) * S.u q * (Nat.primeCounting' N : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg S.A) hu)
    linarith
  rw [div_le_iff₀ hpp, add_mul, div_mul_cancel₀ _ hpp.ne']
  linarith

/-- Union bound: `level y ≥ w ∅ - ∑_{q < y} w {q}`. -/
theorem CS_level_ge (S : PairSieve) (y : ℕ) :
    S.w ∅ - ∑ q ∈ y.primesBelow, S.w {q} ≤ S.level y := by
  have h0 := S.dens ∅ (fun q hq => absurd hq (notMem_empty q))
  have hf : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ (∅ : Finset ℕ), q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ) - ∑ q ∈ y.primesBelow,
      ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop
      (𝓝 (S.w ∅ - ∑ q ∈ y.primesBelow, S.w {q})) :=
    h0.sub (tendsto_finsetSum _ fun q hq =>
      CS_single_tendsto S (Nat.mem_primesBelow.1 hq).2)
  refine le_of_tendsto_of_tendsto' hf (CS_level_tendsto S y) fun N => ?_
  rw [← sum_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 : ∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ (∅ : Finset ℕ), q ∣ i) (S.idx p) ≤
      ∑ p ∈ N.primesBelow, Multiset.countP (fun i => (∀ q ∈ y.primesBelow, ¬ q ∣ i) ∨
        ∃ q ∈ y.primesBelow, q ∣ i) (S.idx p) := by
    refine CS_sum_mono fun p _ i _ _ => ?_
    by_cases h : ∀ q ∈ y.primesBelow, ¬ q ∣ i
    · exact Or.inl h
    · simp only [not_forall, not_not] at h
      obtain ⟨q, hq, hqd⟩ := h
      exact Or.inr ⟨q, hq, hqd⟩
  have h2 := CS_sum_or_le N.primesBelow S.idx (fun _ i => ∀ q ∈ y.primesBelow, ¬ q ∣ i)
    (fun _ i => ∃ q ∈ y.primesBelow, q ∣ i)
  have h3 := CS_sum_exists_le N.primesBelow S.idx y.primesBelow (fun q i => q ∣ i)
  have hc : ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => ∀ q ∈ (∅ : Finset ℕ), q ∣ i) (S.idx p) : ℕ) : ℝ) ≤
      ((∑ p ∈ N.primesBelow,
        Multiset.countP (fun i => ∀ q ∈ y.primesBelow, ¬ q ∣ i) (S.idx p) : ℕ) : ℝ) +
        ∑ q ∈ y.primesBelow,
          ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]
    exact le_trans h1 (le_trans h2 (Nat.add_le_add_left h3 _))
  linarith

theorem CS_w_summable (S : PairSieve) : Summable fun q : Nat.Primes => S.w {(q : ℕ)} :=
  Summable.of_nonneg_of_le (fun q => CS_w_single_nonneg S q.2) (fun q => CS_w_single_le S q.2)
    (S.summable.mul_left _)

/-- `level y ≥ w ∅ - ∑_q w {q}`. -/
theorem CS_level_ge_tsum (S : PairSieve) (y : ℕ) :
    S.w ∅ - ∑' q : Nat.Primes, S.w {(q : ℕ)} ≤ S.level y := by
  have h1 := CS_level_ge S y
  have h2 : (∑ x ∈ (y.primesBelow.subtype Nat.Prime : Finset Nat.Primes), S.w {(x : ℕ)}) =
      ∑ q ∈ y.primesBelow, S.w {q} :=
    sum_subtype_of_mem (fun q => S.w {q}) (fun q hq => (Nat.mem_primesBelow.1 hq).2)
  have key : ∀ s : Finset Nat.Primes, (∑ x ∈ s, S.w {(x : ℕ)}) ≤
      ∑' q : Nat.Primes, S.w {(q : ℕ)} := fun s =>
    Summable.sum_le_tsum s (fun q _ => CS_w_single_nonneg S q.2) (CS_w_summable S)
  have h3 : ∑ q ∈ y.primesBelow, S.w {q} ≤ ∑' q : Nat.Primes, S.w {(q : ℕ)} :=
    h2.symm.trans_le (key (y.primesBelow.subtype Nat.Prime))
  linarith

end

end CMArtin
