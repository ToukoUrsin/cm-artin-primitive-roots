/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV3W.lean: the same proofs for `IndexSieve5`, 30 November 2026.
-/
import Mathlib
import RankArtin.Sieve5
import ArtinPrimitiveRoots.W.SWHOLEA
import RankArtin.W.SV3A
import RankArtin.W.SV5A

/-! SV5, part W: the single-prime densities `w {q}`: non-negative, `≤ const · u q`, and the
union bound `level y ≥ 1 - ∑_{q < y} w {q}`. -/

open Filter Finset Real
open scoped Topology
open Artin

namespace RankArtin
namespace SV5

noncomputable section
open scoped Classical

/-- `w {q}` is the density of the primes `p` with `q ∣ i p`. -/
theorem single_tendsto (S : IndexSieve5) {q : ℕ} (hq : q.Prime) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | q ∣ S.i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.w {q})) := by
  have h := S.dens {q} (fun q' hq' => by rw [mem_singleton.1 hq']; exact hq)
  simp only [mem_singleton, forall_eq] at h
  exact h

theorem w_single_nonneg (S : IndexSieve5) {q : ℕ} (hq : q.Prime) : 0 ≤ S.w {q} :=
  ge_of_tendsto' (single_tendsto S hq) fun N => by positivity

/-- `w {q} ≤ |A| (2 / log 2) u q`. -/
theorem w_single_le (S : IndexSieve5) {q : ℕ} (hq : q.Prime) :
    S.w {q} ≤ |S.A| * (2 / Real.log 2) * S.u q := by
  have hθ : 0 < 1 - S.θ := sub_pos.2 (theta_lt_one S)
  have herr : Tendsto (fun N : ℕ => (|S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2)) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    apply SWHOLE.tendsto_div_pi'_of_le (K := |S.C| * (4 / (1 - S.θ)) ^ 4)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h1 := SV3.rpow_mul_log_sq_le hθ hN
    rw [sub_sub_cancel] at h1
    have h4 : (0 : ℝ) ≤ |S.C| := abs_nonneg _
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 h4
    linarith
  have hg : Tendsto (fun N : ℕ => |S.A| * (2 / Real.log 2) * S.u q +
      (|S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2)) / (Nat.primeCounting' N : ℝ)) atTop
      (𝓝 (|S.A| * (2 / Real.log 2) * S.u q + 0)) := tendsto_const_nhds.add herr
  rw [add_zero] at hg
  refine le_of_tendsto_of_tendsto (single_tendsto S hq) hg ?_
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop S.N₀] with N h5 hN₀
  have hpp := SWHOLE.pi'_pos h5
  have h1 := single_le S hN₀ (by omega : 3 ≤ N) hq
  have h2 := SV3.div_log_le h5
  have hu := S.u_nonneg q
  have h3 : |S.A| * ((N : ℝ) / Real.log N) * S.u q ≤
      |S.A| * (2 / Real.log 2) * S.u q * (Nat.primeCounting' N : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg S.A) hu)
    linarith
  rw [div_le_iff₀ hpp, add_mul, div_mul_cancel₀ _ hpp.ne']
  linarith

/-- Union bound: `level y ≥ 1 - ∑_{q < y} w {q}`. -/
theorem level_ge (S : IndexSieve5) (y : ℕ) :
    1 - ∑ q ∈ y.primesBelow, S.w {q} ≤ S.level y := by
  have hf : Tendsto (fun N : ℕ => 1 - ∑ q ∈ y.primesBelow,
      (#{p ∈ N.primesBelow | q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop
      (𝓝 (1 - ∑ q ∈ y.primesBelow, S.w {q})) :=
    tendsto_const_nhds.sub (tendsto_finsetSum _ fun q hq =>
      single_tendsto S (Nat.mem_primesBelow.1 hq).2)
  refine le_of_tendsto_of_tendsto hf (level_tendsto S y) ?_
  filter_upwards [eventually_ge_atTop 5] with N h5
  have hpp := SWHOLE.pi'_pos h5
  rw [← sum_div, le_div_iff₀ hpp, sub_mul, one_mul, div_mul_cancel₀ _ hpp.ne']
  have hsub : N.primesBelow ⊆ {p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} ∪
      y.primesBelow.biUnion (fun q => {p ∈ N.primesBelow | q ∣ S.i p}) := by
    intro p hp
    rw [mem_union, mem_filter, mem_biUnion]
    by_cases h : ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p
    · exact Or.inl ⟨hp, h⟩
    · simp only [not_forall, not_not] at h
      obtain ⟨q, hq, hqd⟩ := h
      exact Or.inr ⟨q, hq, mem_filter.2 ⟨hp, hqd⟩⟩
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [Nat.primesBelow_card_eq_primeCounting'] at hcard
  have hc : (Nat.primeCounting' N : ℝ) ≤
      (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) +
        ∑ q ∈ y.primesBelow, (#{p ∈ N.primesBelow | q ∣ S.i p} : ℝ) := by
    exact_mod_cast hcard
  linarith

theorem w_summable (S : IndexSieve5) : Summable fun q : Nat.Primes => S.w {(q : ℕ)} :=
  Summable.of_nonneg_of_le (fun q => w_single_nonneg S q.2) (fun q => w_single_le S q.2)
    (S.summable.mul_left _)

/-- `level y ≥ 1 - ∑_q w {q}`. -/
theorem level_ge_tsum (S : IndexSieve5) (y : ℕ) :
    1 - ∑' q : Nat.Primes, S.w {(q : ℕ)} ≤ S.level y := by
  have h1 := level_ge S y
  have h2 : (∑ x ∈ (y.primesBelow.subtype Nat.Prime : Finset Nat.Primes), S.w {(x : ℕ)}) =
      ∑ q ∈ y.primesBelow, S.w {q} :=
    sum_subtype_of_mem (fun q => S.w {q}) (fun q hq => (Nat.mem_primesBelow.1 hq).2)
  have key : ∀ s : Finset Nat.Primes, (∑ x ∈ s, S.w {(x : ℕ)}) ≤
      ∑' q : Nat.Primes, S.w {(q : ℕ)} := fun s =>
    Summable.sum_le_tsum s (fun q _ => w_single_nonneg S q.2) (w_summable S)
  have h3 : ∑ q ∈ y.primesBelow, S.w {q} ≤ ∑' q : Nat.Primes, S.w {(q : ℕ)} :=
    h2.symm.trans_le (key (y.primesBelow.subtype Nat.Prime))
  linarith

end

end SV5
end RankArtin
