/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Adapted from RankArtin/W/SV5S.lean for `CMArtin.PairSieve` (several indices above each prime: every count of
primes becomes a sum of `Multiset.countP` over the primes), 1 December 2026.
-/
import Mathlib
import CMArtin.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA
import RankArtin.W.SV3A
import CMArtin.W.PSA

/-! PS, part S: small range `y ≤ q ≤ N^(1-θ) / log⁵ N` for `PairSieve`
(adapted from RankArtin/W/SV5S). -/

open Filter Finset Real
open scoped Topology
open Artin

namespace CMArtin

noncomputable section
open scoped Classical

theorem CS_small (S : PairSieve) (ε : ℝ) (hε : 0 < ε) : ∃ y : ℕ, ∀ᶠ N : ℕ in atTop,
    ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 ∧ q ∣ i) (S.idx p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ) < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ1 : 0 < 1 - S.θ := sub_pos.2 (CS_theta_lt_one S)
  set K : ℝ := |S.A| * (2 / Real.log 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (div_pos two_pos hlog2).le
  set δ : ℝ := ε / 2 / (K + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ * (K + 1) = ε / 2 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 S.summable δ hδ0
  refine ⟨s.sup (fun q : Nat.Primes => (q : ℕ)) + 1, ?_⟩
  set y := s.sup (fun q : Nat.Primes => (q : ℕ)) + 1 with hy
  have herr : Tendsto (fun N : ℕ => (|S.C| * ((N : ℝ) / Real.log N ^ 3) +
      |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2)) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    apply SWHOLE.tendsto_div_pi'_of_le (K := |S.C| + |S.C| * (4 / (1 - S.θ)) ^ 4)
    filter_upwards [eventually_ge_atTop 3] with N hN
    have h1 := RankArtin.SV3.rpow_mul_log_sq_le hθ1 (N := N) (by omega)
    rw [sub_sub_cancel] at h1
    have hlN := SWHOLE.one_le_log hN
    have hl : 0 < Real.log N := by linarith
    have h2 : (N : ℝ) / Real.log N ^ 3 ≤ (N : ℝ) / Real.log N ^ 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hl 2)
        (pow_le_pow_right₀ hlN (by norm_num))
    have h0 : 0 ≤ (N : ℝ) / Real.log N ^ 3 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hl.le 3)
    have h3 : 0 ≤ (N : ℝ) ^ S.θ * Real.log N ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hl.le 2)
    have h4 : (0 : ℝ) ≤ |S.C| := abs_nonneg _
    rw [abs_of_nonneg (add_nonneg (mul_nonneg h4 h0) (mul_nonneg h4 h3))]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_left h2 h4]
  have herr' := Filter.Tendsto.eventually_lt_const (show (0 : ℝ) < ε / 2 by linarith) herr
  filter_upwards [herr', eventually_ge_atTop 5, eventually_ge_atTop S.N₀] with N hN h5 hN₀
  have hN3 : 3 ≤ N := by omega
  have hlN := SWHOLE.one_le_log hN3
  have hl : 0 < Real.log N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hpp := SWHOLE.pi'_pos h5
  rw [div_lt_iff₀ hpp] at hN
  rw [div_lt_iff₀ hpp]
  set X : ℝ := (N : ℝ) ^ (1 - S.θ) / Real.log N ^ 5 with hXdef
  have hX0 : 0 ≤ X := div_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg hl.le 5)
  set Q := {q ∈ (⌊X⌋₊ + 1).primesBelow | y ≤ q} with hQ
  have hcard : ∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q : ℝ) ≤ X ∧ q ∣ i) (S.idx p) ≤
      ∑ q ∈ Q, ∑ p ∈ N.primesBelow, Multiset.countP (fun i => q ∣ i) (S.idx p) := by
    refine le_trans (CS_sum_mono (Ψ := fun _ i => ∃ q ∈ Q, q ∣ i) ?_)
      (CS_sum_exists_le N.primesBelow S.idx Q (fun q i => q ∣ i))
    rintro p - i - ⟨q, hq, hyq, hqX, hqd⟩
    refine ⟨q, ?_, hqd⟩
    rw [hQ, mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hqX), hq⟩, hyq⟩
  set M : ℝ := |S.A| * ((N : ℝ) / Real.log N) with hM
  set E : ℝ := |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) with hE
  have hterm : ∀ q ∈ Q, ((∑ p ∈ N.primesBelow,
      Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) ≤ M * S.u q + E := by
    intro q hqQ
    have hq : q.Prime := (Nat.mem_primesBelow.1 (mem_filter.1 hqQ).1).2
    exact CS_single_le S hN₀ hN3 hq
  have hsumu : ∑ q ∈ Q, S.u q < δ := by
    have hdisj : Disjoint (Q.subtype Nat.Prime : Finset Nat.Primes) s := by
      refine Finset.disjoint_left.2 fun x hxQ hxs => ?_
      have h3 : (x : ℕ) ∈ Q := Finset.mem_subtype.1 hxQ
      rw [hQ, mem_filter] at h3
      have h1 : (x : ℕ) ≤ s.sup (fun q : Nat.Primes => (q : ℕ)) :=
        Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hxs
      have h2 := h3.2
      omega
    have h := hs _ hdisj
    rw [Real.norm_eq_abs] at h
    have h2 : (∑ x ∈ Q.subtype Nat.Prime, S.u (x : ℕ)) = ∑ q ∈ Q, S.u q :=
      sum_subtype_of_mem (fun q => S.u q) (fun q hq => by
        rw [hQ, mem_filter, Nat.mem_primesBelow] at hq
        exact hq.1.2)
    have h4 : |∑ q ∈ Q, S.u q| < δ := by
      rw [← h2]
      exact h
    exact lt_of_le_of_lt (le_abs_self _) h4
  have hsum : ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q : ℝ) ≤ X ∧ q ∣ i) (S.idx p) : ℕ) : ℝ) ≤ M * (∑ q ∈ Q, S.u q) + (#Q : ℝ) * E := by
    calc _ ≤ ((∑ q ∈ Q, ∑ p ∈ N.primesBelow,
            Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) := Nat.cast_le.2 hcard
      _ = ∑ q ∈ Q, ((∑ p ∈ N.primesBelow,
            Multiset.countP (fun i => q ∣ i) (S.idx p) : ℕ) : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ q ∈ Q, (M * S.u q + E) := sum_le_sum hterm
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hQcard : (#Q : ℝ) ≤ X + 1 := by
    have h1 : #Q ≤ ⌊X⌋₊ + 1 :=
      (card_filter_le _ _).trans ((card_le_card (show (⌊X⌋₊ + 1).primesBelow ⊆ range (⌊X⌋₊ + 1) from
        fun p hp => mem_range.2 (Nat.mem_primesBelow.1 hp).1)).trans (card_range _).le)
    have h2 : (#Q : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    linarith [Nat.floor_le hX0]
  have hNN : (N : ℝ) ^ (1 - S.θ) * (N : ℝ) ^ S.θ = N := by
    rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  have hXid : X * ((N : ℝ) ^ S.θ * Real.log N ^ 2) = (N : ℝ) / Real.log N ^ 3 := by
    rw [hXdef, div_mul_eq_mul_div, ← mul_assoc, hNN,
      div_eq_div_iff (pow_pos hl 5).ne' (pow_pos hl 3).ne']
    ring
  have hE0 : 0 ≤ E :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg hl.le 2))
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hl.le)
  have hNl := RankArtin.SV3.div_log_le h5
  have f1 : M * (∑ q ∈ Q, S.u q) ≤ M * δ := mul_le_mul_of_nonneg_left hsumu.le hM0
  have f2 : M ≤ K * (Nat.primeCounting' N : ℝ) := by
    rw [hM, hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left hNl (abs_nonneg _)
  have f3 : M * δ ≤ K * (Nat.primeCounting' N : ℝ) * δ := mul_le_mul_of_nonneg_right f2 hδ0.le
  have f4 : K * δ ≤ ε / 2 := by nlinarith
  have f5 : K * (Nat.primeCounting' N : ℝ) * δ ≤ ε / 2 * (Nat.primeCounting' N : ℝ) := by
    calc K * (Nat.primeCounting' N : ℝ) * δ = (K * δ) * (Nat.primeCounting' N : ℝ) := by ring
      _ ≤ ε / 2 * (Nat.primeCounting' N : ℝ) := mul_le_mul_of_nonneg_right f4 hpp.le
  have g1 : (#Q : ℝ) * E ≤ (X + 1) * E := mul_le_mul_of_nonneg_right hQcard hE0
  have g2 : (X + 1) * E = |S.C| * ((N : ℝ) / Real.log N ^ 3) +
      |S.C| * ((N : ℝ) ^ S.θ * Real.log N ^ 2) := by
    rw [hE, ← hXid]; ring
  linarith

end

end CMArtin
