/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the counting argument of `Artin.orderBound`
(ArtinPrimitiveRoots/W/ORD.lean) and the proof of `RankArtin.genDensityTranslation`
(RankArtin/W/GDT.lean) were adapted from `(ZMod p)ˣ` to the rotation `rot p` of the circle.
Changed 30 November 2026 (part PSPLIT): port of CircleArtin/W/CORD.lean to the parameters
`(m, n)` (`5 ↦ ℓ`, `(3, 4) ↦ (A, B)`, the bound `5 < p` ↦ `bad m n < p`, the constant `3 ↦ ℓ`).
-/
/-
Part PSPLIT: the group-theoretic pieces for the circle.

* `cIndexLemmas`: `orderOf (rot m n p) * cindex m n p = circleCard p` etc., from
  `rot m n p ^ circleCard p = 1` (`ORDA.lean`).
* `circleOrderBound`: at most `ℓ z²` primes `p > bad m n` have `orderOf (rot m n p) ≤ z`
  (`ORDB.lean`).
* `circleDensityTranslation`: adapted from `RankArtin/W/GDT.lean`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.ORDA
import PiArtin.W.ORDB
import ArtinPrimitiveRoots.W.IDX
import RankArtin.W.GDT

open Filter Finset
open scoped Topology

namespace PiArtin

open scoped Classical

theorem cIndexLemmas (m n : ℤ) (_h : Good m n) : CIndexLemmas m n := by
  intro p hp hpb
  have hpow : rot m n p ^ CircleArtin.circleCard p = 1 :=
    PSPLIT_rot_pow_circleCard hp (PSPLIT_ne_two hpb) (PSPLIT_ell_ne_zero hpb)
  have hn := PSPLIT_circleCard_pos hp
  have hdvd : orderOf (rot m n p) ∣ CircleArtin.circleCard p := orderOf_dvd_of_pow_eq_one hpow
  have hopos : 0 < orderOf (rot m n p) := Nat.pos_of_dvd_of_pos hdvd hn
  have hmul : orderOf (rot m n p) * cindex m n p = CircleArtin.circleCard p :=
    Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_, ?_⟩
  · constructor
    · intro h1
      rw [h1, mul_one] at hmul
      exact hmul
    · intro h1
      rw [h1] at hmul
      exact Nat.eq_of_mul_eq_mul_left hn (hmul.trans (mul_one _).symm)
  · intro k
    rw [Artin.dvd_iff_aux k (orderOf (rot m n p)) (cindex m n p) hopos, hmul,
      orderOf_dvd_iff_pow_eq_one]

theorem circleOrderBound (m n : ℤ) (h : Good m n) : CircleOrderBound m n := by
  refine ⟨((ell m n).natAbs : ℝ), fun z N => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = (ell m n).natAbs := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 z).biUnion
      (fun j => (PSPLIT_ab m n j).2.natAbs.primeFactors) := ⟨_, rfl⟩
  have hTcard : T.card ≤ L * (z * z) := by
    rw [hT]
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.Icc 1 z, ((PSPLIT_ab m n j).2.natAbs.primeFactors).card
        ≤ ∑ j ∈ Finset.Icc 1 z, L * z := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          rw [hL]
          exact (PSPLIT_b_card h j hj.1).trans (Nat.mul_le_mul_left _ hj.2)
      _ = L * (z * z) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  have hsub : #{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * cindex m n p} ≤
      T.card := by
    refine card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp
    obtain ⟨hpN, hbp, hle⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpN
    have hpb : ¬ p ∣ bad m n := PSPLIT_not_dvd_bad_of_lt h hbp
    obtain ⟨hmul, -, -⟩ := cIndexLemmas m n h p hpp hpb
    have hn := PSPLIT_circleCard_pos hpp
    have hipos : 0 < cindex m n p := by
      rcases Nat.eq_zero_or_pos (cindex m n p) with h0 | h0
      · rw [h0, mul_zero] at hmul; omega
      · exact h0
    have hopos : 0 < orderOf (rot m n p) := by
      rcases Nat.eq_zero_or_pos (orderOf (rot m n p)) with h0 | h0
      · rw [h0, zero_mul] at hmul; omega
      · exact h0
    have hoz : orderOf (rot m n p) ≤ z :=
      Nat.le_of_mul_le_mul_right (hmul.le.trans hle) hipos
    have hd := PSPLIT_dvd_b hpp (PSPLIT_ell_ne_zero hpb) _ (pow_orderOf_eq_one (rot m n p))
    rw [hT, Finset.mem_biUnion]
    exact ⟨orderOf (rot m n p), Finset.mem_Icc.2 ⟨hopos, hoz⟩,
      Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hd,
        Int.natAbs_ne_zero.2 (PSPLIT_b_ne_zero h _ hopos)⟩⟩
  have h1 : (#{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * cindex m n p} : ℝ) ≤
      ((L * (z * z) : ℕ) : ℝ) := by exact_mod_cast hsub.trans hTcard
  push_cast at h1
  rw [Real.rpow_two]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma PSPLIT_partialDensity (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity {p | p.Prime} N =
      (#{p ∈ N.primesBelow | p ∈ S} : ℝ) / (Nat.primeCounting' N : ℝ) := by
  simp only [Set.partialDensity]
  have h1 : ({p | p.Prime} ∩ Set.Iio N : Set ℕ) = ↑N.primesBelow := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  rw [h1, Set.ncard_coe_finset, Nat.primesBelow_card_eq_primeCounting']
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, coe_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hg, hp⟩, hN⟩
    exact ⟨⟨hN, hp⟩, hg⟩
  · rintro ⟨⟨hN, hp⟩, hg⟩
    exact ⟨⟨hg, hp⟩, hN⟩

/-- Two sets of primes that agree above `B` have the same density. -/
lemma PSPLIT_density_iff (S : Set ℕ) (Q : ℕ → Prop) [DecidablePred (· ∈ S)] [DecidablePred Q]
    (B : ℕ)
    (hiff : ∀ p : ℕ, p.Prime → B < p → (p ∈ S ↔ Q p)) (D : ℝ) :
    S.HasDensity D {p | p.Prime} ↔
      Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | Q p} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) := by
  unfold Set.HasDensity
  apply tendsto_iff_of_dist
  have hπ : Tendsto (fun N : ℕ => ((B + 1 : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ))
      atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting') _
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hπ
  rw [PSPLIT_partialDensity, Real.dist_eq, ← sub_div, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.primeCounting' N : ℝ) from Nat.cast_nonneg _)]
  have h1 := RankArtin.GDT_card_le (fun p => p ∈ S) Q B N
    (fun p hp hB => (hiff p hp hB).1)
  have h2 := RankArtin.GDT_card_le Q (fun p => p ∈ S) B N
    (fun p hp hB => (hiff p hp hB).2)
  have h1' : (#{p ∈ N.primesBelow | p ∈ S} : ℝ) ≤
      (#{p ∈ N.primesBelow | Q p} : ℝ) + ((B + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (#{p ∈ N.primesBelow | Q p} : ℝ) ≤
      (#{p ∈ N.primesBelow | p ∈ S} : ℝ) + ((B + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : |(#{p ∈ N.primesBelow | p ∈ S} : ℝ) -
      (#{p ∈ N.primesBelow | Q p} : ℝ)| ≤ ((B + 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

theorem circleDensityTranslation (m n : ℤ) (h : Good m n) : CircleDensityTranslation m n := by
  intro hC D
  refine PSPLIT_density_iff (CircleSet m n) (fun p => cindex m n p = 1) (bad m n) ?_ D
  intro p hp hB
  rw [(hC p hp (PSPLIT_not_dvd_bad_of_lt h hB)).2.1]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨hp, h1⟩⟩

end PiArtin

#print axioms PiArtin.cIndexLemmas
#print axioms PiArtin.circleOrderBound
#print axioms PiArtin.circleDensityTranslation
