/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the counting argument of \`Artin.orderBound\`
(ArtinPrimitiveRoots/W/ORD.lean) and the proof of \`RankArtin.genDensityTranslation\`
(RankArtin/W/GDT.lean) were adapted from \`(ZMod p)ˣ\` to the rotation \`rot p\` of the circle.
-/
/-
Part CORD: the group-theoretic pieces for the circle.

* \`cIndexLemmas\`: \`orderOf (rot p) * cindex p = circleCard p\` etc., from \`rot p ^ circleCard p = 1\`
  (\`CORDA.lean\`).
* \`circleOrderBound\`: at most \`3 z²\` primes \`p > 5\` have \`orderOf (rot p) ≤ z\` (\`CORDB.lean\`).
* \`circleDensityTranslation\`: adapted from \`RankArtin/W/GDT.lean\`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CORDA
import CircleArtin.W.CORDB
import ArtinPrimitiveRoots.W.IDX
import RankArtin.W.GDT

open Filter Finset
open scoped Topology

namespace CircleArtin

open scoped Classical

theorem cIndexLemmas : CIndexLemmas := by
  intro p hp h2 h5
  have hpow := CORD_rot_pow_circleCard hp h2 h5
  have hn := CORD_circleCard_pos hp
  have hdvd : orderOf (rot p) ∣ circleCard p := orderOf_dvd_of_pow_eq_one hpow
  have hopos : 0 < orderOf (rot p) := Nat.pos_of_dvd_of_pos hdvd hn
  have hmul : orderOf (rot p) * cindex p = circleCard p := Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_, ?_⟩
  · constructor
    · intro h
      rw [h, mul_one] at hmul
      exact hmul
    · intro h
      rw [h] at hmul
      exact Nat.eq_of_mul_eq_mul_left hn (hmul.trans (mul_one _).symm)
  · intro k
    rw [Artin.dvd_iff_aux k (orderOf (rot p)) (cindex p) hopos, hmul, orderOf_dvd_iff_pow_eq_one]

theorem circleOrderBound : CircleOrderBound := by
  refine ⟨3, fun z N => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 z).biUnion
      (fun m => (CORD_ab m).2.natAbs.primeFactors) := ⟨_, rfl⟩
  have hTcard : T.card ≤ 3 * (z * z) := by
    rw [hT]
    refine card_biUnion_le.trans ?_
    calc ∑ m ∈ Finset.Icc 1 z, ((CORD_ab m).2.natAbs.primeFactors).card
        ≤ ∑ m ∈ Finset.Icc 1 z, 3 * z := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          exact (CORD_b_card m hm.1).trans (Nat.mul_le_mul_left _ hm.2)
      _ = 3 * (z * z) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  have hsub : #{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * cindex p} ≤ T.card := by
    refine card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp
    obtain ⟨hpN, h5p, hle⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpN
    have h5 : p ≠ 5 := by omega
    obtain ⟨hmul, -, -⟩ := cIndexLemmas p hpp (by omega) h5
    have hn := CORD_circleCard_pos hpp
    have hipos : 0 < cindex p := by
      rcases Nat.eq_zero_or_pos (cindex p) with h | h
      · rw [h, mul_zero] at hmul; omega
      · exact h
    have hopos : 0 < orderOf (rot p) := by
      rcases Nat.eq_zero_or_pos (orderOf (rot p)) with h | h
      · rw [h, zero_mul] at hmul; omega
      · exact h
    have hoz : orderOf (rot p) ≤ z :=
      Nat.le_of_mul_le_mul_right (hmul.le.trans hle) hipos
    have hd := CORD_dvd_b hpp h5 _ (pow_orderOf_eq_one (rot p))
    rw [hT, Finset.mem_biUnion]
    exact ⟨orderOf (rot p), Finset.mem_Icc.2 ⟨hopos, hoz⟩,
      Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hd,
        Int.natAbs_ne_zero.2 (CORD_b_ne_zero _ hopos)⟩⟩
  have h1 : (#{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * cindex p} : ℝ) ≤
      ((3 * (z * z) : ℕ) : ℝ) := by exact_mod_cast hsub.trans hTcard
  push_cast at h1
  rw [Real.rpow_two]
  nlinarith

lemma CORD_partialDensity (N : ℕ) :
    CircleSet.partialDensity {p | p.Prime} N =
      (#{p ∈ N.primesBelow | p ∈ CircleSet} : ℝ) / (Nat.primeCounting' N : ℝ) := by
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

theorem circleDensityTranslation : CircleDensityTranslation := by
  intro hC D
  unfold Set.HasDensity
  have hiff : ∀ p : ℕ, p.Prime → 5 < p → (p ∈ CircleSet ↔ cindex p = 1) := by
    intro p hp hB
    rw [(hC p hp (by omega) (by omega)).2.1]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  apply tendsto_iff_of_dist
  have hπ : Tendsto (fun N : ℕ => ((5 + 1 : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ))
      atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting') _
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hπ
  rw [CORD_partialDensity, Real.dist_eq, ← sub_div, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.primeCounting' N : ℝ) from Nat.cast_nonneg _)]
  have h1 := RankArtin.GDT_card_le (fun p => p ∈ CircleSet) (fun p => cindex p = 1) 5 N
    (fun p hp hB => (hiff p hp hB).1)
  have h2 := RankArtin.GDT_card_le (fun p => cindex p = 1) (fun p => p ∈ CircleSet) 5 N
    (fun p hp hB => (hiff p hp hB).2)
  have h1' : (#{p ∈ N.primesBelow | p ∈ CircleSet} : ℝ) ≤
      (#{p ∈ N.primesBelow | cindex p = 1} : ℝ) + ((5 + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (#{p ∈ N.primesBelow | cindex p = 1} : ℝ) ≤
      (#{p ∈ N.primesBelow | p ∈ CircleSet} : ℝ) + ((5 + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : |(#{p ∈ N.primesBelow | p ∈ CircleSet} : ℝ) -
      (#{p ∈ N.primesBelow | cindex p = 1} : ℝ)| ≤ ((5 + 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

end CircleArtin

#print axioms CircleArtin.cIndexLemmas
#print axioms CircleArtin.circleOrderBound
#print axioms CircleArtin.circleDensityTranslation
