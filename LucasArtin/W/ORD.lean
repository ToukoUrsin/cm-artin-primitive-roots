/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the counting argument of Artin.orderBound
(ArtinPrimitiveRoots/W/ORD.lean) was adapted from (ZMod p)ˣ to the rotation rot p of the circle.
Changed 30 November 2026 (part PSPLIT): port of CircleArtin/W/CORD.lean to the parameters (m, n).
Changed 1 December 2026 (part LSPLIT): port of circleOrderBound of PiArtin/W/ORD.lean to the
parameters (P, Q): the integers b_j are replaced by the Lucas numbers U_j, the constant ℓ by
|P| + |Q| + 1.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.ORDA
import LucasArtin.W.ORDB
import LucasArtin.W.TIDX

open Filter Finset
open scoped Topology

namespace LucasArtin

open scoped Classical

theorem torusOrderBound (P Q : ℤ) (h : NonDeg P Q) : TorusOrderBound P Q := by
  refine ⟨((P.natAbs + Q.natAbs + 1 : ℕ) : ℝ), fun z N => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = P.natAbs + Q.natAbs + 1 := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.Icc 1 z).biUnion
      (fun j => (lucasU P Q j).natAbs.primeFactors) := ⟨_, rfl⟩
  have hTcard : T.card ≤ L * (z * z) := by
    rw [hT]
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.Icc 1 z, ((lucasU P Q j).natAbs.primeFactors).card
        ≤ ∑ j ∈ Finset.Icc 1 z, L * z := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          rw [hL]
          exact (LSPLIT_U_card h j hj.1).trans (Nat.mul_le_mul_left _ hj.2)
      _ = L * (z * z) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  have hsub : #{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * tindex P Q p} ≤
      T.card := by
    refine card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp
    obtain ⟨hpN, hbp, hle⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpN
    have hpb : ¬ p ∣ bad P Q := LSPLIT_not_dvd_bad_of_lt h hbp
    obtain ⟨hmul, -, -⟩ := tIndexLemmas P Q h p hpp hpb
    have hn := LSPLIT_tcard_pos P Q hpp
    have hipos : 0 < tindex P Q p := by
      rcases Nat.eq_zero_or_pos (tindex P Q p) with h0 | h0
      · rw [h0, mul_zero] at hmul; omega
      · exact h0
    have hopos : 0 < orderOf (rot P Q p) := by
      rcases Nat.eq_zero_or_pos (orderOf (rot P Q p)) with h0 | h0
      · rw [h0, zero_mul] at hmul; omega
      · exact h0
    have hoz : orderOf (rot P Q p) ≤ z :=
      Nat.le_of_mul_le_mul_right (hmul.le.trans hle) hipos
    have hd := LSPLIT_dvd_U hpp hpb _ (pow_orderOf_eq_one (rot P Q p))
    rw [hT, Finset.mem_biUnion]
    exact ⟨orderOf (rot P Q p), Finset.mem_Icc.2 ⟨hopos, hoz⟩,
      Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hd,
        Int.natAbs_ne_zero.2 (lucasU_ne_zero P Q h hopos.ne')⟩⟩
  have h1 : (#{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * tindex P Q p} : ℝ) ≤
      ((L * (z * z) : ℕ) : ℝ) := by exact_mod_cast hsub.trans hTcard
  push_cast at h1
  rw [Real.rpow_two]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

end LucasArtin

#print axioms LucasArtin.torusOrderBound
