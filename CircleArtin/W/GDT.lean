/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the proof of `RankArtin.genDensityTranslation`
(RankArtin/W/GDT.lean) was adapted from `(ZMod p)ˣ` to the rotation `rot p` of the circle
(`CircleArtin/W/CORD.lean`).
Changed 30 November 2026 (part GBRIDGE): `circleDensityTranslation` adapted from `CircleSet` to
`GaussSet`; new: the comparison of `orderOf (rot p)` with the order of `(3 + 4ι)/5` in `ZMod p`.
-/
/-
GDT: `CircleArtin.gaussSetTranslation : GaussSetTranslation`.

For a prime `p ∉ {2, 5}` and `ι ∈ 𝔽_p` with `ι² = -1`: `rot p ^ m = 1 ↔ ((3 + 4ι)/5)^m = 1` for
all `m` (`CROOTS_rot_pow_eq_one_iff` with `L = ZMod p`), so the two orders agree.  Hence
`p ∈ GaussSet ↔ p % 4 = 1 ∧ cindex p = 1`, and the two counting functions differ by at most `6`.
-/
import Mathlib
import CircleArtin.InterfacesG
import CircleArtin.W.CORDA
import CircleArtin.W.CROOTSA
import RankArtin.W.GDT

open Filter Finset
open scoped Topology

namespace CircleArtin

open scoped Classical

/-- `rot p` and `(3 + 4ι)/5` have the same order. -/
theorem GBRIDGE_orderOf_eq {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) (ι : ZMod p)
    (hι : ι ^ 2 = -1) : orderOf (rot p) = orderOf ((3 + 4 * ι) * (5 : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  have h5' : (5 : ZMod p) ≠ 0 := CORD_five_ne_zero hp h5
  have h2' : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
    exact_mod_cast h
  have e5 : (5 : ZMod p) * 5⁻¹ = 1 := mul_inv_cancel₀ h5'
  have hmul : (algebraMap (ZMod p) (ZMod p) (3 * 5⁻¹) +
      ι * algebraMap (ZMod p) (ZMod p) (4 * 5⁻¹)) *
      (algebraMap (ZMod p) (ZMod p) (3 * 5⁻¹) - ι * algebraMap (ZMod p) (ZMod p) (4 * 5⁻¹)) = 1 := by
    change (3 * (5 : ZMod p)⁻¹ + ι * (4 * 5⁻¹)) * (3 * 5⁻¹ - ι * (4 * 5⁻¹)) = 1
    linear_combination (-16 * (5 : ZMod p)⁻¹ ^ 2) * hι + (5 * (5 : ZMod p)⁻¹ + 1) * e5
  have e : algebraMap (ZMod p) (ZMod p) (3 * 5⁻¹) + ι * algebraMap (ZMod p) (ZMod p) (4 * 5⁻¹) =
      (3 + 4 * ι) * (5 : ZMod p)⁻¹ := by
    change 3 * (5 : ZMod p)⁻¹ + ι * (4 * 5⁻¹) = (3 + 4 * ι) * (5 : ZMod p)⁻¹
    ring
  rw [orderOf_eq_orderOf_iff]
  intro m
  rw [CROOTS_rot_pow_eq_one_iff h2' ι hι hmul m, e]

/-- For primes `p ∉ {2, 5}`: `(3 + 4ι)/5` is a primitive root modulo `p` iff `p ≡ 1 mod 4` and
`P` generates the circle group. -/
theorem GBRIDGE_mem_gaussSet_iff (hC : CIndexLemmas) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h5 : p ≠ 5) : p ∈ GaussSet ↔ p % 4 = 1 ∧ cindex p = 1 := by
  have := Fact.mk hp
  have hC2 := (hC p hp h2 h5).2.1
  constructor
  · rintro ⟨-, ι, hι, hord⟩
    have h4 : p % 4 = 1 := by
      have h3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 ⟨ι, by rw [← hι, pow_two]⟩
      rcases hp.eq_two_or_odd with h | h <;> omega
    refine ⟨h4, hC2.2 ?_⟩
    rw [GBRIDGE_orderOf_eq h2 h5 ι hι, hord]
    simp [circleCard, h4]
  · rintro ⟨h4, h1⟩
    obtain ⟨ι, hι⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
    have hι' : ι ^ 2 = -1 := by rw [pow_two, ← hι]
    refine ⟨hp, ι, hι', ?_⟩
    rw [← GBRIDGE_orderOf_eq h2 h5 ι hι', hC2.1 h1]
    simp [circleCard, h4]

lemma GBRIDGE_partialDensity (N : ℕ) :
    GaussSet.partialDensity {p | p.Prime} N =
      (#{p ∈ N.primesBelow | p ∈ GaussSet} : ℝ) / (Nat.primeCounting' N : ℝ) := by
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

theorem gaussSetTranslation : GaussSetTranslation := by
  intro hC D
  unfold Set.HasDensity
  have hiff : ∀ p : ℕ, p.Prime → 5 < p → (p ∈ GaussSet ↔ p % 4 = 1 ∧ cindex p = 1) := by
    intro p hp hB
    exact GBRIDGE_mem_gaussSet_iff hC hp (by omega) (by omega)
  apply tendsto_iff_of_dist
  have hπ : Tendsto (fun N : ℕ => ((5 + 1 : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ))
      atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting') _
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hπ
  rw [GBRIDGE_partialDensity, Real.dist_eq, ← sub_div, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.primeCounting' N : ℝ) from Nat.cast_nonneg _)]
  have h1 := RankArtin.GDT_card_le (fun p => p ∈ GaussSet) (fun p => p % 4 = 1 ∧ cindex p = 1) 5 N
    (fun p hp hB => (hiff p hp hB).1)
  have h2 := RankArtin.GDT_card_le (fun p => p % 4 = 1 ∧ cindex p = 1) (fun p => p ∈ GaussSet) 5 N
    (fun p hp hB => (hiff p hp hB).2)
  have h1' : (#{p ∈ N.primesBelow | p ∈ GaussSet} : ℝ) ≤
      (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} : ℝ) + ((5 + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} : ℝ) ≤
      (#{p ∈ N.primesBelow | p ∈ GaussSet} : ℝ) + ((5 + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : |(#{p ∈ N.primesBelow | p ∈ GaussSet} : ℝ) -
      (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} : ℝ)| ≤ ((5 + 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

end CircleArtin

#print axioms CircleArtin.gaussSetTranslation
