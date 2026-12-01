/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
BU: `LucasArtin.torusBridgeUpper (P Q) (h : NonDeg P Q) : TorusBridgeUpper P Q`.

Port of `PiArtin/W/BU.lean` (the case `P = 2m`, `Q = m² + n²` an odd prime) to all `(P, Q)` with
`NonDeg P Q`.
Let `q` be a prime and `K = TorusField P Q q` (totally real, hence zero-free on `Re s > 1/2`).
A prime `p < N`, `p ∤ bad P Q`, `p ≠ q`, with `q ∣ tindex P Q p` splits completely in `K`
(`TIndexLemmas P Q` and `TorusSplitting P Q`); `q (q - 1) ≤ c₀ [K:ℚ]` (`TorusDegreeLower P Q`, with
its constant `c₀ > 0`) and `log |d_K| ≤ [K:ℚ] (e log q + log c)` (`TorusDiscBound P Q`, with its own
constants `c, e`).
`SplitThetaUpperQ (1/2) θ` bounds `θ_split(K, N)`; primes `p ≥ N^θ` have `log p ≥ θ log N`, and at
most `N^θ` primes are below `N^θ`.  The excluded primes are at most `ω(bad P Q) + 1` (uniformly in
`q`).  The statement is the case `θ = 1/2`.

Adapted from `PiArtin/W/BU.lean`, which is adapted from `CircleArtin/W/CBU.lean`, which is adapted
from `RankArtin/W/RBU.lean` (which follows
`ArtinPrimitiveRoots/W/ABU.lean`, Copyright 2026 Touko Ursin, released under the Apache License,
Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBU): Kummer field → `CircleField q`, the degree equality → the lower bound
`CircleDegreeLower`, `kummerDiscBound` → `CircleDiscBound` (exponent `m` in the arithmetic lemma),
`gindex S p` → `cindex p`, `ZeroFreeAll σ` → `TotallyRealZeroFree`, bad primes `2, 5, q`.
Changed 30 November 2026 (part PBRIDGE): parameters `(m n : ℤ)`; the excluded primes are the
divisors of `bad m n` and `q` (their number `≤ #(bad m n).primeFactors + 1` replaces `3`); the
exponent of the discriminant bound is called `ee`.  `CBRIDGE_arith` and
`CBRIDGE_circleCard_bounds` are imported unchanged.
Changed 1 December 2026 (part LBRIDGE): parameters `(P Q : ℤ)` with `NonDeg P Q`; the degree bound
is `q (q - 1) ≤ c₀ [K:ℚ]` (`TorusDegreeLower P Q`), so the constant `A` gets the factor `c₀`;
`circleCard p` → `tcard P Q p` (bounds `LBRIDGE_tcard_bounds`); `CBRIDGE_arith` is imported unchanged.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.BD
import CircleArtin.W.CBU

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

/-- The bridge for a general exponent `θ > 0` of the error term. -/
theorem LBRIDGE_upper (P Q : ℤ) (h : NonDeg P Q) (θ : ℝ) (hθ : 0 < θ)
    (hTh : RankArtin.SplitThetaUpperQ (1 / 2) θ)
    (hZF : CircleArtin.TotallyRealZeroFree) (hTR : TorusTotallyReal P Q)
    (hSplit : TorusSplitting P Q) (hDisc : TorusDiscBound P Q) (hDeg : TorusDegreeLower P Q)
    (hCI : TIndexLemmas P Q) :
    ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
      (#{p ∈ N.primesBelow | q ∣ tindex P Q p} : ℝ) * Real.log N ≤
        A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ θ * Real.log N ^ 3 := by
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨c, ee, hcm⟩ := hDisc
  obtain ⟨c0, hc0pos, hDeg⟩ := hDeg
  have hc0R : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc0pos
  have hb0 : bad P Q ≠ 0 := LBRIDGE_bad_ne_zero P Q h
  set B0 : ℕ := #(bad P Q).primeFactors + 1 with hB0
  set c' : ℕ := max c 1 with hc'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hla0 : 0 ≤ Real.log (c' : ℝ) := Real.log_natCast_nonneg _
  refine ⟨(c0 : ℝ) * (θ⁻¹ * max A 0), (B0 : ℝ) + (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ))),
    max N₀ 8, ?_⟩
  intro N hN q hq
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN8 : 8 ≤ N := le_of_max_le_right hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 1 ≤ Real.log N := by
    have h8 : Real.log 8 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN8)
    have h83 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hs1 : 1 ≤ (N : ℝ) ^ θ := Real.one_le_rpow hN1 hθ.le
  have hspos : 0 < (N : ℝ) ^ θ := Real.rpow_pos_of_pos hNpos θ
  have hθi : 0 ≤ θ⁻¹ := inv_nonneg.mpr hθ.le
  have : NumberField.IsTotallyReal (TorusField P Q q) := hTR q hq.ne_zero
  -- degree
  have hdeg := hDeg q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hn0 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hnR : (q : ℝ) * ((q : ℝ) - 1) ≤ (c0 : ℝ) * (Module.finrank ℚ (TorusField P Q q) : ℝ) := by
    have h2 : (((q * (q - 1) : ℕ)) : ℝ) ≤
        ((c0 * Module.finrank ℚ (TorusField P Q q) : ℕ) : ℝ) := by
      exact_mod_cast hdeg
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one, Nat.cast_mul] at h2
    exact h2
  have hn0' : (0 : ℝ) < (Module.finrank ℚ (TorusField P Q q) : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := TorusField P Q q))
  set F : Finset ℕ := {p ∈ N.primesBelow | q ∣ tindex P Q p} with hF
  set G : Finset ℕ := F.filter (fun p => ¬ (p ∣ bad P Q ∨ p = q)) with hGdef
  have hFG : #F ≤ #G + B0 := by
    have h1 : #(F.filter (fun p => p ∣ bad P Q ∨ p = q)) + #G = #F := by
      rw [hGdef]
      convert Finset.card_filter_add_card_filter_not (s := F) (fun p => p ∣ bad P Q ∨ p = q)
    have h2 : #(F.filter (fun p => p ∣ bad P Q ∨ p = q)) ≤ B0 := by
      calc #(F.filter (fun p => p ∣ bad P Q ∨ p = q))
          ≤ #(insert q (bad P Q).primeFactors) := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter, hF, Finset.mem_filter] at hp
            rw [Finset.mem_insert, Nat.mem_primeFactors]
            rcases hp.2 with hd | hd
            · exact Or.inr ⟨Nat.prime_of_mem_primesBelow hp.1.1, hd, hb0⟩
            · exact Or.inl hd
        _ ≤ B0 := Finset.card_insert_le _ _
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ q ∣ tcard P Q p ∧
      SplitsCompletely (TorusField P Q q) p := by
    intro p hp
    rw [hGdef, Finset.mem_filter, hF, Finset.mem_filter] at hp
    obtain ⟨⟨hpN, hqi⟩, hnb⟩ := hp
    have hpb : ¬ p ∣ bad P Q := fun hb => hnb (Or.inl hb)
    have hpq : p ≠ q := fun hb => hnb (Or.inr hb)
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hcrit := ((hCI p hpp hpb).2.2 q).mp hqi
    refine ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hcrit.1, ?_⟩
    have hnd : ¬ p ∣ bad P Q * q := by
      intro hb
      rcases hpp.dvd_mul.mp hb with h1 | h1
      · exact hpb h1
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
    exact (hSplit q p hq.ne_zero hpp hnd).mpr hcrit
  have hGbound : (#G : ℝ) * Real.log N ≤
      (c0 : ℝ) * (θ⁻¹ * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ))) * (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have hnum0 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) :=
      mul_nonneg (mul_nonneg hθi (le_max_right _ _)) hNpos.le
    have hnum0' : 0 ≤ (c0 : ℝ) * (θ⁻¹ * max A 0) * (N : ℝ) := by
      have := mul_nonneg hc0R.le hnum0
      rw [← mul_assoc, ← mul_assoc] at this
      rw [← mul_assoc]
      exact this
    by_cases hG0 : #G = 0
    · rw [hG0, Nat.cast_zero, zero_mul]
      have h1 : 0 ≤ (c0 : ℝ) * (θ⁻¹ * max A 0) * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        div_nonneg hnum0' hn0.le
      have h2 : 0 ≤ 1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ)) := by
        have hm0 : (0 : ℝ) ≤ (ee : ℝ) := Nat.cast_nonneg ee
        have := mul_nonneg (mul_nonneg hθi (le_max_right C 0))
          (by linarith : (0 : ℝ) ≤ (ee : ℝ) + 1 + Real.log (c' : ℝ))
        linarith
      have h3 : 0 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
        mul_nonneg hspos.le (pow_nonneg (by linarith) 3)
      have h4 := mul_nonneg h2 h3
      rw [← mul_assoc] at h4
      linarith
    obtain ⟨p0, hp0⟩ := Finset.card_ne_zero.mp hG0
    have hqN : q ≤ N := by
      obtain ⟨hpp, hpN, hqd, -⟩ := hmemG p0 hp0
      obtain ⟨h1, h2⟩ := LBRIDGE_tcard_bounds P Q p0 hpp.two_le
      have := Nat.le_of_dvd h1 hqd
      omega
    have hsum1 : ∑ p ∈ G, Real.log p ≤ splitTheta (TorusField P Q q) N := by
      unfold splitTheta
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpp, hpN, -, hsp⟩ := hmemG p hp
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_primesBelow.mpr ⟨hpN, hpp⟩, hsp⟩
      · intro p _ _; exact Real.log_natCast_nonneg p
    have hpt : ∀ p ∈ G, Real.log N ≤
        θ⁻¹ * Real.log p + (if (p : ℝ) < (N : ℝ) ^ θ then Real.log N else 0) := by
      intro p hp
      split_ifs with hlt
      · have := mul_nonneg hθi (Real.log_natCast_nonneg p); linarith
      · have h0 : (N : ℝ) ^ θ ≤ p := not_lt.mp hlt
        have h' : Real.log ((N : ℝ) ^ θ) ≤ Real.log p := Real.log_le_log hspos h0
        rw [Real.log_rpow hNpos] at h'
        have h'' := mul_le_mul_of_nonneg_left h' hθi
        rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul] at h''
        linarith
    have hsum2 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum2
    have hsm : (#(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ θ)) : ℝ) ≤ (N : ℝ) ^ θ := by
      have h1 : #(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ θ)) ≤ ⌊(N : ℝ) ^ θ⌋₊ := by
        calc #(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ θ))
            ≤ #(Finset.Ioc 0 ⌊(N : ℝ) ^ θ⌋₊) := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [Finset.mem_Ioc]
              exact ⟨(hmemG p hp.1).1.pos, Nat.le_floor hp.2.le⟩
          _ = ⌊(N : ℝ) ^ θ⌋₊ := by simp
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hspos.le)
    -- discriminant
    have hlogq : Real.log q ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqN)
    have hdisc : Real.log ((NumberField.discr (TorusField P Q q)).natAbs : ℝ) ≤
        (Module.finrank ℚ (TorusField P Q q) : ℝ) *
          ((ee : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
      have hd := hcm q hq
      have hd1 : (NumberField.discr (TorusField P Q q)).natAbs ≤
          (c' * q ^ ee) ^ Module.finrank ℚ (TorusField P Q q) :=
        hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left c 1)) _)
      have hpos : 0 < (NumberField.discr (TorusField P Q q)).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have hd' : ((NumberField.discr (TorusField P Q q)).natAbs : ℝ) ≤
          ((c' : ℝ) * (q : ℝ) ^ ee) ^ Module.finrank ℚ (TorusField P Q q) := by
        exact_mod_cast hd1
      have hqm : ((q : ℝ) ^ ee) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      have hc0 : (c' : ℝ) ≠ 0 := by exact_mod_cast (by omega : c' ≠ 0)
      have h1 := Real.log_le_log (by exact_mod_cast hpos) hd'
      rw [Real.log_pow, Real.log_mul hc0 hqm, Real.log_pow] at h1
      have h2 : (Module.finrank ℚ (TorusField P Q q) : ℝ) *
          (Real.log (c' : ℝ) + (ee : ℝ) * Real.log q) ≤
          (Module.finrank ℚ (TorusField P Q q) : ℝ) *
            ((ee : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hn0'.le
        have := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg (α := ℝ) ee)
        linarith
      exact h1.trans h2
    have hU1 := hU (TorusField P Q q) (hZF (TorusField P Q q)) N hN0
    have key := CircleArtin.CBRIDGE_arith A C (max A 0) (max C 0) (Real.log (c' : ℝ))
      (Module.finrank ℚ (TorusField P Q q) : ℝ) (splitTheta (TorusField P Q q) N)
      (Real.log ((NumberField.discr (TorusField P Q q)).natAbs : ℝ)) (Real.log N)
      ((N : ℝ) ^ θ) N (#G : ℝ) _ θ⁻¹ (ee : ℝ)
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hθi hla0 (Nat.cast_nonneg ee) hn0'
      hlogN hspos.le (Real.log_natCast_nonneg _) hdisc hU1
      (by have := mul_le_mul_of_nonneg_left hsum1 hθi; linarith) hsm hNpos.le
    have hdiv : θ⁻¹ * max A 0 * (N : ℝ) / (Module.finrank ℚ (TorusField P Q q) : ℝ) ≤
        (c0 : ℝ) * (θ⁻¹ * max A 0) * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [div_le_div_iff₀ hn0' hn0]
      have := mul_le_mul_of_nonneg_left hnR hnum0
      nlinarith [this]
    linarith
  have hFR : (#F : ℝ) ≤ #G + (B0 : ℝ) := by exact_mod_cast hFG
  have hL0 : (0 : ℝ) ≤ Real.log N := by linarith
  have hL3 : Real.log N ≤ (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : 1 * Real.log N ^ 3 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right hs1 (pow_nonneg hL0 3)
    linarith
  have h8 : (#F : ℝ) * Real.log N ≤ #G * Real.log N + (B0 : ℝ) * Real.log N := by
    have := mul_le_mul_of_nonneg_right hFR hL0
    linarith
  have h9 : (B0 : ℝ) * Real.log N ≤ (B0 : ℝ) * ((N : ℝ) ^ θ * Real.log N ^ 3) :=
    mul_le_mul_of_nonneg_left hL3 (Nat.cast_nonneg B0)
  have e : ((B0 : ℝ) + (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ)))) * (N : ℝ) ^ θ *
      Real.log N ^ 3 = (B0 : ℝ) * ((N : ℝ) ^ θ * Real.log N ^ 3) +
        (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ))) * (N : ℝ) ^ θ *
          Real.log N ^ 3 := by ring
  rw [e]
  linarith

theorem torusBridgeUpper (P Q : ℤ) (h : NonDeg P Q) : TorusBridgeUpper P Q := by
  intro hTh hZF hTR hSplit hDisc hDeg hCI
  exact LBRIDGE_upper P Q h (1 / 2) (by norm_num) hTh hZF hTR hSplit hDisc hDeg hCI

end

end LucasArtin

#print axioms LucasArtin.LBRIDGE_upper
#print axioms LucasArtin.torusBridgeUpper
