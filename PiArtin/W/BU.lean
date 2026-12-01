/-
BU: `PiArtin.circleBridgeUpper (m n) (h : Good m n) : CircleBridgeUpper m n`.

Port of `CircleArtin/W/CBU.lean` (the case `(m, n) = (2, 1)`) to `π = m + n i`.
Let `q` be a prime and `K = CircleField m n q` (totally real, hence zero-free on `Re s > 1/2`).
A prime `p < N`, `p ∤ bad m n`, `p ≠ q`, with `q ∣ cindex m n p` splits completely in `K`
(`CIndexLemmas m n` and `CircleSplitting m n`); `[K:ℚ] ≥ q (q - 1)` (`CircleDegreeLower m n`) and
`log |d_K| ≤ [K:ℚ] (e log q + log c)` (`CircleDiscBound m n`, with its own constants `c, e`).
`SplitThetaUpperQ (1/2) θ` bounds `θ_split(K, N)`; primes `p ≥ N^θ` have `log p ≥ θ log N`, and at
most `N^θ` primes are below `N^θ`.  The excluded primes are at most `ω(bad m n) + 1` (uniformly in
`q`).  The statement is the case `θ = 1/2`.

Adapted from `CircleArtin/W/CBU.lean`, which is adapted from `RankArtin/W/RBU.lean` (which follows
`ArtinPrimitiveRoots/W/ABU.lean`, Copyright 2026 Touko Ursin, released under the Apache License,
Version 2.0; see the LICENSE file).
Changed 30 November 2026 (CBU): Kummer field → `CircleField q`, the degree equality → the lower bound
`CircleDegreeLower`, `kummerDiscBound` → `CircleDiscBound` (exponent `m` in the arithmetic lemma),
`gindex S p` → `cindex p`, `ZeroFreeAll σ` → `TotallyRealZeroFree`, bad primes `2, 5, q`.
Changed 30 November 2026 (part PBRIDGE): parameters `(m n : ℤ)`; the excluded primes are the
divisors of `bad m n` and `q` (their number `≤ #(bad m n).primeFactors + 1` replaces `3`); the
exponent of the discriminant bound is called `ee`.  `CBRIDGE_arith` and
`CBRIDGE_circleCard_bounds` are imported unchanged.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.BD
import CircleArtin.W.CBU

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace PiArtin

noncomputable section
open scoped Classical

/-- The bridge for a general exponent `θ > 0` of the error term. -/
theorem PBRIDGE_upper (m n : ℤ) (h : Good m n) (θ : ℝ) (hθ : 0 < θ)
    (hTh : RankArtin.SplitThetaUpperQ (1 / 2) θ)
    (hZF : CircleArtin.TotallyRealZeroFree) (hTR : CircleTotallyReal m n)
    (hSplit : CircleSplitting m n) (hDisc : CircleDiscBound m n) (hDeg : CircleDegreeLower m n)
    (hCI : CIndexLemmas m n) :
    ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
      (#{p ∈ N.primesBelow | q ∣ cindex m n p} : ℝ) * Real.log N ≤
        A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ θ * Real.log N ^ 3 := by
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨c, ee, hcm⟩ := hDisc
  have hb0 : bad m n ≠ 0 := PBRIDGE_bad_ne_zero m n h
  set B0 : ℕ := #(bad m n).primeFactors + 1 with hB0
  set c' : ℕ := max c 1 with hc'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hla0 : 0 ≤ Real.log (c' : ℝ) := Real.log_natCast_nonneg _
  refine ⟨θ⁻¹ * max A 0, (B0 : ℝ) + (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ))),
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
  have : NumberField.IsTotallyReal (CircleField m n q) := hTR q hq.ne_zero
  -- degree
  have hdeg := hDeg q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hn0 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hnR : (q : ℝ) * ((q : ℝ) - 1) ≤ (Module.finrank ℚ (CircleField m n q) : ℝ) := by
    have h2 : (((q * (q - 1) : ℕ)) : ℝ) ≤ (Module.finrank ℚ (CircleField m n q) : ℝ) := by
      exact_mod_cast hdeg
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at h2
    exact h2
  have hn0' : (0 : ℝ) < (Module.finrank ℚ (CircleField m n q) : ℝ) := lt_of_lt_of_le hn0 hnR
  set F : Finset ℕ := {p ∈ N.primesBelow | q ∣ cindex m n p} with hF
  set G : Finset ℕ := F.filter (fun p => ¬ (p ∣ bad m n ∨ p = q)) with hGdef
  have hFG : #F ≤ #G + B0 := by
    have h1 : #(F.filter (fun p => p ∣ bad m n ∨ p = q)) + #G = #F := by
      rw [hGdef]
      convert Finset.card_filter_add_card_filter_not (s := F) (fun p => p ∣ bad m n ∨ p = q)
    have h2 : #(F.filter (fun p => p ∣ bad m n ∨ p = q)) ≤ B0 := by
      calc #(F.filter (fun p => p ∣ bad m n ∨ p = q))
          ≤ #(insert q (bad m n).primeFactors) := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter, hF, Finset.mem_filter] at hp
            rw [Finset.mem_insert, Nat.mem_primeFactors]
            rcases hp.2 with hd | hd
            · exact Or.inr ⟨Nat.prime_of_mem_primesBelow hp.1.1, hd, hb0⟩
            · exact Or.inl hd
        _ ≤ B0 := Finset.card_insert_le _ _
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ q ∣ CircleArtin.circleCard p ∧
      SplitsCompletely (CircleField m n q) p := by
    intro p hp
    rw [hGdef, Finset.mem_filter, hF, Finset.mem_filter] at hp
    obtain ⟨⟨hpN, hqi⟩, hnb⟩ := hp
    have hpb : ¬ p ∣ bad m n := fun hb => hnb (Or.inl hb)
    have hpq : p ≠ q := fun hb => hnb (Or.inr hb)
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hcrit := ((hCI p hpp hpb).2.2 q).mp hqi
    refine ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hcrit.1, ?_⟩
    have hnd : ¬ p ∣ bad m n * q := by
      intro hb
      rcases hpp.dvd_mul.mp hb with h1 | h1
      · exact hpb h1
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
    exact (hSplit q p hq.ne_zero hpp hnd).mpr hcrit
  have hGbound : (#G : ℝ) * Real.log N ≤ θ⁻¹ * max A 0 * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      (1 + θ⁻¹ * max C 0 * ((ee : ℝ) + 1 + Real.log (c' : ℝ))) * (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have hnum0 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) :=
      mul_nonneg (mul_nonneg hθi (le_max_right _ _)) hNpos.le
    by_cases hG0 : #G = 0
    · rw [hG0, Nat.cast_zero, zero_mul]
      have h1 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        div_nonneg hnum0 hn0.le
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
      obtain ⟨h1, h2⟩ := CircleArtin.CBRIDGE_circleCard_bounds p0 hpp.two_le
      have := Nat.le_of_dvd h1 hqd
      omega
    have hsum1 : ∑ p ∈ G, Real.log p ≤ splitTheta (CircleField m n q) N := by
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
    have hdisc : Real.log ((NumberField.discr (CircleField m n q)).natAbs : ℝ) ≤
        (Module.finrank ℚ (CircleField m n q) : ℝ) *
          ((ee : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
      have hd := hcm q hq
      have hd1 : (NumberField.discr (CircleField m n q)).natAbs ≤
          (c' * q ^ ee) ^ Module.finrank ℚ (CircleField m n q) :=
        hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left c 1)) _)
      have hpos : 0 < (NumberField.discr (CircleField m n q)).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have hd' : ((NumberField.discr (CircleField m n q)).natAbs : ℝ) ≤
          ((c' : ℝ) * (q : ℝ) ^ ee) ^ Module.finrank ℚ (CircleField m n q) := by
        exact_mod_cast hd1
      have hqm : ((q : ℝ) ^ ee) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      have hc0 : (c' : ℝ) ≠ 0 := by exact_mod_cast (by omega : c' ≠ 0)
      have h1 := Real.log_le_log (by exact_mod_cast hpos) hd'
      rw [Real.log_pow, Real.log_mul hc0 hqm, Real.log_pow] at h1
      have h2 : (Module.finrank ℚ (CircleField m n q) : ℝ) *
          (Real.log (c' : ℝ) + (ee : ℝ) * Real.log q) ≤
          (Module.finrank ℚ (CircleField m n q) : ℝ) *
            ((ee : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hn0'.le
        have := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg (α := ℝ) ee)
        linarith
      exact h1.trans h2
    have hU1 := hU (CircleField m n q) (hZF (CircleField m n q)) N hN0
    have key := CircleArtin.CBRIDGE_arith A C (max A 0) (max C 0) (Real.log (c' : ℝ))
      (Module.finrank ℚ (CircleField m n q) : ℝ) (splitTheta (CircleField m n q) N)
      (Real.log ((NumberField.discr (CircleField m n q)).natAbs : ℝ)) (Real.log N)
      ((N : ℝ) ^ θ) N (#G : ℝ) _ θ⁻¹ (ee : ℝ)
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hθi hla0 (Nat.cast_nonneg ee) hn0'
      hlogN hspos.le (Real.log_natCast_nonneg _) hdisc hU1
      (by have := mul_le_mul_of_nonneg_left hsum1 hθi; linarith) hsm hNpos.le
    have hdiv : θ⁻¹ * max A 0 * (N : ℝ) / (Module.finrank ℚ (CircleField m n q) : ℝ) ≤
        θ⁻¹ * max A 0 * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_le_div_of_nonneg_left hnum0 hn0 hnR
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

theorem circleBridgeUpper (m n : ℤ) (h : Good m n) : CircleBridgeUpper m n := by
  intro hTh hZF hTR hSplit hDisc hDeg hCI
  exact PBRIDGE_upper m n h (1 / 2) (by norm_num) hTh hZF hTR hSplit hDisc hDeg hCI

end

end PiArtin

#print axioms PiArtin.circleBridgeUpper
