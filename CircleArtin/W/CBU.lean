/-
CBU: `CircleArtin.circleBridgeUpper : CircleBridgeUpper`.

Let `q` be a prime and `K = CircleField q` (totally real, hence zero-free on `Re s > 1/2`).
A prime `p < N`, `p ∉ {2, 5, q}`, with `q ∣ cindex p` splits completely in `K`
(`CIndexLemmas` and `CircleSplitting`); `[K:ℚ] ≥ q (q - 1)` (`CircleDegreeLower`) and
`log |d_K| ≤ [K:ℚ] (m log q + log c)` (`CircleDiscBound`).  `SplitThetaUpperQ (1/2) θ` bounds
`θ_split(K, N)`; primes `p ≥ N^θ` have `log p ≥ θ log N`, and at most `N^θ` primes are below
`N^θ`.  The statement is the case `θ = 1/2`.

Adapted from `RankArtin/W/RBU.lean` (which follows `ArtinPrimitiveRoots/W/ABU.lean`,
Copyright 2026 Touko Ursin, released under the Apache License, Version 2.0; see the LICENSE file).
Changed 30 November 2026: Kummer field → `CircleField q`, the degree equality → the lower bound
`CircleDegreeLower`, `kummerDiscBound` → `CircleDiscBound` (exponent `m` in the arithmetic lemma),
`gindex S p` → `cindex p`, `ZeroFreeAll σ` → `TotallyRealZeroFree`, bad primes `2, 5, q`.
-/
import Mathlib
import CircleArtin.Interfaces

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

/-- The real-arithmetic core of the bridge (`RankArtin.RBU.arith` with the hypothesis
`D ≤ n (2 L + la)` generalized to `D ≤ n (m L + la)`). -/
lemma CBRIDGE_arith (A C A' C' la n T D L s N K sm c m : ℝ) (hA : A ≤ A') (hC : C ≤ C')
    (hC' : 0 ≤ C') (hc : 0 ≤ c) (hla : 0 ≤ la) (_hm : 0 ≤ m) (hn : 0 < n) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hDn : D ≤ n * (m * L + la)) (hU : n * T ≤ A * N + C * s * L ^ 2 * (D + n))
    (hK : K * L ≤ c * T + sm * L) (hsm : sm ≤ s) (hN : 0 ≤ N) :
    K * L ≤ c * A' * N / n + (1 + c * C' * (m + 1 + la)) * s * L ^ 3 := by
  have hX : 0 ≤ s * L ^ 2 := mul_nonneg hs (pow_nonneg (by linarith) 2)
  have h1 : n * (1 + la) * 1 ≤ n * (1 + la) * L :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hn.le (by linarith))
  have hDn' : D + n ≤ n * ((m + 1 + la) * L) := by nlinarith
  have h2 : C * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (D + n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) (by linarith)
  have h3 : C' * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (n * ((m + 1 + la) * L)) :=
    mul_le_mul_of_nonneg_left hDn' (mul_nonneg hC' hX)
  have h4 : A * N ≤ A' * N := mul_le_mul_of_nonneg_right hA hN
  have hU' : n * T ≤ A' * N + n * (C' * (m + 1 + la) * s * L ^ 3) := by
    have e1 : C * s * L ^ 2 * (D + n) = C * (s * L ^ 2) * (D + n) := by ring
    have e2 : C' * (s * L ^ 2) * (n * ((m + 1 + la) * L)) =
        n * (C' * (m + 1 + la) * s * L ^ 3) := by ring
    rw [e1] at hU
    linarith
  have hT : T ≤ A' * N / n + C' * (m + 1 + la) * s * L ^ 3 := by
    have e : n * (A' * N / n + C' * (m + 1 + la) * s * L ^ 3) =
        A' * N + n * (C' * (m + 1 + la) * s * L ^ 3) := by
      rw [mul_add, mul_div_assoc', mul_comm n (A' * N), mul_div_assoc, div_self hn.ne', mul_one]
    exact le_of_mul_le_mul_left (by rw [e]; exact hU') hn
  have hcT := mul_le_mul_of_nonneg_left hT hc
  have h5 : sm * L ≤ s * L := mul_le_mul_of_nonneg_right hsm (by linarith)
  have h6 : s * L ≤ s * L ^ 3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hs
  have e3 : c * A' * N / n = c * (A' * N / n) := by ring
  have e4 : (1 + c * C' * (m + 1 + la)) * s * L ^ 3 =
      s * L ^ 3 + c * (C' * (m + 1 + la) * s * L ^ 3) := by ring
  rw [e3, e4]
  linarith

/-- `circleCard p ≤ p + 1`, and `0 < circleCard p` for `p ≥ 2`. -/
lemma CBRIDGE_circleCard_bounds (p : ℕ) (hp : 2 ≤ p) : 0 < circleCard p ∧ circleCard p ≤ p + 1 := by
  unfold circleCard
  split_ifs <;> constructor <;> omega

/-- The bridge for a general exponent `θ > 0` of the error term. -/
theorem CBRIDGE_upper (θ : ℝ) (hθ : 0 < θ) (hTh : RankArtin.SplitThetaUpperQ (1 / 2) θ)
    (hZF : TotallyRealZeroFree) (hTR : CircleTotallyReal) (hSplit : CircleSplitting)
    (hDisc : CircleDiscBound) (hDeg : CircleDegreeLower) (hCI : CIndexLemmas) :
    ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
      (#{p ∈ N.primesBelow | q ∣ cindex p} : ℝ) * Real.log N ≤
        A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ θ * Real.log N ^ 3 := by
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨c, m, hcm⟩ := hDisc
  set c' : ℕ := max c 1 with hc'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hla0 : 0 ≤ Real.log (c' : ℝ) := Real.log_natCast_nonneg _
  refine ⟨θ⁻¹ * max A 0, 3 + (1 + θ⁻¹ * max C 0 * ((m : ℝ) + 1 + Real.log (c' : ℝ))),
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
  have : NumberField.IsTotallyReal (CircleField q) := hTR q hq.ne_zero
  -- degree
  have hdeg := hDeg q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hn0 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hnR : (q : ℝ) * ((q : ℝ) - 1) ≤ (Module.finrank ℚ (CircleField q) : ℝ) := by
    have h2 : (((q * (q - 1) : ℕ)) : ℝ) ≤ (Module.finrank ℚ (CircleField q) : ℝ) := by
      exact_mod_cast hdeg
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at h2
    exact h2
  have hn0' : (0 : ℝ) < (Module.finrank ℚ (CircleField q) : ℝ) := lt_of_lt_of_le hn0 hnR
  set F : Finset ℕ := {p ∈ N.primesBelow | q ∣ cindex p} with hF
  set G : Finset ℕ := F.filter (fun p => ¬ (p = 2 ∨ p = 5 ∨ p = q)) with hGdef
  have hFG : #F ≤ #G + 3 := by
    have h1 : #(F.filter (fun p => p = 2 ∨ p = 5 ∨ p = q)) + #G = #F := by
      rw [hGdef]
      convert Finset.card_filter_add_card_filter_not (s := F) (fun p => p = 2 ∨ p = 5 ∨ p = q)
    have h2 : #(F.filter (fun p => p = 2 ∨ p = 5 ∨ p = q)) ≤ 3 := by
      calc #(F.filter (fun p => p = 2 ∨ p = 5 ∨ p = q)) ≤ #({2, 5, q} : Finset ℕ) := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hp.2
        _ ≤ 3 := Finset.card_le_three
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ q ∣ circleCard p ∧
      SplitsCompletely (CircleField q) p := by
    intro p hp
    rw [hGdef, Finset.mem_filter, hF, Finset.mem_filter] at hp
    obtain ⟨⟨hpN, hqi⟩, hnb⟩ := hp
    have hp2 : p ≠ 2 := fun h => hnb (Or.inl h)
    have hp5 : p ≠ 5 := fun h => hnb (Or.inr (Or.inl h))
    have hpq : p ≠ q := fun h => hnb (Or.inr (Or.inr h))
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hcrit := ((hCI p hpp hp2 hp5).2.2 q).mp hqi
    refine ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hcrit.1, ?_⟩
    have hnd : ¬ p ∣ 10 * q := by
      intro h
      rcases hpp.dvd_mul.mp h with h1 | h1
      · have h10 : (10 : ℕ) = 2 * 5 := by norm_num
        rw [h10] at h1
        rcases hpp.dvd_mul.mp h1 with h2 | h2
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2)
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp h2)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
    exact (hSplit q p hq.ne_zero hpp hnd).mpr hcrit
  have hGbound : (#G : ℝ) * Real.log N ≤ θ⁻¹ * max A 0 * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      (1 + θ⁻¹ * max C 0 * ((m : ℝ) + 1 + Real.log (c' : ℝ))) * (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have hnum0 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) :=
      mul_nonneg (mul_nonneg hθi (le_max_right _ _)) hNpos.le
    by_cases hG0 : #G = 0
    · rw [hG0, Nat.cast_zero, zero_mul]
      have h1 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        div_nonneg hnum0 hn0.le
      have h2 : 0 ≤ 1 + θ⁻¹ * max C 0 * ((m : ℝ) + 1 + Real.log (c' : ℝ)) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have := mul_nonneg (mul_nonneg hθi (le_max_right C 0))
          (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1 + Real.log (c' : ℝ))
        linarith
      have h3 : 0 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
        mul_nonneg hspos.le (pow_nonneg (by linarith) 3)
      have h4 := mul_nonneg h2 h3
      rw [← mul_assoc] at h4
      linarith
    obtain ⟨p0, hp0⟩ := Finset.card_ne_zero.mp hG0
    have hqN : q ≤ N := by
      obtain ⟨hpp, hpN, hqd, -⟩ := hmemG p0 hp0
      obtain ⟨h1, h2⟩ := CBRIDGE_circleCard_bounds p0 hpp.two_le
      have := Nat.le_of_dvd h1 hqd
      omega
    have hsum1 : ∑ p ∈ G, Real.log p ≤ splitTheta (CircleField q) N := by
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
      split_ifs with h
      · have := mul_nonneg hθi (Real.log_natCast_nonneg p); linarith
      · have h0 : (N : ℝ) ^ θ ≤ p := not_lt.mp h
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
    have hdisc : Real.log ((NumberField.discr (CircleField q)).natAbs : ℝ) ≤
        (Module.finrank ℚ (CircleField q) : ℝ) *
          ((m : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
      have hd := hcm q hq
      have hd1 : (NumberField.discr (CircleField q)).natAbs ≤
          (c' * q ^ m) ^ Module.finrank ℚ (CircleField q) :=
        hd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left c 1)) _)
      have hpos : 0 < (NumberField.discr (CircleField q)).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have hd' : ((NumberField.discr (CircleField q)).natAbs : ℝ) ≤
          ((c' : ℝ) * (q : ℝ) ^ m) ^ Module.finrank ℚ (CircleField q) := by
        exact_mod_cast hd1
      have hqm : ((q : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      have hc0 : (c' : ℝ) ≠ 0 := by exact_mod_cast (by omega : c' ≠ 0)
      have h1 := Real.log_le_log (by exact_mod_cast hpos) hd'
      rw [Real.log_pow, Real.log_mul hc0 hqm, Real.log_pow] at h1
      have h2 : (Module.finrank ℚ (CircleField q) : ℝ) *
          (Real.log (c' : ℝ) + (m : ℝ) * Real.log q) ≤
          (Module.finrank ℚ (CircleField q) : ℝ) *
            ((m : ℝ) * Real.log N + Real.log (c' : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hn0'.le
        have := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg (α := ℝ) m)
        linarith
      exact h1.trans h2
    have hU1 := hU (CircleField q) (hZF (CircleField q)) N hN0
    have key := CBRIDGE_arith A C (max A 0) (max C 0) (Real.log (c' : ℝ))
      (Module.finrank ℚ (CircleField q) : ℝ) (splitTheta (CircleField q) N)
      (Real.log ((NumberField.discr (CircleField q)).natAbs : ℝ)) (Real.log N)
      ((N : ℝ) ^ θ) N (#G : ℝ) _ θ⁻¹ (m : ℝ)
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hθi hla0 (Nat.cast_nonneg m) hn0'
      hlogN hspos.le (Real.log_natCast_nonneg _) hdisc hU1
      (by have := mul_le_mul_of_nonneg_left hsum1 hθi; linarith) hsm hNpos.le
    have hdiv : θ⁻¹ * max A 0 * (N : ℝ) / (Module.finrank ℚ (CircleField q) : ℝ) ≤
        θ⁻¹ * max A 0 * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_le_div_of_nonneg_left hnum0 hn0 hnR
    linarith
  have hFR : (#F : ℝ) ≤ #G + 3 := by exact_mod_cast hFG
  have hL0 : (0 : ℝ) ≤ Real.log N := by linarith
  have hL3 : Real.log N ≤ (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : 1 * Real.log N ^ 3 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right hs1 (pow_nonneg hL0 3)
    linarith
  have h8 : (#F : ℝ) * Real.log N ≤ #G * Real.log N + 3 * Real.log N := by
    have := mul_le_mul_of_nonneg_right hFR hL0
    linarith
  have e : (3 + (1 + θ⁻¹ * max C 0 * ((m : ℝ) + 1 + Real.log (c' : ℝ)))) * (N : ℝ) ^ θ *
      Real.log N ^ 3 = 3 * ((N : ℝ) ^ θ * Real.log N ^ 3) +
        (1 + θ⁻¹ * max C 0 * ((m : ℝ) + 1 + Real.log (c' : ℝ))) * (N : ℝ) ^ θ *
          Real.log N ^ 3 := by ring
  rw [e]
  linarith

theorem circleBridgeUpper : CircleBridgeUpper := by
  intro hTh hZF hTR hSplit hDisc hDeg hCI
  exact CBRIDGE_upper (1 / 2) (by norm_num) hTh hZF hTR hSplit hDisc hDeg hCI

end

end CircleArtin

#print axioms CircleArtin.circleBridgeUpper
