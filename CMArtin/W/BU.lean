/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CBU: the piece PairBridgeUpper (upper bound, uniform in the prime q, for the number
of pairs (p, ρ) with q ∣ idx F a p ρ), under two extra hypotheses: c ≠ 0 and IdxLemmas F a c (only
"idx F a p ρ ≠ 0 for p ∤ c" is used).

Let q be a prime, K = Kum F a q, m = [K : F], d = [F : ℚ], n = [K : ℚ] = d m, and
w p = #{ρ : 𝓞 F →+* ZMod p // q ∣ idx F a p ρ} ≤ d.  For p ∤ c q: m w p = #Hom(𝓞 K, ZMod p)
(HomCountKum), so m ∑_(p < N, p ∤ c q) w p log p ≤ homTheta K N, which HomThetaUpper bounds (K has
zero-free zeta by CentralConjZeroFree).  KumDiscBound and KumDegreeLower give the dependence on q.
Primes p < √N carry at most d √N pairs, the others have log p ≥ (1/2) log N; the primes p ∣ c q
carry at most d (ω(c) + 1) pairs.

Structure adapted from LucasArtin/W/BU.lean (LBRIDGE_upper), which is adapted from PiArtin/W/BU.lean,
CircleArtin/W/CBU.lean, RankArtin/W/RBU.lean and ArtinPrimitiveRoots/W/ABU.lean (Copyright 2026 Touko
Ursin, released under the Apache License, Version 2.0; see the LICENSE file).
Changed 1 December 2026 (part CBU): sets of split primes → sums of the weights w p ≤ d over pairs
(p, ρ); splitTheta → homTheta; TorusSplitting → HomCountKum (a count of ring homomorphisms, relative
degree m = [K : F]); the discriminant bound in the form log |d_K| ≤ C₁ [K:ℚ] log q; new arithmetic
lemma CBU_arith.
-/
import Mathlib
import CMArtin.Interfaces

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-- The real arithmetic of the bridge: from m T ≤ H ≤ A N + C s L² (D + n), n = d m,
D ≤ C₁ n L and Q ≤ c₂ m to T ≤ c₂ A' N / Q + C' d (C₁ + 1) s L³. -/
lemma CBU_arith (A C A' C' C1 d m n H D L s N T Q c2 : ℝ)
    (hA : A ≤ A') (hA' : 0 ≤ A') (hC : C ≤ C') (hC' : 0 ≤ C') (hd : 0 ≤ d)
    (hm : 0 < m) (hn : n = d * m) (hL : 1 ≤ L) (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hD0 : 0 ≤ D) (hD : D ≤ C1 * n * L)
    (hU : H ≤ A * N + C * s * L ^ 2 * (D + n)) (hT : m * T ≤ H)
    (hQ : 0 < Q) (hQm : Q ≤ c2 * m) :
    T ≤ c2 * A' * N / Q + C' * d * (C1 + 1) * s * L ^ 3 := by
  have hn0 : 0 ≤ n := by rw [hn]; exact mul_nonneg hd hm.le
  have hX : 0 ≤ s * L ^ 2 := mul_nonneg hs (pow_nonneg (by linarith) 2)
  have hDn : D + n ≤ (C1 + 1) * n * L := by
    have : n * 1 ≤ n * L := mul_le_mul_of_nonneg_left hL hn0
    nlinarith
  have h2 : C * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (D + n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) (by linarith)
  have h3 : C' * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * ((C1 + 1) * n * L) :=
    mul_le_mul_of_nonneg_left hDn (mul_nonneg hC' hX)
  have h4 : A * N ≤ A' * N := mul_le_mul_of_nonneg_right hA hN
  have hU' : m * T ≤ A' * N + m * (C' * d * (C1 + 1) * s * L ^ 3) := by
    have e1 : C * s * L ^ 2 * (D + n) = C * (s * L ^ 2) * (D + n) := by ring
    have e2 : C' * (s * L ^ 2) * ((C1 + 1) * n * L) = m * (C' * d * (C1 + 1) * s * L ^ 3) := by
      rw [hn]; ring
    rw [e1] at hU
    linarith
  have hT1 : T ≤ A' * N / m + C' * d * (C1 + 1) * s * L ^ 3 := by
    have e : m * (A' * N / m + C' * d * (C1 + 1) * s * L ^ 3) =
        A' * N + m * (C' * d * (C1 + 1) * s * L ^ 3) := by
      rw [mul_add, mul_div_assoc', mul_comm m (A' * N), mul_div_assoc, div_self hm.ne', mul_one]
    exact le_of_mul_le_mul_left (by rw [e]; exact hU') hm
  have hdiv : A' * N / m ≤ c2 * A' * N / Q := by
    rw [div_le_div_iff₀ hm hQ]
    have := mul_le_mul_of_nonneg_left hQm (mul_nonneg hA' hN)
    nlinarith [this]
  linarith

/-- The bridge, with the two facts about c it uses as hypotheses. -/
theorem CBU_upper (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hc : c ≠ 0)
    (hI : ∀ p : ℕ, p.Prime → ¬ p ∣ c → ∀ ρ : 𝓞 F →+* ZMod p, idx F a p ρ ≠ 0) :
    PairBridgeUpper F a c := by
  intro hTh hFin hCard hZF hConj hCount hDisc hDeg
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨C1, hDisc⟩ := hDisc
  obtain ⟨c2, hc2pos, hDeg⟩ := hDeg
  have hc2R : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hc2pos
  set d : ℕ := Module.finrank ℚ F with hd
  set B0 : ℕ := #c.primeFactors + 1 with hB0
  refine ⟨2 * ((c2 : ℝ) * max A 0),
    (d : ℝ) * B0 + ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1))), max N₀ 8, ?_⟩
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
  have hL0 : (0 : ℝ) ≤ Real.log N := by linarith
  have hs1 : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hspos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hQ0 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  -- degrees
  have hm0 : 0 < Module.finrank F (Kum F a q) := Module.finrank_pos
  have hmR : (0 : ℝ) < (Module.finrank F (Kum F a q) : ℝ) := by exact_mod_cast hm0
  have hQm : (q : ℝ) * ((q : ℝ) - 1) ≤ (c2 : ℝ) * (Module.finrank F (Kum F a q) : ℝ) := by
    have h2 : (((q * (q - 1) : ℕ)) : ℝ) ≤ ((c2 * Module.finrank F (Kum F a q) : ℕ) : ℝ) := by
      exact_mod_cast hDeg q hq
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one, Nat.cast_mul] at h2
    exact h2
  have hnd : (Module.finrank ℚ (Kum F a q) : ℝ) =
      (d : ℝ) * (Module.finrank F (Kum F a q) : ℝ) := by
    rw [hd, ← Nat.cast_mul, Module.finrank_mul_finrank]
  -- the weights
  set w : ℕ → ℕ := fun p => Nat.card {ρ : 𝓞 F →+* ZMod p // q ∣ idx F a p ρ} with hw
  have hpc : pairCount F a (fun _ i => q ∣ i) N = ∑ p ∈ N.primesBelow, w p := rfl
  have hwd : ∀ p : ℕ, p.Prime → w p ≤ d := by
    intro p hp
    have := hFin F p hp
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (hCard F p hp)
  set G : Finset ℕ := N.primesBelow.filter (fun p => ¬ (p ∣ c ∨ p = q)) with hGdef
  have hFG : ∑ p ∈ N.primesBelow, w p ≤ d * B0 + ∑ p ∈ G, w p := by
    have h1 : ∑ p ∈ N.primesBelow.filter (fun p => p ∣ c ∨ p = q), w p + ∑ p ∈ G, w p =
        ∑ p ∈ N.primesBelow, w p := by
      rw [hGdef]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have h2 : ∑ p ∈ N.primesBelow.filter (fun p => p ∣ c ∨ p = q), w p ≤ d * B0 := by
      calc ∑ p ∈ N.primesBelow.filter (fun p => p ∣ c ∨ p = q), w p
          ≤ ∑ _p ∈ N.primesBelow.filter (fun p => p ∣ c ∨ p = q), d :=
            Finset.sum_le_sum (fun p hp =>
              hwd p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1))
        _ = #(N.primesBelow.filter (fun p => p ∣ c ∨ p = q)) * d := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B0 * d := by
            apply Nat.mul_le_mul_right
            calc #(N.primesBelow.filter (fun p => p ∣ c ∨ p = q))
                ≤ #(insert q c.primeFactors) := by
                  apply Finset.card_le_card
                  intro p hp
                  rw [Finset.mem_filter] at hp
                  rw [Finset.mem_insert, Nat.mem_primeFactors]
                  rcases hp.2 with h | h
                  · exact Or.inr ⟨Nat.prime_of_mem_primesBelow hp.1, h, hc⟩
                  · exact Or.inl h
              _ ≤ B0 := Finset.card_insert_le _ _
        _ = d * B0 := Nat.mul_comm _ _
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ ¬ p ∣ c ∧
      Module.finrank F (Kum F a q) * w p = Nat.card (𝓞 (Kum F a q) →+* ZMod p) := by
    intro p hp
    rw [hGdef, Finset.mem_filter] at hp
    obtain ⟨hpN, hnb⟩ := hp
    have hpb : ¬ p ∣ c := fun hb => hnb (Or.inl hb)
    have hpq : p ≠ q := fun hb => hnb (Or.inr hb)
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hnd' : ¬ p ∣ c * q := by
      intro hb
      rcases hpp.dvd_mul.mp hb with h1 | h1
      · exact hpb h1
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
    exact ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hpb, (hCount q p hq.ne_zero hpp hnd').symm⟩
  have hGbound : (∑ p ∈ G, (w p : ℝ)) * Real.log N ≤
      2 * ((c2 : ℝ) * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1))) * (N : ℝ) ^ (1 / 2 : ℝ) *
        Real.log N ^ 3 := by
    have hR1 : 0 ≤ 2 * ((c2 : ℝ) * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hc2R.le (le_max_right _ _))) hNpos.le) hQ0.le
    have hR2 : 0 ≤ ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1))) := by
      have h1 : 0 ≤ max C 0 * d * (max C1 0 + 1) :=
        mul_nonneg (mul_nonneg (le_max_right _ _) hdR)
          (by have := le_max_right C1 0; linarith)
      linarith
    have hR3 : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 :=
      mul_nonneg hspos.le (pow_nonneg hL0 3)
    by_cases hG0 : ∀ p ∈ G, w p = 0
    · have h0 : ∑ p ∈ G, (w p : ℝ) = 0 :=
        Finset.sum_eq_zero (fun p hp => by rw [hG0 p hp, Nat.cast_zero])
      rw [h0, zero_mul]
      have h4 := mul_nonneg hR2 hR3
      rw [← mul_assoc] at h4
      linarith
    push Not at hG0
    obtain ⟨p0, hp0, hw0⟩ := hG0
    have hqN : q ≤ N := by
      obtain ⟨hpp, hpN, hpb, -⟩ := hmemG p0 hp0
      have hw0' : Nat.card {ρ : 𝓞 F →+* ZMod p0 // q ∣ idx F a p0 ρ} ≠ 0 := hw0
      obtain ⟨⟨ρ, hρ⟩⟩ := (Nat.card_ne_zero.mp hw0').1
      have h1 := hI p0 hpp hpb ρ
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h1) hρ
      have h3 : idx F a p0 ρ ≤ p0 - 1 := Nat.div_le_self _ _
      omega
    have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hlogq : Real.log q ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqN)
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ (Kum F a q) : ℝ) := Nat.cast_nonneg _
    have hD0 : 0 ≤ Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ) :=
      Real.log_natCast_nonneg _
    have hD : Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ) ≤
        max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log N := by
      have h1 := hDisc q hq
      have h2 : C1 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q ≤
          max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) hlogq0
      have h3 : max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q ≤
          max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log N :=
        mul_le_mul_of_nonneg_left hlogq (mul_nonneg (le_max_right _ _) hn0)
      linarith
    have hU1 := hU (Kum F a q) (hZF (Kum F a q) (hConj q hq.ne_zero)) N hN0
    have hsum1 : (Module.finrank F (Kum F a q) : ℝ) * ∑ p ∈ G, (w p : ℝ) * Real.log p ≤
        homTheta (Kum F a q) N := by
      rw [Finset.mul_sum]
      unfold homTheta
      calc ∑ p ∈ G, (Module.finrank F (Kum F a q) : ℝ) * ((w p : ℝ) * Real.log p)
          = ∑ p ∈ G, (Nat.card (𝓞 (Kum F a q) →+* ZMod p) : ℝ) * Real.log p := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [← (hmemG p hp).2.2.2, Nat.cast_mul, mul_assoc]
        _ ≤ ∑ p ∈ N.primesBelow, (Nat.card (𝓞 (Kum F a q) →+* ZMod p) : ℝ) * Real.log p := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro p _ _
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    have hpt : ∀ p ∈ G, (w p : ℝ) * Real.log N ≤
        2 * ((w p : ℝ) * Real.log p) +
          (if (p : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) then (d : ℝ) * Real.log N else 0) := by
      intro p hp
      have hwp0 : (0 : ℝ) ≤ (w p : ℝ) := Nat.cast_nonneg _
      have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      split_ifs with hlt
      · have h1 : (w p : ℝ) ≤ d := by exact_mod_cast hwd p (hmemG p hp).1
        have h2 := mul_le_mul_of_nonneg_right h1 hL0
        have h3 := mul_nonneg hwp0 hlp
        linarith
      · have h0 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ p := not_lt.mp hlt
        have h' : Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log p := Real.log_le_log hspos h0
        rw [Real.log_rpow hNpos] at h'
        have h'' : Real.log N ≤ 2 * Real.log p := by linarith
        have := mul_le_mul_of_nonneg_left h'' hwp0
        linarith
    have hsum2 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul] at hsum2
    have hsm : (#(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))) : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : #(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))) ≤
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
        calc #(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ)))
            ≤ #(Finset.Ioc 0 ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [Finset.mem_Ioc]
              exact ⟨(hmemG p hp.1).1.pos, Nat.le_floor hp.2.le⟩
          _ = ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by simp
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hspos.le)
    have key := CBU_arith A C (max A 0) (max C 0) (max C1 0) (d : ℝ)
      (Module.finrank F (Kum F a q) : ℝ) (Module.finrank ℚ (Kum F a q) : ℝ)
      (homTheta (Kum F a q) N) (Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ))
      (Real.log N) ((N : ℝ) ^ (1 / 2 : ℝ)) N (∑ p ∈ G, (w p : ℝ) * Real.log p)
      ((q : ℝ) * ((q : ℝ) - 1)) (c2 : ℝ)
      (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
      hdR hmR hnd hlogN hspos.le hNpos.le hD0 hD hU1 hsum1 hQ0 hQm
    have hdL : 0 ≤ (d : ℝ) * Real.log N := mul_nonneg hdR hL0
    have h5 : (#(G.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))) : ℝ) *
        ((d : ℝ) * Real.log N) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) * Real.log N) :=
      mul_le_mul_of_nonneg_right hsm hdL
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : (N : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) * Real.log N) ≤
        (d : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
      have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hdR hspos.le)
      linarith
    have e1 : 2 * ((c2 : ℝ) * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) =
        2 * ((c2 : ℝ) * max A 0 * N / ((q : ℝ) * ((q : ℝ) - 1))) := by ring
    have e2 : ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1))) * (N : ℝ) ^ (1 / 2 : ℝ) *
        Real.log N ^ 3 = (d : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 +
          2 * (max C 0 * d * (max C1 0 + 1) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) := by ring
    rw [e1, e2]
    linarith
  have hFR : ((pairCount F a (fun _ i => q ∣ i) N : ℕ) : ℝ) ≤
      (d : ℝ) * B0 + ∑ p ∈ G, (w p : ℝ) := by
    rw [hpc]
    exact_mod_cast hFG
  have hL3 : Real.log N ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : 1 * Real.log N ^ 3 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right hs1 (pow_nonneg hL0 3)
    linarith
  have h8 : (pairCount F a (fun _ i => q ∣ i) N : ℝ) * Real.log N ≤
      (d : ℝ) * B0 * Real.log N + (∑ p ∈ G, (w p : ℝ)) * Real.log N := by
    have := mul_le_mul_of_nonneg_right hFR hL0
    linarith
  have h9 : (d : ℝ) * B0 * Real.log N ≤
      (d : ℝ) * B0 * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) :=
    mul_le_mul_of_nonneg_left hL3 (mul_nonneg hdR (Nat.cast_nonneg B0))
  have e : ((d : ℝ) * B0 + ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1)))) *
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 =
      (d : ℝ) * B0 * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) +
        ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 + 1))) * (N : ℝ) ^ (1 / 2 : ℝ) *
          Real.log N ^ 3 := by ring
  rw [e]
  linarith

/-- The piece PairBridgeUpper, with two extra hypotheses: c ≠ 0 and IdxLemmas F a c
(both hold for c with Clears F a c and a ≠ 0; without them the statement is not provable from its
hypotheses: for c = 0 the hypothesis HomCountKum F a 0 is empty). -/
theorem pairBridgeUpper (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hc : c ≠ 0)
    (hI : IdxLemmas F a c) : PairBridgeUpper F a c := by
  refine CBU_upper F a c hc ?_
  intro p hp hpc ρ h0
  have h1 := (hI p hp hpc ρ).2.1
  rw [h0] at h1
  have h2 := Nat.eq_zero_of_zero_dvd h1
  have h3 := hp.two_le
  omega

end

end CMArtin

#print axioms CMArtin.CBU_arith
#print axioms CMArtin.CBU_upper
#print axioms CMArtin.pairBridgeUpper
