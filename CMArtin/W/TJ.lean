/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TJ: the piece InertBridgeUpper (upper bound, uniform in the prime q, for
the number of pairs (p, ρ0), ρ0 a prime of degree one of F0 not split in F, with q ∣ tidx F0 F a p ρ0).
No extra hypotheses.

Let q be a prime, M = MKum F0 F a q, K = Kum F a q, m = [M : F0] = [K : F] (MKumFacts),
d = [F0 : ℚ], e = [F : F0], n = [M : ℚ] = d m, [K : ℚ] = d e m, and
w p = #{ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt ∧ q ∣ tidx} ≤ d.  For p > B, p ≠ q:
m w p ≤ #Hom(𝓞 M, ZMod p) (HomCountM), so m ∑_(B < p < N, p ≠ q) w p log p ≤ homTheta M N, which
HomThetaUpper bounds (M has zero-free zeta by CentralConjZeroFree and MKumFacts).
log |d_M| ≤ log |d_K| ≤ C₁ [K:ℚ] log q = C₁ e n log q (MKumFacts, KumDiscBound) and KumDegreeLower
give the dependence on q.  q ≤ N if some pair with p > B is counted, as q ∣ tidx ∣ p + 1 (InertLemmas).
Primes p < √N carry at most d √N pairs, the others have log p ≥ (1/2) log N; the primes p ≤ B or
p = q carry at most d (B + 2) pairs.

Structure adapted from CMArtin/W/BU.lean (CBU_upper; Copyright 2026 Touko Ursin, released under the
Apache License, Version 2.0; see the LICENSE file), which is adapted from LucasArtin/W/BU.lean,
PiArtin/W/BU.lean, CircleArtin/W/CBU.lean, RankArtin/W/RBU.lean and ArtinPrimitiveRoots/W/ABU.lean.
Changed 1 December 2026 (part TJ): pairs (p, ρ) of F → inert pairs (p, ρ0) of F0; the field
Kum F a q → its real subfield MKum F0 F a q; HomCountKum (equality) → HomCountM (inequality, the
split summand dropped); exceptional primes p ∣ c q → p ≤ B or p = q; the discriminant of M bounded
by that of K; CBU_arith reused unchanged.
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.InterfacesT
import CMArtin.W.BU

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-- The piece InertBridgeUpper. -/
theorem inertBridgeUpper (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (B : ℕ) : InertBridgeUpper F0 F a B := by
  intro hTh hFin hCard hZF hMK hCount hDisc hDeg hIL
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨C1, hDisc⟩ := hDisc
  obtain ⟨c2, hc2pos, hDeg⟩ := hDeg
  have hc2R : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hc2pos
  set d : ℕ := Module.finrank ℚ F0 with hd
  set e : ℕ := Module.finrank F0 F with he
  set B0 : ℕ := B + 2 with hB0
  have heR : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hC1e : 0 ≤ max C1 0 * (e : ℝ) := mul_nonneg (le_max_right _ _) heR
  refine ⟨2 * ((c2 : ℝ) * max A 0),
    (d : ℝ) * B0 + ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1))), max N₀ 8, ?_⟩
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
  -- the field M and its degrees
  obtain ⟨-, hMdeg, hMconj, hMdisc⟩ := hMK q hq.ne_zero
  have hm0 : 0 < Module.finrank F0 (MKum F0 F a q) := Module.finrank_pos
  have hmR : (0 : ℝ) < (Module.finrank F0 (MKum F0 F a q) : ℝ) := by exact_mod_cast hm0
  have hQm : (q : ℝ) * ((q : ℝ) - 1) ≤
      (c2 : ℝ) * (Module.finrank F0 (MKum F0 F a q) : ℝ) := by
    have h2 : (((q * (q - 1) : ℕ)) : ℝ) ≤ ((c2 * Module.finrank F (Kum F a q) : ℕ) : ℝ) := by
      exact_mod_cast hDeg q hq
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one, Nat.cast_mul, ← hMdeg] at h2
    exact h2
  have hnd : (Module.finrank ℚ (MKum F0 F a q) : ℝ) =
      (d : ℝ) * (Module.finrank F0 (MKum F0 F a q) : ℝ) := by
    rw [hd, ← Nat.cast_mul, Module.finrank_mul_finrank]
  have hnK : (Module.finrank ℚ (Kum F a q) : ℝ) =
      (e : ℝ) * (Module.finrank ℚ (MKum F0 F a q) : ℝ) := by
    have h1 : Module.finrank ℚ F * Module.finrank F (Kum F a q) =
        Module.finrank ℚ (Kum F a q) := Module.finrank_mul_finrank ℚ F (Kum F a q)
    have h2 : Module.finrank ℚ F0 * Module.finrank F0 F = Module.finrank ℚ F :=
      Module.finrank_mul_finrank ℚ F0 F
    have h3 : Module.finrank ℚ F0 * Module.finrank F0 (MKum F0 F a q) =
        Module.finrank ℚ (MKum F0 F a q) := Module.finrank_mul_finrank ℚ F0 (MKum F0 F a q)
    rw [← h1, ← h2, ← h3, hMdeg, ← he, ← hd]
    push_cast
    ring
  -- the weights
  set w : ℕ → ℕ := fun p =>
    Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0 ∧ q ∣ tidx F0 F a p ρ0} with hw
  have hpc : inertCount F0 F a (fun _ i => q ∣ i) N = ∑ p ∈ N.primesBelow, w p := rfl
  have hwd : ∀ p : ℕ, p.Prime → w p ≤ d := by
    intro p hp
    have := hFin F0 p hp
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (hCard F0 p hp)
  set G : Finset ℕ := N.primesBelow.filter (fun p => ¬ (p ≤ B ∨ p = q)) with hGdef
  have hFG : ∑ p ∈ N.primesBelow, w p ≤ d * B0 + ∑ p ∈ G, w p := by
    have h1 : ∑ p ∈ N.primesBelow.filter (fun p => p ≤ B ∨ p = q), w p + ∑ p ∈ G, w p =
        ∑ p ∈ N.primesBelow, w p := by
      rw [hGdef]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have h2 : ∑ p ∈ N.primesBelow.filter (fun p => p ≤ B ∨ p = q), w p ≤ d * B0 := by
      calc ∑ p ∈ N.primesBelow.filter (fun p => p ≤ B ∨ p = q), w p
          ≤ ∑ _p ∈ N.primesBelow.filter (fun p => p ≤ B ∨ p = q), d :=
            Finset.sum_le_sum (fun p hp =>
              hwd p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1))
        _ = #(N.primesBelow.filter (fun p => p ≤ B ∨ p = q)) * d := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B0 * d := by
            apply Nat.mul_le_mul_right
            calc #(N.primesBelow.filter (fun p => p ≤ B ∨ p = q))
                ≤ #(insert q (Finset.range (B + 1))) := by
                  apply Finset.card_le_card
                  intro p hp
                  rw [Finset.mem_filter] at hp
                  rw [Finset.mem_insert, Finset.mem_range]
                  rcases hp.2 with h | h
                  · exact Or.inr (by omega)
                  · exact Or.inl h
              _ ≤ #(Finset.range (B + 1)) + 1 := Finset.card_insert_le _ _
              _ = B0 := by rw [Finset.card_range]
        _ = d * B0 := Nat.mul_comm _ _
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ B < p ∧
      Module.finrank F0 (MKum F0 F a q) * w p ≤ Nat.card (𝓞 (MKum F0 F a q) →+* ZMod p) := by
    intro p hp
    rw [hGdef, Finset.mem_filter] at hp
    obtain ⟨hpN, hnb⟩ := hp
    have hpb : B < p := by
      by_contra hb
      exact hnb (Or.inl (by omega))
    have hpq : p ≠ q := fun hb => hnb (Or.inr hb)
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hnd' : ¬ p ∣ q := fun h1 => hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
    refine ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hpb, ?_⟩
    rw [hCount q p hq.ne_zero hpp hpb hnd']
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hGbound : (∑ p ∈ G, (w p : ℝ)) * Real.log N ≤
      2 * ((c2 : ℝ) * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1))) * (N : ℝ) ^ (1 / 2 : ℝ) *
        Real.log N ^ 3 := by
    have hR1 : 0 ≤ 2 * ((c2 : ℝ) * max A 0) * N / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hc2R.le (le_max_right _ _))) hNpos.le) hQ0.le
    have hR2 : 0 ≤ ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1))) := by
      have h1 : 0 ≤ max C 0 * d * (max C1 0 * (e : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (le_max_right _ _) hdR) (by linarith)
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
      have hw0' : Nat.card {ρ0 : 𝓞 F0 →+* ZMod p0 //
          ¬ SplitsAt F0 F p0 ρ0 ∧ q ∣ tidx F0 F a p0 ρ0} ≠ 0 := hw0
      obtain ⟨⟨ρ0, hns, hρ⟩⟩ := (Nat.card_ne_zero.mp hw0').1
      have h1 : tidx F0 F a p0 ρ0 ∣ p0 + 1 := (hIL p0 hpp hpb ρ0 hns).2.2.2.1
      have h2 := Nat.le_of_dvd (Nat.succ_pos p0) (hρ.trans h1)
      omega
    have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hlogq : Real.log q ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqN)
    have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ (MKum F0 F a q) : ℝ) := Nat.cast_nonneg _
    have hnK0 : (0 : ℝ) ≤ (Module.finrank ℚ (Kum F a q) : ℝ) := Nat.cast_nonneg _
    have hD0 : 0 ≤ Real.log ((NumberField.discr (MKum F0 F a q)).natAbs : ℝ) :=
      Real.log_natCast_nonneg _
    have hD : Real.log ((NumberField.discr (MKum F0 F a q)).natAbs : ℝ) ≤
        max C1 0 * (e : ℝ) * (Module.finrank ℚ (MKum F0 F a q) : ℝ) * Real.log N := by
      have hpos : 0 < (NumberField.discr (MKum F0 F a q)).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have h0 : Real.log ((NumberField.discr (MKum F0 F a q)).natAbs : ℝ) ≤
          Real.log ((NumberField.discr (Kum F a q)).natAbs : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hMdisc)
      have h1 := hDisc q hq
      have h2 : C1 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q ≤
          max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hnK0) hlogq0
      have h3 : max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log q ≤
          max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log N :=
        mul_le_mul_of_nonneg_left hlogq (mul_nonneg (le_max_right _ _) hnK0)
      have e4 : max C1 0 * (Module.finrank ℚ (Kum F a q) : ℝ) * Real.log N =
          max C1 0 * (e : ℝ) * (Module.finrank ℚ (MKum F0 F a q) : ℝ) * Real.log N := by
        rw [hnK]; ring
      linarith
    have hU1 := hU (MKum F0 F a q) (hZF (MKum F0 F a q) hMconj) N hN0
    have hsum1 : (Module.finrank F0 (MKum F0 F a q) : ℝ) * ∑ p ∈ G, (w p : ℝ) * Real.log p ≤
        homTheta (MKum F0 F a q) N := by
      rw [Finset.mul_sum]
      unfold homTheta
      calc ∑ p ∈ G, (Module.finrank F0 (MKum F0 F a q) : ℝ) * ((w p : ℝ) * Real.log p)
          ≤ ∑ p ∈ G, (Nat.card (𝓞 (MKum F0 F a q) →+* ZMod p) : ℝ) * Real.log p := by
            apply Finset.sum_le_sum
            intro p hp
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
            exact_mod_cast (hmemG p hp).2.2.2
        _ ≤ ∑ p ∈ N.primesBelow,
              (Nat.card (𝓞 (MKum F0 F a q) →+* ZMod p) : ℝ) * Real.log p := by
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
    have key := CBU_arith A C (max A 0) (max C 0) (max C1 0 * (e : ℝ)) (d : ℝ)
      (Module.finrank F0 (MKum F0 F a q) : ℝ) (Module.finrank ℚ (MKum F0 F a q) : ℝ)
      (homTheta (MKum F0 F a q) N)
      (Real.log ((NumberField.discr (MKum F0 F a q)).natAbs : ℝ))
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
    have e2 : ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1))) *
        (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 =
          (d : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 +
          2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) *
            Real.log N ^ 3) := by ring
    rw [e1, e2]
    linarith
  have hFR : ((inertCount F0 F a (fun _ i => q ∣ i) N : ℕ) : ℝ) ≤
      (d : ℝ) * B0 + ∑ p ∈ G, (w p : ℝ) := by
    rw [hpc]
    exact_mod_cast hFG
  have hL3 : Real.log N ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : 1 * Real.log N ^ 3 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right hs1 (pow_nonneg hL0 3)
    linarith
  have h8 : (inertCount F0 F a (fun _ i => q ∣ i) N : ℝ) * Real.log N ≤
      (d : ℝ) * B0 * Real.log N + (∑ p ∈ G, (w p : ℝ)) * Real.log N := by
    have := mul_le_mul_of_nonneg_right hFR hL0
    linarith
  have h9 : (d : ℝ) * B0 * Real.log N ≤
      (d : ℝ) * B0 * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) :=
    mul_le_mul_of_nonneg_left hL3 (mul_nonneg hdR (Nat.cast_nonneg B0))
  have e : ((d : ℝ) * B0 + ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1)))) *
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 =
      (d : ℝ) * B0 * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) +
        ((d : ℝ) + 2 * (max C 0 * d * (max C1 0 * (e : ℝ) + 1))) * (N : ℝ) ^ (1 / 2 : ℝ) *
          Real.log N ^ 3 := by ring
  rw [e]
  linarith

end

end CMArtin

#print axioms CMArtin.inertBridgeUpper
