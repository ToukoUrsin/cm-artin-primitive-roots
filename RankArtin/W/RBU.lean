/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
RBU: `RankArtin.radicalBridgeUpper : RadicalBridgeUpper`.

Pick `ℓ ∈ S`.  A prime `p < N`, `p ≠ q`, `p ∉ S`, with `q ∣ gindex S p` splits completely in
`K = ℚ(ζ_q, ℓ^{1/q})` (`GIndexLemmas` and `Artin.kummerSplitting`); `[K:ℚ] = q (q - 1)`
(Kummer degree theorem) and `log |d_K| ≤ [K:ℚ] (2 log q + log ℓ)` (`Artin.kummerDiscBound`).
`SplitThetaUpperQ σ θ` bounds `θ_split(K, N)`; primes `p ≥ N^θ` have `log p ≥ θ log N`, and at
most `N^θ` primes are below `N^θ`.
-/
import Mathlib
import RankArtin.Interfaces
import ArtinPrimitiveRoots.W.SPLIT2
import ArtinPrimitiveRoots.W.KDISC1
import ArtinPrimitiveRoots.W.DEGASM
import ArtinPrimitiveRoots.W.NOPOW
import ArtinPrimitiveRoots.W.SQRT1

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace RankArtin

noncomputable section
open scoped Classical

/-- The real-arithmetic core of the bridge (as `Artin.ABU.arith`, with `2` replaced by `c`). -/
lemma RBU.arith (A C A' C' la n T D L s N K sm c : ℝ) (hA : A ≤ A') (hC : C ≤ C') (hC' : 0 ≤ C')
    (hc : 0 ≤ c) (hla : 0 ≤ la) (hn : 0 < n) (hL : 1 ≤ L) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hDn : D ≤ n * (2 * L + la)) (hU : n * T ≤ A * N + C * s * L ^ 2 * (D + n))
    (hK : K * L ≤ c * T + sm * L) (hsm : sm ≤ s) (hN : 0 ≤ N) :
    K * L ≤ c * A' * N / n + (1 + c * C' * (3 + la)) * s * L ^ 3 := by
  have hX : 0 ≤ s * L ^ 2 := mul_nonneg hs (pow_nonneg (by linarith) 2)
  have h1 : n * (1 + la) * 1 ≤ n * (1 + la) * L :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hn.le (by linarith))
  have hDn' : D + n ≤ n * ((3 + la) * L) := by nlinarith
  have h2 : C * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (D + n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) (by linarith)
  have h3 : C' * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (n * ((3 + la) * L)) :=
    mul_le_mul_of_nonneg_left hDn' (mul_nonneg hC' hX)
  have h4 : A * N ≤ A' * N := mul_le_mul_of_nonneg_right hA hN
  have hU' : n * T ≤ A' * N + n * (C' * (3 + la) * s * L ^ 3) := by
    have e1 : C * s * L ^ 2 * (D + n) = C * (s * L ^ 2) * (D + n) := by ring
    have e2 : C' * (s * L ^ 2) * (n * ((3 + la) * L)) = n * (C' * (3 + la) * s * L ^ 3) := by ring
    rw [e1] at hU
    linarith
  have hT : T ≤ A' * N / n + C' * (3 + la) * s * L ^ 3 := by
    have e : n * (A' * N / n + C' * (3 + la) * s * L ^ 3) =
        A' * N + n * (C' * (3 + la) * s * L ^ 3) := by
      rw [mul_add, mul_div_assoc', mul_comm n (A' * N), mul_div_assoc, div_self hn.ne', mul_one]
    exact le_of_mul_le_mul_left (by rw [e]; exact hU') hn
  have hcT := mul_le_mul_of_nonneg_left hT hc
  have h5 : sm * L ≤ s * L := mul_le_mul_of_nonneg_right hsm (by linarith)
  have h6 : s * L ≤ s * L ^ 3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hs
  have e3 : c * A' * N / n = c * (A' * N / n) := by ring
  have e4 : (1 + c * C' * (3 + la)) * s * L ^ 3 =
      s * L ^ 3 + c * (C' * (3 + la) * s * L ^ 3) := by ring
  rw [e3, e4]
  linarith

/-- `[ℚ(ζ_q, ℓ^{1/q}) : ℚ] = q (q - 1)` for primes `ℓ`, `q`. -/
lemma RBU.kummer_finrank (ℓ q : ℕ) (hℓ : ℓ.Prime) (hq : q.Prime) :
    Module.finrank ℚ (KummerField (ℓ : ℤ) q) = q * (q - 1) := by
  have hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → (ℓ : ℤ) ≠ n ^ m := by
    intro n m hm h
    have h1 : ℓ = n.natAbs ^ m := by
      have := congrArg Int.natAbs h
      simpa [Int.natAbs_pow] using this
    have := (hℓ.pow_eq_iff).mp h1.symm
    omega
  have hdeg := kummerDegreeAssembly notPowInCyclotomic sqrtInCyclotomic (ℓ : ℤ) (ℓ : ℤ) 1 1 q
    (by ring) (Nat.prime_iff_prime_int.mp hℓ).squarefree hnp odd_one hq.squarefree
  have hne : ¬ entangled (ℓ : ℤ) q := by
    rintro ⟨h2, h4, hd⟩
    have hq2 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
    have hd' : ℓ ∣ q := by exact_mod_cast hd
    have hℓq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd'
    subst hℓq
    subst hq2
    have h5 : ¬ (((2 : ℕ) : ℤ) ≡ 1 [ZMOD 4]) := by decide
    exact h5 h4
  have key : ∀ a : ℤ, a = (ℓ : ℤ) →
      Module.finrank ℚ (KummerField a q) *
        (Nat.gcd q 1 * (if entangled (ℓ : ℤ) q then 2 else 1)) = q * Nat.totient q →
      Module.finrank ℚ (KummerField (ℓ : ℤ) q) *
        (Nat.gcd q 1 * (if entangled (ℓ : ℤ) q then 2 else 1)) = q * Nat.totient q := by
    intro a ha h
    subst ha
    exact h
  have hdeg' := key _ (pow_one _) hdeg
  simp only [hne, ite_false, Nat.gcd_one_right, mul_one, Nat.totient_prime hq] at hdeg'
  exact hdeg'

theorem radicalBridgeUpper : RadicalBridgeUpper := by
  intro σ θ hθ hTh hZF hG S hne hS
  obtain ⟨A, C, N₀, hU⟩ := hTh
  obtain ⟨ℓ, hℓ⟩ := hne
  have hℓp : ℓ.Prime := hS ℓ hℓ
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓp.ne_zero
  have hla0 : 0 ≤ Real.log (ℓ : ℝ) := Real.log_natCast_nonneg _
  refine ⟨θ⁻¹ * max A 0, ((#S : ℝ) + 1) + (1 + θ⁻¹ * max C 0 * (3 + Real.log (ℓ : ℝ))),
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
  have hdeg := RBU.kummer_finrank ℓ q hℓp hq
  have hnR : (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    rw [hdeg, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hn0 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  have hn0' : (0 : ℝ) < (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) := by rw [hnR]; exact hn0
  set F : Finset ℕ := {p ∈ N.primesBelow | q ∣ gindex S p} with hF
  set G : Finset ℕ := F.filter (fun p => ¬ (p = q ∨ p ∈ S)) with hGdef
  have hFG : #F ≤ #G + (#S + 1) := by
    have h1 : #(F.filter (fun p => p = q ∨ p ∈ S)) + #G = #F := by
      rw [hGdef]
      convert Finset.card_filter_add_card_filter_not (s := F) (fun p => p = q ∨ p ∈ S)
    have h2 : #(F.filter (fun p => p = q ∨ p ∈ S)) ≤ #S + 1 := by
      calc #(F.filter (fun p => p = q ∨ p ∈ S)) ≤ #(insert q S) := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_insert]
            exact hp.2
        _ ≤ #S + 1 := Finset.card_insert_le _ _
    omega
  have hmemG : ∀ p ∈ G, p.Prime ∧ p < N ∧ q ∣ p - 1 ∧
      SplitsCompletely (KummerField (ℓ : ℤ) q) p := by
    intro p hp
    rw [hGdef, Finset.mem_filter, hF, Finset.mem_filter] at hp
    obtain ⟨⟨hpN, hqi⟩, hnb⟩ := hp
    have hnb1 : p ≠ q := fun h => hnb (Or.inl h)
    have hnb2 : p ∉ S := fun h => hnb (Or.inr h)
    have hpp := Nat.prime_of_mem_primesBelow hpN
    have hnl : ∀ ℓ' ∈ S, ¬ p ∣ ℓ' := by
      intro ℓ' h' hd
      have h1 := (Nat.prime_dvd_prime_iff_eq hpp (hS ℓ' h')).mp hd
      exact hnb2 (by rw [h1]; exact h')
    obtain ⟨hqd, hpow⟩ := ((hG S p hpp hnl).2.2 q).mp hqi
    refine ⟨hpp, Nat.lt_of_mem_primesBelow hpN, hqd, ?_⟩
    have hnd : ¬ (p : ℤ) ∣ (q : ℤ) * (ℓ : ℤ) := by
      intro h
      have h' : p ∣ q * ℓ := by exact_mod_cast h
      rcases hpp.dvd_mul.mp h' with h1 | h1
      · exact hnb1 ((Nat.prime_dvd_prime_iff_eq hpp hq).mp h1)
      · exact hnl ℓ hℓ h1
    refine (kummerSplitting (ℓ : ℤ) q p hℓ0 hq.ne_zero hpp hnd).mpr ⟨hqd, ?_⟩
    have h2 := hpow ℓ hℓ
    rw [Int.cast_natCast]
    exact h2
  have hGbound : (#G : ℝ) * Real.log N ≤ θ⁻¹ * max A 0 * N / ((q : ℝ) * ((q : ℝ) - 1)) +
      (1 + θ⁻¹ * max C 0 * (3 + Real.log (ℓ : ℝ))) * (N : ℝ) ^ θ * Real.log N ^ 3 := by
    by_cases hG0 : #G = 0
    · rw [hG0, Nat.cast_zero, zero_mul]
      have h1 : 0 ≤ θ⁻¹ * max A 0 * (N : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg hθi (le_max_right _ _)) hNpos.le) hn0.le
      have h2 : 0 ≤ 1 + θ⁻¹ * max C 0 * (3 + Real.log (ℓ : ℝ)) := by
        have := mul_nonneg (mul_nonneg hθi (le_max_right C 0))
          (by linarith : (0 : ℝ) ≤ 3 + Real.log (ℓ : ℝ))
        linarith
      have h3 : 0 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
        mul_nonneg hspos.le (pow_nonneg (by linarith) 3)
      have h4 := mul_nonneg h2 h3
      rw [← mul_assoc] at h4
      linarith
    obtain ⟨p0, hp0⟩ := Finset.card_ne_zero.mp hG0
    have hqN : q < N := by
      obtain ⟨hpp, hpN, hqd, -⟩ := hmemG p0 hp0
      have h1 : 0 < p0 - 1 := by have := hpp.two_le; omega
      have := Nat.le_of_dvd h1 hqd
      omega
    have hsum1 : ∑ p ∈ G, Real.log p ≤ splitTheta (KummerField (ℓ : ℤ) q) N := by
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
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqN.le)
    have hdisc : Real.log ((NumberField.discr (KummerField (ℓ : ℤ) q)).natAbs : ℝ) ≤
        (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) *
          (2 * Real.log N + Real.log (ℓ : ℝ)) := by
      have hd := kummerDiscBound (ℓ : ℤ) q hℓ0 hq
      rw [Int.natAbs_natCast] at hd
      have hpos : 0 < (NumberField.discr (KummerField (ℓ : ℤ) q)).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have hd' : ((NumberField.discr (KummerField (ℓ : ℤ) q)).natAbs : ℝ) ≤
          ((q : ℝ) ^ 2 * (ℓ : ℝ)) ^ Module.finrank ℚ (KummerField (ℓ : ℤ) q) := by
        exact_mod_cast hd
      have hq2' : ((q : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      have hl2 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.ne_zero
      have h1 := Real.log_le_log (by exact_mod_cast hpos) hd'
      rw [Real.log_pow, Real.log_mul hq2' hl2, Real.log_pow] at h1
      have h2 : (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) *
          (((2 : ℕ) : ℝ) * Real.log q + Real.log (ℓ : ℝ)) ≤
          (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) *
            (2 * Real.log N + Real.log (ℓ : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hn0'.le
        push_cast
        linarith
      exact h1.trans h2
    have hU1 := hU (KummerField (ℓ : ℤ) q) (hZF (KummerField (ℓ : ℤ) q)) N hN0
    have key := RBU.arith A C (max A 0) (max C 0) (Real.log (ℓ : ℝ))
      (Module.finrank ℚ (KummerField (ℓ : ℤ) q) : ℝ) (splitTheta (KummerField (ℓ : ℤ) q) N)
      (Real.log ((NumberField.discr (KummerField (ℓ : ℤ) q)).natAbs : ℝ)) (Real.log N)
      ((N : ℝ) ^ θ) N (#G : ℝ) _ θ⁻¹
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hθi hla0 hn0' hlogN hspos.le
      (Real.log_natCast_nonneg _) hdisc hU1
      (by have := mul_le_mul_of_nonneg_left hsum1 hθi; linarith) hsm hNpos.le
    rw [hnR] at key
    exact key
  have hFR : (#F : ℝ) ≤ #G + ((#S : ℝ) + 1) := by exact_mod_cast hFG
  have hL0 : (0 : ℝ) ≤ Real.log N := by linarith
  have hL3 : Real.log N ≤ (N : ℝ) ^ θ * Real.log N ^ 3 := by
    have h6 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ hlogN (by norm_num)
    have h7 : 1 * Real.log N ^ 3 ≤ (N : ℝ) ^ θ * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right hs1 (pow_nonneg hL0 3)
    linarith
  have h8 : (#F : ℝ) * Real.log N ≤ #G * Real.log N + ((#S : ℝ) + 1) * Real.log N := by
    have := mul_le_mul_of_nonneg_right hFR hL0
    linarith
  have h9 : ((#S : ℝ) + 1) * Real.log N ≤ ((#S : ℝ) + 1) * ((N : ℝ) ^ θ * Real.log N ^ 3) :=
    mul_le_mul_of_nonneg_left hL3 (by positivity)
  have e : (((#S : ℝ) + 1) + (1 + θ⁻¹ * max C 0 * (3 + Real.log (ℓ : ℝ)))) * (N : ℝ) ^ θ *
      Real.log N ^ 3 = ((#S : ℝ) + 1) * ((N : ℝ) ^ θ * Real.log N ^ 3) +
        (1 + θ⁻¹ * max C 0 * (3 + Real.log (ℓ : ℝ))) * (N : ℝ) ^ θ * Real.log N ^ 3 := by ring
  rw [e]
  linarith

end

end RankArtin

#print axioms RankArtin.radicalBridgeUpper
