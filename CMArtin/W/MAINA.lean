/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CMAIN, part A: the multisets of indices of the sieve, their counts as `pairCount`s,
and the degenerate case `c = 0` of the piece `Main` (`CMAIN_main_zero`), where the piece
`IdxLemmas F a 0` says nothing: the pairs of index `0` (residue `0`) get the index `1` in the
sieve, and there are `O(√N log² N)` of them by `PairSingleUpper`.
-/
import Mathlib
import CMArtin.Interfaces
import RankArtin.W.SER
import RankArtin.W.SV3A
import ArtinPrimitiveRoots.W.SWHOLEA

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CMArtin

noncomputable section
open scoped Classical

/-- The multiset of the values of `f` on a finite type (`0` if the type is infinite). -/
def CMAIN_ms (X : Type) (f : X → ℕ) : Multiset ℕ :=
  if h : Finite X then (@Finset.univ X (@Fintype.ofFinite X h)).val.map f else 0

theorem CMAIN_ms_eq (X : Type) [Fintype X] (f : X → ℕ) :
    CMAIN_ms X f = (Finset.univ : Finset X).val.map f := by
  have hfin : Finite X := inferInstance
  unfold CMAIN_ms
  rw [dif_pos hfin]
  congr
  apply Subsingleton.elim

theorem CMAIN_ms_card (X : Type) [Finite X] (f : X → ℕ) :
    Multiset.card (CMAIN_ms X f) = Nat.card X := by
  haveI : Fintype X := Fintype.ofFinite X
  rw [CMAIN_ms_eq, Multiset.card_map, Nat.card_eq_fintype_card]
  rfl

theorem CMAIN_ms_mem (X : Type) [Finite X] (f : X → ℕ) (i : ℕ) (hi : i ∈ CMAIN_ms X f) :
    ∃ x : X, f x = i := by
  haveI : Fintype X := Fintype.ofFinite X
  rw [CMAIN_ms_eq, Multiset.mem_map] at hi
  obtain ⟨x, _, hx⟩ := hi
  exact ⟨x, hx⟩

theorem CMAIN_ms_countP (X : Type) [Finite X] (f : X → ℕ) (Φ : ℕ → Prop) [DecidablePred Φ] :
    Multiset.countP Φ (CMAIN_ms X f) = Nat.card {x : X // Φ (f x)} := by
  haveI : Fintype X := Fintype.ofFinite X
  rw [CMAIN_ms_eq, Multiset.countP_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable (F : Type) [Field F] [NumberField F] (a : F)

/-- The indices of the prime ideals of degree one above `p`. -/
def CMAIN_idx (p : ℕ) : Multiset ℕ :=
  if p.Prime then CMAIN_ms (𝓞 F →+* ZMod p) (idx F a p) else 0

theorem CMAIN_idx_prime (p : ℕ) (hp : p.Prime) :
    CMAIN_idx F a p = CMAIN_ms (𝓞 F →+* ZMod p) (idx F a p) := by
  unfold CMAIN_idx
  rw [if_pos hp]

/-- The counts of the sieve are the pair counts. -/
theorem CMAIN_sum_countP (hfin : HomFinite) (Φ : ℕ → ℕ → Prop) [∀ p, DecidablePred (Φ p)] (N : ℕ) :
    ∑ p ∈ N.primesBelow, Multiset.countP (Φ p) (CMAIN_idx F a p) = pairCount F a Φ N := by
  unfold pairCount
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
  haveI : Finite (𝓞 F →+* ZMod p) := hfin F p hpp
  rw [CMAIN_idx_prime F a p hpp, CMAIN_ms_countP]

theorem CMAIN_finrank_congr (k k' : ℕ) (h : k = k') :
    Module.finrank F (Kum F a k) = Module.finrank F (Kum F a k') := by
  subst h
  rfl

/-- `F(ζ_1, a^(1/1)) = F` (the same as `finrank_kum_one` of part CR, copied to keep this file
independent of `CMArtin/W/RES.lean`). -/
theorem CMAIN_finrank_kum_one : Module.finrank F (Kum F a 1) = 1 := by
  have hs : (X ^ 1 - C a : F[X]).Splits := by rw [pow_one]; exact Splits.X_sub_C a
  have h := (IsSplittingField.splits_iff (Kum F a 1) (X ^ 1 - C a : F[X])).mp hs
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h.symm


theorem CMAIN_idx_card_le (hfin : HomFinite) (hcard : HomCardLe) (p : ℕ) :
    Multiset.card (CMAIN_idx F a p) ≤ Module.finrank ℚ F := by
  by_cases hp : p.Prime
  · haveI : Finite (𝓞 F →+* ZMod p) := hfin F p hp
    rw [CMAIN_idx_prime F a p hp, CMAIN_ms_card]
    exact hcard F p hp
  · unfold CMAIN_idx
    rw [if_neg hp]
    simp

theorem CMAIN_idx_mem (hfin : HomFinite) (p : ℕ) (hp : p.Prime) (i : ℕ)
    (hi : i ∈ CMAIN_idx F a p) : ∃ ρ : 𝓞 F →+* ZMod p, idx F a p ρ = i := by
  haveI : Finite (𝓞 F →+* ZMod p) := hfin F p hp
  rw [CMAIN_idx_prime F a p hp] at hi
  exact CMAIN_ms_mem _ _ i hi

/-! ## Counting in multisets -/

theorem CMAIN_countP_le (M : Multiset ℕ) (Θ Φ Ψ : ℕ → Prop) [DecidablePred Θ] [DecidablePred Φ]
    [DecidablePred Ψ] (h : ∀ i, Θ i → Φ i ∨ Ψ i) :
    Multiset.countP Θ M ≤ Multiset.countP Φ M + Multiset.countP Ψ M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
    have hb := h b
    split_ifs with h1 h2 h3 <;> first | omega | (exfalso; tauto)

theorem CMAIN_countP_add (M : Multiset ℕ) (Θ Φ Ψ : ℕ → Prop) [DecidablePred Θ] [DecidablePred Φ]
    [DecidablePred Ψ] (h : ∀ i, Θ i ↔ Φ i ∨ Ψ i) (hd : ∀ i, Φ i → ¬ Ψ i) :
    Multiset.countP Φ M + Multiset.countP Ψ M = Multiset.countP Θ M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons]
    have hb := h b
    have hdb := hd b
    split_ifs with h1 h2 h3 <;> first | omega | (exfalso; tauto)

theorem CMAIN_pairCount_le_add (hfin : HomFinite) (Φ Ψ Θ : ℕ → ℕ → Prop) (N : ℕ)
    (h : ∀ p i, Θ p i → Φ p i ∨ Ψ p i) :
    pairCount F a Θ N ≤ pairCount F a Φ N + pairCount F a Ψ N := by
  rw [← CMAIN_sum_countP F a hfin Φ, ← CMAIN_sum_countP F a hfin Ψ, ← CMAIN_sum_countP F a hfin Θ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => CMAIN_countP_le _ _ _ _ (h p))

theorem CMAIN_pairCount_add (hfin : HomFinite) (Φ Ψ Θ : ℕ → ℕ → Prop) (N : ℕ)
    (h : ∀ p i, Θ p i ↔ Φ p i ∨ Ψ p i) (hd : ∀ p i, Φ p i → ¬ Ψ p i) :
    pairCount F a Φ N + pairCount F a Ψ N = pairCount F a Θ N := by
  rw [← CMAIN_sum_countP F a hfin Φ, ← CMAIN_sum_countP F a hfin Ψ, ← CMAIN_sum_countP F a hfin Θ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => CMAIN_countP_add _ _ _ _ (h p) (hd p))

/-- At most `[F : ℚ] (z + 2)` pairs have `p ≤ z + 1`. -/
theorem CMAIN_small (hfin : HomFinite) (hcard : HomCardLe) (z N : ℕ) :
    pairCount F a (fun p _ => p ≤ z + 1) N ≤ Module.finrank ℚ F * (z + 2) := by
  rw [← CMAIN_sum_countP F a hfin (fun p _ => p ≤ z + 1)]
  calc ∑ p ∈ N.primesBelow, Multiset.countP (fun _ => p ≤ z + 1) (CMAIN_idx F a p)
      ≤ ∑ p ∈ N.primesBelow, if p ≤ z + 1 then Module.finrank ℚ F else 0 := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        split_ifs with h
        · exact (Multiset.countP_le_card _ _).trans (CMAIN_idx_card_le F a hfin hcard p)
        · exact le_of_eq (Multiset.countP_eq_zero.2 (fun _ _ => h))
    _ = ∑ p ∈ N.primesBelow with p ≤ z + 1, Module.finrank ℚ F := (Finset.sum_filter _ _).symm
    _ = #{p ∈ N.primesBelow | p ≤ z + 1} * Module.finrank ℚ F := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (z + 2) * Module.finrank ℚ F := by
        refine Nat.mul_le_mul_right _ ?_
        have hsub : {p ∈ N.primesBelow | p ≤ z + 1} ⊆ Finset.range (z + 2) := by
          intro p hp
          have := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_range]
          omega
        simpa using Finset.card_le_card hsub
    _ = Module.finrank ℚ F * (z + 2) := Nat.mul_comm _ _

/-! ## The index with `0` replaced by `1` -/

/-- `0 ↦ 1`, `i ↦ i` otherwise. -/
def CMAIN_fix (i : ℕ) : ℕ := if i = 0 then 1 else i

theorem CMAIN_fix_zero : CMAIN_fix 0 = 1 := by simp [CMAIN_fix]

theorem CMAIN_fix_of_ne {i : ℕ} (hi : i ≠ 0) : CMAIN_fix i = i := by simp [CMAIN_fix, hi]

/-- The indices above `p`, with `0` replaced by `1`. -/
def CMAIN_fidx (p : ℕ) : Multiset ℕ := (CMAIN_idx F a p).map CMAIN_fix

theorem CMAIN_fix_sum (hfin : HomFinite) (Φ : ℕ → ℕ → Prop) [∀ p, DecidablePred (Φ p)] (N : ℕ) :
    ∑ p ∈ N.primesBelow, Multiset.countP (Φ p) (CMAIN_fidx F a p) =
      pairCount F a (fun p i => Φ p (CMAIN_fix i)) N := by
  rw [← CMAIN_sum_countP F a hfin (fun p i => Φ p (CMAIN_fix i))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold CMAIN_fidx
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]

/-- The index is `0` (residue `0`) or divides `p - 1`. -/
theorem CMAIN_idx_dvd (p : ℕ) (hp : p.Prime) (ρ : 𝓞 F →+* ZMod p) :
    idx F a p ρ = 0 ∨ idx F a p ρ ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold idx
  by_cases h0 : orderOf (res F a p ρ) = 0
  · left
    rw [h0, Nat.div_zero]
  · right
    have hr : res F a p ρ ≠ 0 := by
      intro h
      have h1 := pow_orderOf_eq_one (res F a p ρ)
      rw [h] at h0 h1
      rw [zero_pow h0] at h1
      exact zero_ne_one h1
    exact Nat.div_dvd_of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr))

theorem CMAIN_fix_idx_dvd (p : ℕ) (hp : p.Prime) (ρ : 𝓞 F →+* ZMod p) :
    CMAIN_fix (idx F a p ρ) ∣ p - 1 := by
  rcases CMAIN_idx_dvd F a p hp ρ with h | h
  · rw [h, CMAIN_fix_zero]
    exact one_dvd _
  · by_cases h0 : idx F a p ρ = 0
    · rw [h0, CMAIN_fix_zero]
      exact one_dvd _
    · rw [CMAIN_fix_of_ne h0]
      exact h

/-! ## The pairs of index `0` -/

/-- From the bound for the pairs with `q ∣ i` for every prime `q` (let `q → ∞`). -/
theorem CMAIN_zero_le (hfin : HomFinite) (A C : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (h : ∀ q : ℕ, q.Prime → (pairCount F a (fun _ i => q ∣ i) N : ℝ) * Real.log N ≤
      A * N / ((q : ℝ) * ((q : ℝ) - 1)) + C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) :
    (pairCount F a (fun _ i => i = 0) N : ℝ) ≤
      |C| * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 2) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hmono : ∀ q : ℕ, (pairCount F a (fun _ i => i = 0) N : ℝ) ≤
      (pairCount F a (fun _ i => q ∣ i) N : ℝ) := by
    intro q
    have h1 := CMAIN_pairCount_le_add F a hfin (fun _ i => q ∣ i) (fun _ _ => False)
      (fun _ i => i = 0) N (fun _ i hi => Or.inl (by rw [hi]; exact dvd_zero q))
    have h2 : pairCount F a (fun _ _ => False) N = 0 := by
      unfold pairCount
      simp
    rw [h2, add_zero] at h1
    exact_mod_cast h1
  have key : (pairCount F a (fun _ i => i = 0) N : ℝ) * Real.log N ≤
      C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (pairCount F a (fun _ i => i = 0) N : ℝ) * Real.log N -
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := ⟨_, rfl⟩
    have hε0 : 0 < ε := by linarith
    obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (⌈|A| * N / ε⌉₊ + 2)
    have h1 := h q hq
    have h2 := mul_le_mul_of_nonneg_right (hmono q) hl.le
    have hq1 : |A| * N / ε < (q : ℝ) - 1 := by
      have h3 := Nat.le_ceil (|A| * N / ε)
      have h4 : ((⌈|A| * N / ε⌉₊ + 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqn
      push_cast at h4
      linarith
    have h01 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      linarith
    have h3 : A * N / ((q : ℝ) * ((q : ℝ) - 1)) < ε := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have hpos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      rw [div_lt_iff₀ hpos]
      have h4 : |A| * N < ((q : ℝ) - 1) * ε := by rwa [div_lt_iff₀ hε0] at hq1
      have h5 : A * N ≤ |A| * N := mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg N)
      have h6 : 0 ≤ ε * ((q : ℝ) - 1) * ((q : ℝ) - 1) := mul_nonneg (mul_nonneg hε0.le h01) h01
      have e : ε * ((q : ℝ) * ((q : ℝ) - 1)) = ((q : ℝ) - 1) * ε + ε * ((q : ℝ) - 1) * ((q : ℝ) - 1) := by
        ring
      linarith
    linarith
  have hsq : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (pow_nonneg hl.le 3)
  have h7 : C * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) ≤
      |C| * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hsq
  have h8 : (pairCount F a (fun _ i => i = 0) N : ℝ) * Real.log N ≤
      (|C| * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 2)) * Real.log N := by
    have e : (|C| * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 2)) * Real.log N =
        |C| * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3) := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_right h8 hl

/-- The pairs of index `0` have density `0`. -/
theorem CMAIN_zero_tendsto (hfin : HomFinite) (hS : PairSingleUpper F a) :
    Tendsto (fun N : ℕ => (pairCount F a (fun _ i => i = 0) N : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨A, C, N₀, hSU⟩ := hS
  apply SWHOLE.tendsto_div_pi'_of_le (K := |C| * (4 / (1 / 2)) ^ 4)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 3] with N hN h3
  have h1 := RankArtin.SV3.rpow_mul_log_sq_le (δ := 1 / 2) (by norm_num) (N := N) (by omega)
  have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [e] at h1
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have h2 := CMAIN_zero_le F a hfin A C N h3 (hSU N hN)
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  linarith

end

end CMArtin

#print axioms CMArtin.CMAIN_sum_countP
#print axioms CMArtin.CMAIN_small
#print axioms CMArtin.CMAIN_fix_sum
#print axioms CMArtin.CMAIN_zero_tendsto
