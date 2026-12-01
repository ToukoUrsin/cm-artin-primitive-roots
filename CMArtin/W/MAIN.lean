/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CMAIN: the composition `Pieces F a c → Statement F a` (piece `Main`).
Modelled on `LucasArtin/W/MAIN.lean` (part LMAIN, `torusMain`); 1 December 2026: the sieve is a
`PairSieve` (multisets of indices above each prime) instead of a `RankArtin.IndexSieve5`, and the
case `c = 0` (not in the model) is done with the indices `0` replaced by `1`.
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.W.MAINA

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CMArtin

noncomputable section
open scoped Classical

variable (F : Type) [Field F] [NumberField F] (a : F)

/-- The piece `Main` for `c ≠ 0`: the sieve with the indices themselves. -/
theorem CMAIN_main_of_ne_zero (c : ℕ) (hc0 : c ≠ 0) : Main F a c := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c₁, hc₁⟩ := P.ord
  have hfin : HomFinite := P.finite
  let S : PairSieve :=
    { idx := CMAIN_idx F a
      n := fun p => p - 1
      m := Module.finrank ℚ F
      B := c
      w := fun T => ((Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c₁
      N₀ := N₀
      θ := 1 / 2
      ρ := 2
      θ_pos := by norm_num
      one_lt_ρ := by norm_num
      θ_mul_ρ := by norm_num
      card_le := CMAIN_idx_card_le F a hfin P.cardLe
      n_le := fun p => by omega
      n_pos := fun p hp _ => by
        have := hp.two_le
        omega
      i_dvd := fun p hp hB i hi => by
        obtain ⟨ρ, rfl⟩ := CMAIN_idx_mem F a hfin p hp i hi
        have hpc : ¬ p ∣ c := fun hd => by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hd
          omega
        exact (P.idx p hp hpc ρ).2.1
      dens := fun T hT => by
        have h := P.dens _ (KSIEVE_sqfree T hT)
        refine h.congr (fun N => ?_)
        rw [← CMAIN_sum_countP F a hfin]
        simp only [RankArtin.forall_dvd_iff_prod_dvd T hT]
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div, CMAIN_sum_countP F a hfin (fun _ i => q ∣ i)]
        exact h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := RankArtin.primeSeriesBound.1
      ord := fun z N => by
        refine le_trans ?_ (hc₁ z N)
        rw [← CMAIN_sum_countP F a hfin (fun p i => c < p ∧ p - 1 ≤ z * i)]
        have h1 : ∑ p ∈ N.primesBelow with c < p,
            Multiset.countP (fun i => p - 1 ≤ z * i) (CMAIN_idx F a p) =
            ∑ p ∈ N.primesBelow with c < p,
              Multiset.countP (fun i => c < p ∧ p - 1 ≤ z * i) (CMAIN_idx F a p) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hcp : c < p := (Finset.mem_filter.mp hp).2
          simp only [hcp, true_and]
        have h2 : ∑ p ∈ N.primesBelow with c < p,
            Multiset.countP (fun i => p - 1 ≤ z * i) (CMAIN_idx F a p) ≤
            ∑ p ∈ N.primesBelow,
              Multiset.countP (fun i => c < p ∧ p - 1 ≤ z * i) (CMAIN_idx F a p) := by
          rw [h1]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact_mod_cast h2
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) (fun p => p - 1)
        (fun _ => Or.inl rfl) }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve S
  have hw : ∀ q : Nat.Primes,
      S.w {(q : ℕ)} = ((Module.finrank F (Kum F a q) : ℝ))⁻¹ := by
    intro q
    have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
    show ((Module.finrank F (Kum F a (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ = _
    rw [CMAIN_finrank_congr F a _ _ hprod]
  have hw0 : S.w ∅ = 1 := by
    show ((Module.finrank F (Kum F a (∏ x ∈ (∅ : Finset ℕ), x)) : ℝ))⁻¹ = 1
    rw [CMAIN_finrank_congr F a _ 1 Finset.prod_empty, CMAIN_finrank_kum_one]
    norm_num
  refine ⟨D, ?_, (summable_congr hw).mp hsum, ?_, ?_⟩
  · refine hlev.congr (fun y => ?_)
    unfold PairSieve.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · rw [← tsum_congr hw, ← hw0]
    exact hlow
  · refine hdens.congr (fun N => ?_)
    show ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (CMAIN_idx F a p) : ℕ) : ℝ) / _ = _
    rw [CMAIN_sum_countP F a hfin (fun _ i => i = 1)]


/-- The piece `Main` for `c = 0` (where `IdxLemmas F a 0` is empty): the sieve with the indices
`0` replaced by `1`; the pairs of index `0` have density `0`. -/
theorem CMAIN_main_zero : Main F a 0 := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c₁, hc₁⟩ := P.ord
  have hfin : HomFinite := P.finite
  have hZ := CMAIN_zero_tendsto F a hfin P.single
  have hprime : ∀ q : ℕ, q.Prime → ∀ p i : ℕ,
      (q ∣ i ↔ q ∣ CMAIN_fix i ∨ i = 0) ∧ (q ∣ CMAIN_fix i → ¬ i = 0) := by
    intro q hq p i
    by_cases hi : i = 0
    · subst hi
      rw [CMAIN_fix_zero]
      simp [hq.one_lt.ne']
    · rw [CMAIN_fix_of_ne hi]
      simp [hi]
  let S : PairSieve :=
    { idx := CMAIN_fidx F a
      n := fun p => p - 1
      m := Module.finrank ℚ F
      B := 0
      w := fun T => ((Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c₁ + 2 * (Module.finrank ℚ F : ℝ)
      N₀ := N₀
      θ := 1 / 2
      ρ := 2
      θ_pos := by norm_num
      one_lt_ρ := by norm_num
      θ_mul_ρ := by norm_num
      card_le := fun p => by
        unfold CMAIN_fidx
        rw [Multiset.card_map]
        exact CMAIN_idx_card_le F a hfin P.cardLe p
      n_le := fun p => by omega
      n_pos := fun p hp _ => by
        have := hp.two_le
        omega
      i_dvd := fun p hp _ i hi => by
        unfold CMAIN_fidx at hi
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
        obtain ⟨ρ, rfl⟩ := CMAIN_idx_mem F a hfin p hp j hj
        exact CMAIN_fix_idx_dvd F a p hp ρ
      dens := fun T hT => by
        have h := P.dens _ (KSIEVE_sqfree T hT)
        by_cases hne : T = ∅
        · refine h.congr (fun N => ?_)
          rw [CMAIN_fix_sum F a hfin (fun _ j => ∀ q ∈ T, q ∣ j)]
          subst hne
          simp
        · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have h' := h.sub hZ
          rw [sub_zero] at h'
          refine h'.congr (fun N => ?_)
          have e := CMAIN_pairCount_add F a hfin (fun _ i => ∀ q ∈ T, q ∣ CMAIN_fix i)
            (fun _ i => i = 0) (fun _ i => (∏ q ∈ T, q) ∣ i) N
            (fun p i => by
              by_cases hi : i = 0
              · subst hi
                simp
              · rw [CMAIN_fix_of_ne hi, RankArtin.forall_dvd_iff_prod_dvd T hT]
                simp [hi])
            (fun p i hd hi => by
              subst hi
              have h1 := hd q₀ hq₀
              rw [CMAIN_fix_zero] at h1
              exact (hT q₀ hq₀).one_lt.ne' (Nat.dvd_one.1 h1))
          rw [CMAIN_fix_sum F a hfin (fun _ j => ∀ q ∈ T, q ∣ j), ← e]
          push_cast
          ring
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        have e := CMAIN_pairCount_add F a hfin (fun _ i => q ∣ CMAIN_fix i)
          (fun _ i => i = 0) (fun _ i => q ∣ i) N (fun p i => (hprime q hq p i).1)
          (fun p i => (hprime q hq p i).2)
        rw [mul_one_div, CMAIN_fix_sum F a hfin (fun _ j => q ∣ j)]
        have hle : (pairCount F a (fun _ i => q ∣ CMAIN_fix i) N : ℝ) ≤
            (pairCount F a (fun _ i => q ∣ i) N : ℝ) := by
          exact_mod_cast Nat.le.intro e
        exact (mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg N)).trans h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := RankArtin.primeSeriesBound.1
      ord := fun z N => by
        have h1 : ∑ p ∈ N.primesBelow with 0 < p,
            Multiset.countP (fun i => p - 1 ≤ z * i) (CMAIN_fidx F a p) =
            ∑ p ∈ N.primesBelow with 0 < p,
              Multiset.countP (fun i => 0 < p ∧ p - 1 ≤ z * i) (CMAIN_fidx F a p) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hcp : 0 < p := (Finset.mem_filter.mp hp).2
          simp only [hcp, true_and]
        have h2 : ∑ p ∈ N.primesBelow with 0 < p,
            Multiset.countP (fun i => p - 1 ≤ z * i) (CMAIN_fidx F a p) ≤
            pairCount F a (fun p i => 0 < p ∧ p - 1 ≤ z * CMAIN_fix i) N := by
          rw [h1, ← CMAIN_fix_sum F a hfin (fun p j => 0 < p ∧ p - 1 ≤ z * j)]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h3 := CMAIN_pairCount_le_add F a hfin (fun p i => 0 < p ∧ p - 1 ≤ z * i)
          (fun p _ => p ≤ z + 1) (fun p i => 0 < p ∧ p - 1 ≤ z * CMAIN_fix i) N
          (fun p i hpi => by
            by_cases hi : i = 0
            · right
              have := hpi.2
              rw [hi, CMAIN_fix_zero] at this
              omega
            · left
              rw [CMAIN_fix_of_ne hi] at hpi
              exact hpi)
        have h4 := CMAIN_small F a hfin P.cardLe z N
        have h5 := hc₁ z N
        have h6 : ((∑ p ∈ N.primesBelow with 0 < p,
            Multiset.countP (fun i => p - 1 ≤ z * i) (CMAIN_fidx F a p) : ℕ) : ℝ) ≤
            (pairCount F a (fun p i => 0 < p ∧ p - 1 ≤ z * i) N : ℝ) +
              (Module.finrank ℚ F : ℝ) * ((z : ℝ) + 2) := by
          exact_mod_cast h2.trans (h3.trans (Nat.add_le_add_left h4 _))
        have hz : (z : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero z
        have hm : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := Nat.cast_nonneg _
        have h7 := mul_le_mul_of_nonneg_left hz hm
        have h8 := mul_nonneg hm (sq_nonneg (z : ℝ))
        rw [Real.rpow_two] at h5 ⊢
        nlinarith
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) (fun p => p - 1)
        (fun _ => Or.inl rfl) }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve S
  have hw : ∀ q : Nat.Primes,
      S.w {(q : ℕ)} = ((Module.finrank F (Kum F a q) : ℝ))⁻¹ := by
    intro q
    have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
    show ((Module.finrank F (Kum F a (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ = _
    rw [CMAIN_finrank_congr F a _ _ hprod]
  have hw0 : S.w ∅ = 1 := by
    show ((Module.finrank F (Kum F a (∏ x ∈ (∅ : Finset ℕ), x)) : ℝ))⁻¹ = 1
    rw [CMAIN_finrank_congr F a _ 1 Finset.prod_empty, CMAIN_finrank_kum_one]
    norm_num
  refine ⟨D, ?_, (summable_congr hw).mp hsum, ?_, ?_⟩
  · refine hlev.congr (fun y => ?_)
    unfold PairSieve.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · rw [← tsum_congr hw, ← hw0]
    exact hlow
  · have h' := hdens.sub hZ
    rw [sub_zero] at h'
    refine h'.congr (fun N => ?_)
    have e := CMAIN_pairCount_add F a hfin (fun _ i => i = 1) (fun _ i => i = 0)
      (fun _ i => CMAIN_fix i = 1) N
      (fun p i => by unfold CMAIN_fix; split_ifs <;> omega)
      (fun p i h1 h0 => by omega)
    show ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (CMAIN_fidx F a p) : ℕ) : ℝ) / _ -
      _ = _
    rw [CMAIN_fix_sum F a hfin (fun _ j => j = 1), ← e]
    push_cast
    ring

/-- Artin's conjecture for `a` over the prime ideals of degree one of `F`, from the pieces. -/
theorem main (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) : Main F a c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    exact CMAIN_main_zero F a
  · exact CMAIN_main_of_ne_zero F a c h.ne'

end

end CMArtin

#print axioms CMArtin.CMAIN_main_of_ne_zero
#print axioms CMArtin.CMAIN_main_zero
#print axioms CMArtin.main
