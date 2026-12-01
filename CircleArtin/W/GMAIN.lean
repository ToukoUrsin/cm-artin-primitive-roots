/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part GMAIN: the composition `GaussPieces → GaussArtinStatement` (Artin's conjecture for the
Gaussian number `(3 + 4i)/5`), a variant of `CircleArtin/Main.lean` (`circle_artin_of_pieces`).
-/
import Mathlib
import CircleArtin.InterfacesG

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

/-- The weights of the sieve: `1` for `T = ∅` (all primes), `1 / [K_k : ℚ]`, `k = ∏ T`, otherwise. -/
def GMAIN_w (T : Finset ℕ) : ℝ :=
  if T = ∅ then 1 else ((Module.finrank ℚ (GaussField (∏ q ∈ T, q)) : ℝ))⁻¹

theorem GMAIN_w_empty : GMAIN_w ∅ = 1 := by
  simp [GMAIN_w]

theorem GMAIN_w_of_ne (T : Finset ℕ) (hT : T ≠ ∅) :
    GMAIN_w T = ((Module.finrank ℚ (GaussField (∏ q ∈ T, q)) : ℝ))⁻¹ := by
  simp [GMAIN_w, hT]

theorem GMAIN_w_singleton (q : ℕ) :
    GMAIN_w {q} = ((Module.finrank ℚ (GaussField q) : ℝ))⁻¹ := by
  have hprod : (∏ x ∈ ({q} : Finset ℕ), x) = q := Finset.prod_singleton _ _
  rw [GMAIN_w_of_ne _ (Finset.singleton_ne_empty q), hprod]

theorem GMAIN_pi_ne : ∀ᶠ N : ℕ in atTop, (Nat.primeCounting' N : ℝ) ≠ 0 := by
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h : Nat.primeCounting' N ≠ 0 := by
    rw [Ne, Nat.primeCounting'_eq_zero_iff]
    omega
  exact_mod_cast h

theorem GMAIN_dvd_gaussIndex (k p : ℕ) (hk : 1 < k) :
    k ∣ gaussIndex p ↔ p % 4 = 1 ∧ k ∣ cindex p := by
  unfold gaussIndex
  by_cases h : p % 4 = 1
  · simp [h]
  · simp only [h, ite_false, false_and, iff_false]
    intro hd
    have := Nat.le_of_dvd one_pos hd
    omega

theorem GMAIN_prod_gt (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (hne : T ≠ ∅) :
    1 < ∏ q ∈ T, q := by
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : q ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem _ hq
  have h2 : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT q hq).pos)
  have h3 := Nat.le_of_dvd h2 h1
  have h4 := (hT q hq).two_le
  omega

theorem GMAIN_dens (hD : GaussDensity) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ gaussIndex p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (GMAIN_w T)) := by
  by_cases hne : T = ∅
  · subst hne
    rw [GMAIN_w_empty]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [GMAIN_pi_ne] with N hN
    rw [Finset.filter_true_of_mem (fun _ _ => by simp), Nat.primesBelow_card_eq_primeCounting',
      div_self hN]
  · rw [GMAIN_w_of_ne T hne]
    have h := hD _ (KSIEVE_sqfree T hT)
    refine h.congr (fun N => ?_)
    simp only [RankArtin.forall_dvd_iff_prod_dvd T hT,
      GMAIN_dvd_gaussIndex _ _ (GMAIN_prod_gt T hT hne)]

theorem GMAIN_single (N q : ℕ) (hq : q.Prime) :
    (#{p ∈ N.primesBelow | q ∣ gaussIndex p} : ℝ) * Real.log N ≤
      (#{p ∈ N.primesBelow | q ∣ cindex p} : ℝ) * Real.log N := by
  have hsub : {p ∈ N.primesBelow | q ∣ gaussIndex p} ⊆ {p ∈ N.primesBelow | q ∣ cindex p} := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, ((GMAIN_dvd_gaussIndex q p hq.one_lt).mp hp.2).2⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Real.log_natCast_nonneg N)

theorem GMAIN_ord (c : ℝ) (hc : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * cindex p} : ℝ) ≤
      c * ((z : ℝ) ^ (2 : ℝ) + 1)) (z N : ℕ) :
    (#{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * gaussIndex p} : ℝ) ≤
      (c + 1) * ((z : ℝ) ^ (2 : ℝ) + 1) := by
  have hsub : {p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * gaussIndex p} ⊆
      {p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * cindex p} ∪ Finset.range z := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hp ⊢
    obtain ⟨hpN, h5, hle⟩ := hp
    by_cases h4 : p % 4 = 1
    · left
      refine ⟨hpN, h5, ?_⟩
      simpa only [gaussIndex, h4, ite_true] using hle
    · right
      simp only [gaussIndex, circleCard, h4, ite_false, mul_one] at hle
      omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h1
  have h2 : (#{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * gaussIndex p} : ℝ) ≤
      (#{p ∈ N.primesBelow | 5 < p ∧ circleCard p ≤ z * cindex p} : ℝ) + z := by
    exact_mod_cast h1
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have h3 : (z : ℝ) ≤ (z : ℝ) ^ (2 : ℝ) + 1 := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
  have h4 := hc z N
  linarith

/-- `#{p < N : gaussIndex p = 1} + #{p < N : p ≡ 1 mod 4} = #{p < N : p ≡ 1 mod 4, cindex p = 1}
+ π'(N)`. -/
theorem GMAIN_count (N : ℕ) :
    #{p ∈ N.primesBelow | gaussIndex p = 1} + #{p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex p} =
      #{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} + Nat.primeCounting' N := by
  have e1 : {p ∈ N.primesBelow | gaussIndex p = 1} =
      {p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} ∪ {p ∈ N.primesBelow | ¬ p % 4 = 1} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, gaussIndex]
    by_cases h : p % 4 = 1
    · simp [h]
    · simp [h]
  have e2 : Disjoint {p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1}
      {p ∈ N.primesBelow | ¬ p % 4 = 1} := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2.1
  have e3 : {p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex p} = {p ∈ N.primesBelow | p % 4 = 1} := by
    simp
  have e4 := Finset.card_filter_add_card_filter_not (s := N.primesBelow) (fun p => p % 4 = 1)
  rw [Nat.primesBelow_card_eq_primeCounting'] at e4
  rw [e1, Finset.card_union_of_disjoint e2, e3]
  omega

theorem gaussMain : GaussMain := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c, hc⟩ := P.ord
  have hcc : ∀ p : ℕ, circleCard p = p - 1 ∨ circleCard p = p + 1 := by
    intro p
    unfold circleCard
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V : RankArtin.IndexSieve5 :=
    { i := gaussIndex
      n := circleCard
      B := 5
      w := GMAIN_w
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c + 1
      N₀ := N₀
      θ := 1 / 2
      ρ := 2
      θ_pos := by norm_num
      one_lt_ρ := by norm_num
      θ_mul_ρ := by norm_num
      n_le := fun p => by
        rcases hcc p with h | h <;> omega
      n_pos := fun p hp hB => by
        rcases hcc p with h | h <;> omega
      i_dvd := fun p hp hB => by
        unfold gaussIndex
        split_ifs
        · exact Dvd.intro_left _ (P.cidx p hp (by omega) (by omega)).1
        · exact one_dvd _
      dens := GMAIN_dens P.dens
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div]
        exact (GMAIN_single N q hq).trans h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := P.series.1
      ord := GMAIN_ord c hc
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) circleCard hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve V
  refine ⟨D - 1 / 2, ?_, ?_, ?_⟩
  · have hw : ∀ q : Nat.Primes,
        V.w {(q : ℕ)} ≤ 1 / 2 * (1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) := by
      intro q
      have hdeg := P.degree q q.2
      have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
      have hpos : (0 : ℝ) < 2 * (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by nlinarith
      have h2 : ((2 * ((q : ℕ) * ((q : ℕ) - 1)) : ℕ) : ℝ) ≤
          (Module.finrank ℚ (GaussField q) : ℝ) := by exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one, Nat.cast_ofNat] at h2
      show GMAIN_w {(q : ℕ)} ≤ _
      rw [GMAIN_w_singleton, ← one_div, one_div_mul_one_div]
      exact one_div_le_one_div_of_le hpos h2
    have h3 := hsum.tsum_le_tsum hw (P.series.1.mul_left (1 / 2))
    rw [tsum_mul_left] at h3
    linarith [P.series.2]
  · refine (hlev.sub_const (1 / 2)).congr (fun y => ?_)
    have hy : V.level y - ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField (∏ q ∈ T, q)) : ℝ) = 1 / 2 := by
      unfold RankArtin.IndexSieve5.level
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ∅]
      · have h0 : (∏ q ∈ (∅ : Finset ℕ), q) = 1 := Finset.prod_empty
        show (-1 : ℝ) ^ #(∅ : Finset ℕ) * GMAIN_w ∅ - _ = _
        rw [GMAIN_w_empty, h0, P.one, Finset.card_empty]
        norm_num
      · intro T _ hT
        show (-1 : ℝ) ^ #T * GMAIN_w T - _ = 0
        rw [GMAIN_w_of_ne T hT, div_eq_mul_inv, sub_self]
      · intro h
        exact absurd (Finset.empty_mem_powerset _) h
    linarith
  · refine (P.trans P.cidx _).mpr ?_
    have hdens' : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | gaussIndex p = 1} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) := hdens
    have h1 := P.dens 1 squarefree_one
    rw [P.one] at h1
    have h2 := (hdens'.add h1).sub_const 1
    have hlim : D + ((2 : ℕ) : ℝ)⁻¹ - 1 = D - 1 / 2 := by norm_num; ring
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [GMAIN_pi_ne] with N hN
    have hk : (#{p ∈ N.primesBelow | gaussIndex p = 1} : ℝ) +
        (#{p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex p} : ℝ) =
        (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex p = 1} : ℝ) + (Nat.primeCounting' N : ℝ) := by
      exact_mod_cast GMAIN_count N
    field_simp
    linarith

end

end CircleArtin

#print axioms CircleArtin.gaussMain
