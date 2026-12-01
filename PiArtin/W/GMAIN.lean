/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PMAIN: the composition `GaussPieces m n → GaussArtinStatement m n` (Artin's conjecture for the
Gaussian number `(m + n i)/(m - n i)`, `ℓ = m² + n²` an odd prime).
Port of `CircleArtin/W/GMAIN.lean` (part GMAIN, the case `(3 + 4i)/5`) with the parameters `(m, n)`
(30 November 2026): the sieve has `B = bad m n` instead of `5`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.Basic

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace PiArtin

noncomputable section
open scoped Classical

/-- The weights of the sieve: `1` for `T = ∅` (all primes), `1 / [K_k : ℚ]`, `k = ∏ T`, otherwise. -/
def PGMAIN_w (m n : ℤ) (T : Finset ℕ) : ℝ :=
  if T = ∅ then 1 else ((Module.finrank ℚ (GaussField m n (∏ q ∈ T, q)) : ℝ))⁻¹

theorem PGMAIN_w_empty (m n : ℤ) : PGMAIN_w m n ∅ = 1 := by
  simp [PGMAIN_w]

theorem PGMAIN_w_of_ne (m n : ℤ) (T : Finset ℕ) (hT : T ≠ ∅) :
    PGMAIN_w m n T = ((Module.finrank ℚ (GaussField m n (∏ q ∈ T, q)) : ℝ))⁻¹ := by
  simp [PGMAIN_w, hT]

theorem PGMAIN_w_singleton (m n : ℤ) (q : ℕ) :
    PGMAIN_w m n {q} = ((Module.finrank ℚ (GaussField m n q) : ℝ))⁻¹ := by
  have hprod : (∏ x ∈ ({q} : Finset ℕ), x) = q := Finset.prod_singleton _ _
  rw [PGMAIN_w_of_ne m n _ (Finset.singleton_ne_empty q), hprod]

theorem PGMAIN_pi_ne : ∀ᶠ N : ℕ in atTop, (Nat.primeCounting' N : ℝ) ≠ 0 := by
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h : Nat.primeCounting' N ≠ 0 := by
    rw [Ne, Nat.primeCounting'_eq_zero_iff]
    omega
  exact_mod_cast h

theorem PGMAIN_dvd_gaussIndex (m n : ℤ) (k p : ℕ) (hk : 1 < k) :
    k ∣ gaussIndex m n p ↔ p % 4 = 1 ∧ k ∣ cindex m n p := by
  unfold gaussIndex
  by_cases h : p % 4 = 1
  · simp [h]
  · simp only [h, ite_false, false_and, iff_false]
    intro hd
    have := Nat.le_of_dvd one_pos hd
    omega

theorem PGMAIN_prod_gt (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (hne : T ≠ ∅) :
    1 < ∏ q ∈ T, q := by
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : q ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem _ hq
  have h2 : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT q hq).pos)
  have h3 := Nat.le_of_dvd h2 h1
  have h4 := (hT q hq).two_le
  omega

theorem PGMAIN_dens (m n : ℤ) (hD : GaussDensity m n) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ gaussIndex m n p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (PGMAIN_w m n T)) := by
  by_cases hne : T = ∅
  · subst hne
    rw [PGMAIN_w_empty]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [PGMAIN_pi_ne] with N hN
    rw [Finset.filter_true_of_mem (fun _ _ => by simp), Nat.primesBelow_card_eq_primeCounting',
      div_self hN]
  · rw [PGMAIN_w_of_ne m n T hne]
    have h := hD _ (KSIEVE_sqfree T hT)
    refine h.congr (fun N => ?_)
    simp only [RankArtin.forall_dvd_iff_prod_dvd T hT,
      PGMAIN_dvd_gaussIndex m n _ _ (PGMAIN_prod_gt T hT hne)]

theorem PGMAIN_single (m n : ℤ) (N q : ℕ) (hq : q.Prime) :
    (#{p ∈ N.primesBelow | q ∣ gaussIndex m n p} : ℝ) * Real.log N ≤
      (#{p ∈ N.primesBelow | q ∣ cindex m n p} : ℝ) * Real.log N := by
  have hsub : {p ∈ N.primesBelow | q ∣ gaussIndex m n p} ⊆ {p ∈ N.primesBelow | q ∣ cindex m n p} := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, ((PGMAIN_dvd_gaussIndex m n q p hq.one_lt).mp hp.2).2⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Real.log_natCast_nonneg N)

theorem PGMAIN_ord (m n : ℤ) (c : ℝ) (hc : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * cindex m n p} : ℝ) ≤
      c * ((z : ℝ) ^ (2 : ℝ) + 1)) (z N : ℕ) :
    (#{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * gaussIndex m n p} : ℝ) ≤
      (c + 1) * ((z : ℝ) ^ (2 : ℝ) + 1) := by
  have hsub : {p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * gaussIndex m n p} ⊆
      {p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * cindex m n p} ∪ Finset.range z := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hp ⊢
    obtain ⟨hpN, h5, hle⟩ := hp
    by_cases h4 : p % 4 = 1
    · left
      refine ⟨hpN, h5, ?_⟩
      simpa only [gaussIndex, h4, ite_true] using hle
    · right
      simp only [gaussIndex, CircleArtin.circleCard, h4, ite_false, mul_one] at hle
      omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h1
  have h2 : (#{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * gaussIndex m n p} : ℝ) ≤
      (#{p ∈ N.primesBelow | bad m n < p ∧ CircleArtin.circleCard p ≤ z * cindex m n p} : ℝ) + z := by
    exact_mod_cast h1
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have h3 : (z : ℝ) ≤ (z : ℝ) ^ (2 : ℝ) + 1 := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
  have h4 := hc z N
  linarith

/-- `#{p < N : gaussIndex m n p = 1} + #{p < N : p ≡ 1 mod 4} = #{p < N : p ≡ 1 mod 4, cindex m n p = 1}
+ π'(N)`. -/
theorem PGMAIN_count (m n : ℤ) (N : ℕ) :
    #{p ∈ N.primesBelow | gaussIndex m n p = 1} + #{p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex m n p} =
      #{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex m n p = 1} + Nat.primeCounting' N := by
  have e1 : {p ∈ N.primesBelow | gaussIndex m n p = 1} =
      {p ∈ N.primesBelow | p % 4 = 1 ∧ cindex m n p = 1} ∪ {p ∈ N.primesBelow | ¬ p % 4 = 1} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, gaussIndex]
    by_cases h : p % 4 = 1
    · simp [h]
    · simp [h]
  have e2 : Disjoint {p ∈ N.primesBelow | p % 4 = 1 ∧ cindex m n p = 1}
      {p ∈ N.primesBelow | ¬ p % 4 = 1} := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2.1
  have e3 : {p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex m n p} = {p ∈ N.primesBelow | p % 4 = 1} := by
    simp
  have e4 := Finset.card_filter_add_card_filter_not (s := N.primesBelow) (fun p => p % 4 = 1)
  rw [Nat.primesBelow_card_eq_primeCounting'] at e4
  rw [e1, Finset.card_union_of_disjoint e2, e3]
  omega

theorem gaussMain (m n : ℤ) (h : Good m n) : GaussMain m n := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c, hc⟩ := P.ord
  have hcc : ∀ p : ℕ, CircleArtin.circleCard p = p - 1 ∨ CircleArtin.circleCard p = p + 1 := by
    intro p
    unfold CircleArtin.circleCard
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V : RankArtin.IndexSieve5 :=
    { i := gaussIndex m n
      n := CircleArtin.circleCard
      B := bad m n
      w := PGMAIN_w m n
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
        have := hp.two_le
        rcases hcc p with h | h <;> omega
      i_dvd := fun p hp hB => by
        unfold gaussIndex
        split_ifs
        · exact Dvd.intro_left _ (P.cidx p hp (h.not_dvd_bad_of_lt hB)).1
        · exact one_dvd _
      dens := PGMAIN_dens m n P.dens
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div]
        exact (PGMAIN_single m n N q hq).trans h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := P.series.1
      ord := PGMAIN_ord m n c hc
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) CircleArtin.circleCard hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve V
  refine ⟨D - 1 / 2, ?_, ?_, ?_⟩
  · have hw : ∀ q : Nat.Primes,
        V.w {(q : ℕ)} ≤ 1 / 2 * (1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) := by
      intro q
      have hdeg := P.degree q q.2
      have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
      have hpos : (0 : ℝ) < 2 * (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by nlinarith
      have h2 : ((2 * ((q : ℕ) * ((q : ℕ) - 1)) : ℕ) : ℝ) ≤
          (Module.finrank ℚ (GaussField m n q) : ℝ) := by exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one, Nat.cast_ofNat] at h2
      show PGMAIN_w m n {(q : ℕ)} ≤ _
      rw [PGMAIN_w_singleton, ← one_div, one_div_mul_one_div]
      exact one_div_le_one_div_of_le hpos h2
    have h3 := hsum.tsum_le_tsum hw (P.series.1.mul_left (1 / 2))
    rw [tsum_mul_left] at h3
    linarith [P.series.2]
  · refine (hlev.sub_const (1 / 2)).congr (fun y => ?_)
    have hy : V.level y - ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField m n (∏ q ∈ T, q)) : ℝ) = 1 / 2 := by
      unfold RankArtin.IndexSieve5.level
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ∅]
      · have h0 : (∏ q ∈ (∅ : Finset ℕ), q) = 1 := Finset.prod_empty
        show (-1 : ℝ) ^ #(∅ : Finset ℕ) * PGMAIN_w m n ∅ - _ = _
        rw [PGMAIN_w_empty, h0, P.one, Finset.card_empty]
        norm_num
      · intro T _ hT
        show (-1 : ℝ) ^ #T * PGMAIN_w m n T - _ = 0
        rw [PGMAIN_w_of_ne m n T hT, div_eq_mul_inv, sub_self]
      · intro h
        exact absurd (Finset.empty_mem_powerset _) h
    linarith
  · refine (P.trans P.cidx _).mpr ?_
    have hdens' : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | gaussIndex m n p = 1} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) := hdens
    have h1 := P.dens 1 squarefree_one
    rw [P.one] at h1
    have h2 := (hdens'.add h1).sub_const 1
    have hlim : D + ((2 : ℕ) : ℝ)⁻¹ - 1 = D - 1 / 2 := by norm_num; ring
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [PGMAIN_pi_ne] with N hN
    have hk : (#{p ∈ N.primesBelow | gaussIndex m n p = 1} : ℝ) +
        (#{p ∈ N.primesBelow | p % 4 = 1 ∧ 1 ∣ cindex m n p} : ℝ) =
        (#{p ∈ N.primesBelow | p % 4 = 1 ∧ cindex m n p = 1} : ℝ) + (Nat.primeCounting' N : ℝ) := by
      exact_mod_cast PGMAIN_count m n N
    field_simp
    linarith

end

end PiArtin

#print axioms PiArtin.gaussMain
