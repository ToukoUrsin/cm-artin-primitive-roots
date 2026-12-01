/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PMAIN: the composition `GaussPieces m n → GaussArtinStatement m n` (Artin's conjecture for the
Gaussian number `(m + n i)/(m - n i)`, `ℓ = m² + n²` an odd prime).
Port of `CircleArtin/W/GMAIN.lean` (part GMAIN, the case `(3 + 4i)/5`) with the parameters `(m, n)`
(30 November 2026): the sieve has `B = bad m n` instead of `5`.

Part LMAIN, 1 December 2026: ported from `PiArtin/W/GMAIN.lean` to the parameters `(P, Q)`
(`SplitPieces P Q → SplitStatement P Q`): `B = bad P Q`, `i = splitIndex P Q`, `n = tcard P Q`,
`p % 4 = 1` became `IsSquare ((disc P Q : ℤ) : ZMod p)`; the numerical lower bound `1/24` and the
degree hypothesis are gone, the statement carries `Summable (1/[K_q : ℚ])` and
`1/2 - ∑' q, 1/[K_q : ℚ] ≤ δ`.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

/-- The weights of the sieve: `1` for `T = ∅` (all primes), `1 / [K_k : ℚ]`, `k = ∏ T`, otherwise. -/
def LGMAIN_w (P Q : ℤ) (T : Finset ℕ) : ℝ :=
  if T = ∅ then 1 else ((Module.finrank ℚ (CMField P Q (∏ q ∈ T, q)) : ℝ))⁻¹

theorem LGMAIN_w_empty (P Q : ℤ) : LGMAIN_w P Q ∅ = 1 := by
  simp [LGMAIN_w]

theorem LGMAIN_w_of_ne (P Q : ℤ) (T : Finset ℕ) (hT : T ≠ ∅) :
    LGMAIN_w P Q T = ((Module.finrank ℚ (CMField P Q (∏ q ∈ T, q)) : ℝ))⁻¹ := by
  simp [LGMAIN_w, hT]

theorem LGMAIN_w_singleton (P Q : ℤ) (q : ℕ) :
    LGMAIN_w P Q {q} = ((Module.finrank ℚ (CMField P Q q) : ℝ))⁻¹ := by
  have hprod : (∏ x ∈ ({q} : Finset ℕ), x) = q := Finset.prod_singleton _ _
  rw [LGMAIN_w_of_ne P Q _ (Finset.singleton_ne_empty q), hprod]

theorem LGMAIN_pi_ne : ∀ᶠ N : ℕ in atTop, (Nat.primeCounting' N : ℝ) ≠ 0 := by
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h : Nat.primeCounting' N ≠ 0 := by
    rw [Ne, Nat.primeCounting'_eq_zero_iff]
    omega
  exact_mod_cast h

theorem LGMAIN_dvd_splitIndex (P Q : ℤ) (k p : ℕ) (hk : 1 < k) :
    k ∣ splitIndex P Q p ↔ IsSquare ((disc P Q : ℤ) : ZMod p) ∧ k ∣ tindex P Q p := by
  unfold splitIndex
  by_cases h : IsSquare ((disc P Q : ℤ) : ZMod p)
  · simp [h]
  · simp only [h, ite_false, false_and, iff_false]
    intro hd
    have := Nat.le_of_dvd one_pos hd
    omega

theorem LGMAIN_prod_gt (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (hne : T ≠ ∅) :
    1 < ∏ q ∈ T, q := by
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : q ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem _ hq
  have h2 : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (hT q hq).pos)
  have h3 := Nat.le_of_dvd h2 h1
  have h4 := (hT q hq).two_le
  omega

theorem LGMAIN_dens (P Q : ℤ) (hD : CMDensity P Q) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ splitIndex P Q p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (LGMAIN_w P Q T)) := by
  by_cases hne : T = ∅
  · subst hne
    rw [LGMAIN_w_empty]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [LGMAIN_pi_ne] with N hN
    rw [Finset.filter_true_of_mem (fun _ _ => by simp), Nat.primesBelow_card_eq_primeCounting',
      div_self hN]
  · rw [LGMAIN_w_of_ne P Q T hne]
    have h := hD _ (KSIEVE_sqfree T hT)
    refine h.congr (fun N => ?_)
    simp only [RankArtin.forall_dvd_iff_prod_dvd T hT,
      LGMAIN_dvd_splitIndex P Q _ _ (LGMAIN_prod_gt T hT hne)]

theorem LGMAIN_single (P Q : ℤ) (N q : ℕ) (hq : q.Prime) :
    (#{p ∈ N.primesBelow | q ∣ splitIndex P Q p} : ℝ) * Real.log N ≤
      (#{p ∈ N.primesBelow | q ∣ tindex P Q p} : ℝ) * Real.log N := by
  have hsub : {p ∈ N.primesBelow | q ∣ splitIndex P Q p} ⊆
      {p ∈ N.primesBelow | q ∣ tindex P Q p} := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, ((LGMAIN_dvd_splitIndex P Q q p hq.one_lt).mp hp.2).2⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Real.log_natCast_nonneg N)

theorem LGMAIN_ord (P Q : ℤ) (c : ℝ) (hc : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * tindex P Q p} : ℝ) ≤
      c * ((z : ℝ) ^ (2 : ℝ) + 1)) (z N : ℕ) :
    (#{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * splitIndex P Q p} : ℝ) ≤
      (c + 1) * ((z : ℝ) ^ (2 : ℝ) + 1) := by
  have hsub : {p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * splitIndex P Q p} ⊆
      {p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * tindex P Q p} ∪ Finset.range z := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hp ⊢
    obtain ⟨hpN, h5, hle⟩ := hp
    by_cases h4 : IsSquare ((disc P Q : ℤ) : ZMod p)
    · left
      refine ⟨hpN, h5, ?_⟩
      simpa only [splitIndex, h4, ite_true] using hle
    · right
      simp only [splitIndex, tcard, h4, ite_false, mul_one] at hle
      omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h1
  have h2 : (#{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * splitIndex P Q p} : ℝ) ≤
      (#{p ∈ N.primesBelow | bad P Q < p ∧ tcard P Q p ≤ z * tindex P Q p} : ℝ) + z := by
    exact_mod_cast h1
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have h3 : (z : ℝ) ≤ (z : ℝ) ^ (2 : ℝ) + 1 := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
  have h4 := hc z N
  linarith

/-- `#{p < N : splitIndex P Q p = 1} + #{p < N : D a square mod p} =
#{p < N : D a square mod p, tindex P Q p = 1} + π'(N)`. -/
theorem LGMAIN_count (P Q : ℤ) (N : ℕ) :
    #{p ∈ N.primesBelow | splitIndex P Q p = 1} +
        #{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ 1 ∣ tindex P Q p} =
      #{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1} +
        Nat.primeCounting' N := by
  have e1 : {p ∈ N.primesBelow | splitIndex P Q p = 1} =
      {p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1} ∪
        {p ∈ N.primesBelow | ¬ IsSquare ((disc P Q : ℤ) : ZMod p)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, splitIndex]
    by_cases h : IsSquare ((disc P Q : ℤ) : ZMod p)
    · simp [h]
    · simp [h]
  have e2 : Disjoint {p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1}
      {p ∈ N.primesBelow | ¬ IsSquare ((disc P Q : ℤ) : ZMod p)} := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2.1
  have e3 : {p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ 1 ∣ tindex P Q p} =
      {p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p)} := by
    simp
  have e4 := Finset.card_filter_add_card_filter_not (s := N.primesBelow)
    (fun p => IsSquare ((disc P Q : ℤ) : ZMod p))
  rw [Nat.primesBelow_card_eq_primeCounting'] at e4
  rw [e1, Finset.card_union_of_disjoint e2, e3]
  omega

/-- Artin's conjecture for the norm-one element `a = α/β = (P + s)/(P - s)` modulo the primes that
split in `ℚ(√D)`, from the pieces: the primes `p` such that `a` is a primitive root modulo `p` have
the natural density `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ]` (`k = ∏ T`), the series
`∑_q 1/[K_q : ℚ]` converges, and `δ ≥ 1/2 - ∑_q 1/[K_q : ℚ]`. -/
theorem splitMain (P Q : ℤ) (h : NonDeg P Q) : SplitMain P Q := by
  intro S
  obtain ⟨A, C, N₀, hSU⟩ := S.single
  obtain ⟨c, hc⟩ := S.ord
  have hcc : ∀ p : ℕ, tcard P Q p = p - 1 ∨ tcard P Q p = p + 1 := by
    intro p
    unfold tcard
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V : RankArtin.IndexSieve5 :=
    { i := splitIndex P Q
      n := tcard P Q
      B := bad P Q
      w := LGMAIN_w P Q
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
        unfold splitIndex
        split_ifs
        · exact Dvd.intro_left _ (S.tidx p hp (h.not_dvd_bad_of_lt hB)).1
        · exact one_dvd _
      dens := LGMAIN_dens P Q S.dens
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div]
        exact (LGMAIN_single P Q N q hq).trans h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := S.series.1
      ord := LGMAIN_ord P Q c hc
      middle := S.middle S.bt S.btNeg (1 / 2) le_rfl (by norm_num) (tcard P Q) hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := S.sieve V
  have hw : ∀ q : Nat.Primes,
      V.w {(q : ℕ)} = ((Module.finrank ℚ (CMField P Q q) : ℝ))⁻¹ := fun q =>
    LGMAIN_w_singleton P Q q
  refine ⟨D - 1 / 2, ?_, (summable_congr hw).mp hsum, ?_, ?_⟩
  · refine (hlev.sub_const (1 / 2)).congr (fun y => ?_)
    have hy : V.level y - ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CMField P Q (∏ q ∈ T, q)) : ℝ) = 1 / 2 := by
      unfold RankArtin.IndexSieve5.level
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ∅]
      · have h0 : (∏ q ∈ (∅ : Finset ℕ), q) = 1 := Finset.prod_empty
        show (-1 : ℝ) ^ #(∅ : Finset ℕ) * LGMAIN_w P Q ∅ - _ = _
        rw [LGMAIN_w_empty, h0, S.one, Finset.card_empty]
        norm_num
      · intro T _ hT
        show (-1 : ℝ) ^ #T * LGMAIN_w P Q T - _ = 0
        rw [LGMAIN_w_of_ne P Q T hT, div_eq_mul_inv, sub_self]
      · intro h
        exact absurd (Finset.empty_mem_powerset _) h
    linarith
  · rw [← tsum_congr hw]
    linarith
  · refine (S.trans S.tidx _).mpr ?_
    have hdens' : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | splitIndex P Q p = 1} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 D) := hdens
    have h1 := S.dens 1 squarefree_one
    rw [S.one] at h1
    have h2 := (hdens'.add h1).sub_const 1
    have hlim : D + ((2 : ℕ) : ℝ)⁻¹ - 1 = D - 1 / 2 := by norm_num; ring
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [LGMAIN_pi_ne] with N hN
    have hk : (#{p ∈ N.primesBelow | splitIndex P Q p = 1} : ℝ) +
        (#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ 1 ∣ tindex P Q p} : ℝ) =
        (#{p ∈ N.primesBelow | IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1} : ℝ) +
          (Nat.primeCounting' N : ℝ) := by
      exact_mod_cast LGMAIN_count P Q N
    field_simp
    linarith

end

end LucasArtin

#print axioms LucasArtin.splitMain
