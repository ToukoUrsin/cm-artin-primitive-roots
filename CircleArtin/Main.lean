/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Composition of the pieces of Artin's conjecture on the circle.  Every piece is a field of `Pieces`;
`CircleArtin/Final.lean` fills them with the proved theorems.
-/
import Mathlib
import CircleArtin.Interfaces
import RankArtin.Main

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CircleArtin

noncomputable section
open scoped Classical

structure Pieces : Prop where
  zeroFree : TotallyRealZeroFree
  smoothed : RankArtin.QuasiSmoothed
  upper : RankArtin.QuasiUpper
  asymp : RankArtin.QuasiAsympFromSmoothed
  galois : CircleGalois
  totallyReal : CircleTotallyReal
  splitting : CircleSplitting
  degree : CircleDegreeLower
  disc : CircleDiscBound
  cidx : CIndexLemmas
  ord : CircleOrderBound
  trans : CircleDensityTranslation
  bt : WeakBrunTitchmarsh
  btNeg : RankArtin.WeakBrunTitchmarshNeg
  middle : RankArtin.MiddleFromBT5
  sieve : RankArtin.SieveDensity5
  bdens : CircleBridgeDensity
  bupper : CircleBridgeUpper
  series : RankArtin.PrimeSeriesBound

/-- Artin's conjecture for the point `P = (3/5, 4/5)` of the circle, from the pieces: the primes `p`
such that `P` generates the group of `𝔽_p`-points of `x² + y² = 1` have the natural density
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ]` (`k = ∏ T`, `M_k` the field of the
`k`-division points of `P`), and `δ ≥ 1/12`. -/
theorem circle_artin_of_pieces (P : Pieces) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CircleField (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      CircleSet.HasDensity δ {p | p.Prime} := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    P.asymp _ (P.smoothed _ (by norm_num) (by norm_num))
  have hU : RankArtin.SplitThetaUpperQ (1 / 2) (1 / 2) := P.upper _ (by norm_num) (by norm_num)
  have hD : CircleDensity := P.bdens hA P.zeroFree P.galois P.totallyReal P.splitting P.cidx
  obtain ⟨A, C, N₀, hSU⟩ :=
    P.bupper hU P.zeroFree P.totallyReal P.splitting P.disc P.degree P.cidx
  obtain ⟨c, hc⟩ := P.ord
  have hcc : ∀ p : ℕ, circleCard p = p - 1 ∨ circleCard p = p + 1 := by
    intro p
    unfold circleCard
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V : RankArtin.IndexSieve5 :=
    { i := cindex
      n := circleCard
      B := 5
      w := fun T => ((Module.finrank ℚ (CircleField (∏ q ∈ T, q)) : ℝ))⁻¹
      u := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 1))
      A := A
      C := C
      c := c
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
      i_dvd := fun p hp hB => Dvd.intro_left _ (P.cidx p hp (by omega) (by omega)).1
      dens := fun T hT => by
        have h := hD _ (KSIEVE_sqfree T hT)
        refine h.congr (fun N => ?_)
        simp only [RankArtin.forall_dvd_iff_prod_dvd T hT]
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div]
        exact h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := P.series.1
      ord := hc
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) circleCard hcc }
  obtain ⟨D, hlev, hdens, hsum, hlow⟩ := P.sieve V
  refine ⟨D, ?_, ?_, ?_⟩
  · have hw : ∀ q : Nat.Primes,
        V.w {(q : ℕ)} ≤ 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := by
      intro q
      have hdeg := P.degree q q.2
      have hq2 : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.two_le
      have hpos : (0 : ℝ) < ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1) := by nlinarith
      have h2 : (((q : ℕ) * ((q : ℕ) - 1) : ℕ) : ℝ) ≤
          (Module.finrank ℚ (CircleField q) : ℝ) := by exact_mod_cast hdeg
      rw [Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one] at h2
      have hprod : (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x) = (q : ℕ) := Finset.prod_singleton _ _
      show ((Module.finrank ℚ (CircleField (∏ x ∈ ({(q : ℕ)} : Finset ℕ), x)) : ℝ))⁻¹ ≤ _
      rw [hprod, ← one_div]
      exact one_div_le_one_div_of_le hpos h2
    have h3 := hsum.tsum_le_tsum hw P.series.1
    linarith [P.series.2]
  · refine hlev.congr (fun y => ?_)
    unfold RankArtin.IndexSieve5.level
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [div_eq_mul_inv]
  · exact (P.trans P.cidx D).mpr hdens

end

end CircleArtin

#print axioms CircleArtin.circle_artin_of_pieces
