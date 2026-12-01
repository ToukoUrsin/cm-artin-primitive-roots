/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Artin's primitive root conjecture for the Gaussian numbers `π/π̄`, `π = m + n i` of odd prime norm
`ℓ`, and Artin's conjecture on the circle for the rational points `((m² - n²)/ℓ, 2mn/ℓ)`: every piece
plugged in.

Axioms: `pi_artin` uses only `LiteratureERH.centralConj_poleRemovedZeta` (the Riemann hypothesis for
`ζ_K`, `K` CM or totally real; used for the CM fields `K_k` and the totally real fields `M_q`),
`pi_circle_artin` only `LiteratureERH.totallyReal_poleRemovedZeta` (`K` totally real).  Both are
theorems of AxiomMath/erh-totally-real, proved there modulo three literature axioms; at `K = ℚ` they
are the Riemann hypothesis.  That repository was not rebuilt here: the statements are copied.
-/
import Mathlib
import PiArtin.Interfaces
import CircleArtin.Final
import CircleArtin.FinalG
import PiArtin.W.FIELD
import PiArtin.W.GFIELD
import PiArtin.W.GDEG
import PiArtin.W.ROOTS
import PiArtin.W.GSPLIT
import PiArtin.W.SPLIT
import PiArtin.W.ORD
import PiArtin.W.SAN
import PiArtin.W.GDT
import PiArtin.W.CALC
import PiArtin.W.DEG
import PiArtin.W.DISC
import PiArtin.W.BD
import PiArtin.W.BU
import PiArtin.W.GBD
import PiArtin.W.MAIN
import PiArtin.W.GMAIN

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace PiArtin

noncomputable section
open scoped Classical

theorem circlePieces (m n : ℤ) (h : Good m n) : CirclePieces m n := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    RankArtin.quasiAsympFromSmoothed _ (RankArtin.quasiSmoothed _ (by norm_num) (by norm_num))
  have hU : RankArtin.SplitThetaUpperQ (1 / 2) (1 / 2) :=
    RankArtin.quasiUpper _ (by norm_num) (by norm_num)
  have hsplit : CircleSplitting m n :=
    circleSplittingOf m n h (divPolySeparableMod m n h) (circleRootsMod m n h)
  have hcalc : CircleCalc m n := circleCalc m n h
  have hdeg : CircleDegreeLower m n := circleDegreeFromCalc m n h hcalc
  have htr : CircleTotallyReal m n := circleTotallyReal m n h
  have hci : CIndexLemmas m n := cIndexLemmas m n h
  exact
    { series := RankArtin.primeSeriesBound
      bt := weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := RankArtin.sieveDensity5
      cidx := hci
      ord := circleOrderBound m n h
      single := circleBridgeUpper m n h hU CircleArtin.totallyRealZeroFree htr hsplit
        (circleDiscFromCalc m n h hcalc) hdeg hci
      dens := circleBridgeDensity m n h hA CircleArtin.totallyRealZeroFree (circleGalois m n) htr
        hsplit hci
      degree := hdeg
      trans := circleDensityTranslation m n h }

theorem gaussPieces (m n : ℤ) (h : Good m n) : GaussPieces m n := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    RankArtin.quasiAsympFromSmoothed _ (RankArtin.quasiSmoothed _ (by norm_num) (by norm_num))
  have hU : RankArtin.SplitThetaUpperQ (1 / 2) (1 / 2) :=
    RankArtin.quasiUpper _ (by norm_num) (by norm_num)
  have hsplit : CircleSplitting m n :=
    circleSplittingOf m n h (divPolySeparableMod m n h) (circleRootsMod m n h)
  have hcalc : CircleCalc m n := circleCalc m n h
  have hdeg : CircleDegreeLower m n := circleDegreeFromCalc m n h hcalc
  have htr : CircleTotallyReal m n := circleTotallyReal m n h
  have hci : CIndexLemmas m n := cIndexLemmas m n h
  exact
    { series := RankArtin.primeSeriesBound
      bt := weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := RankArtin.sieveDensity5
      cidx := hci
      ord := circleOrderBound m n h
      single := circleBridgeUpper m n h hU CircleArtin.totallyRealZeroFree_of_centralConj htr
        hsplit (circleDiscFromCalc m n h hcalc) hdeg hci
      dens := gaussBridgeDensity m n h hA CircleArtin.centralConjZeroFree (gaussGalois m n)
        (gaussCentralConj m n h) (gaussSplitting m n h) hci
      one := gaussFieldOne m n h
      degree := gaussDegreeLower m n h hdeg htr
      trans := gaussSetTranslation m n h }

/-- **Artin's primitive root conjecture for `π/π̄`, `π = m + n i` a Gaussian prime of odd prime norm.**
Let `m, n` be integers with `m² + n²` an odd prime.  The primes `p` such that `(m + n ι)/(m - n ι)` is
a primitive root modulo `p`, for a square root `ι` of `-1` modulo `p`, have a natural density `δ` in
the primes; `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ]`, `k = ∏ T`, `K_k` the splitting field
of `Y^(2k) - 2Aℓ^(k-1) Y^k + ℓ^(2k)`, `A = m² - n²`, `ℓ = m² + n²` (`GaussField m n k`; this is
`ℚ(i, ζ_k, (π/π̄)^(1/k))`), and `δ ≥ 1/24`.  (`p = 2` is in the set by convention.) -/
theorem pi_artin (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    ∃ δ : ℝ, 1 / 24 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (GaussField m n (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf (((m : ZMod p) + (n : ZMod p) * ι) * ((m : ZMod p) - (n : ZMod p) * ι)⁻¹) = p - 1} :
        Set ℕ).HasDensity δ {p | p.Prime} :=
  gaussMain m n ⟨hℓ, h2⟩ (gaussPieces m n ⟨hℓ, h2⟩)

/-- **Artin's conjecture on the circle, for the rational points `((m² - n²)/ℓ, 2mn/ℓ)`.**  Let
`m, n` be integers with `ℓ = m² + n²` an odd prime and `P = ((m² - n²)/ℓ, 2mn/ℓ)`, a rational point of
the circle `x² + y² = 1`.  (These are four of the eight rational points of denominator `ℓ`: `±P`,
`±P̄`; the points `(2mn/ℓ, (m² - n²)/ℓ)` are not covered.)  The primes `p` such that `P` generates the group of `𝔽_p`-points of the
circle (every point is a power of the rotation by `P`) have a natural density `δ` in the primes;
`δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ]`, `k = ∏ T`, `M_k` the splitting field of
`D_k(X, ℓ²) - 2Aℓ^(k-1)`, `D_k` the Dickson polynomial, `A = m² - n²` (`CircleField m n k`, totally real;
the field of the `k`-division points of `P`), and `δ ≥ 1/12`. -/
theorem pi_circle_artin (m n : ℤ) (hℓ : (m ^ 2 + n ^ 2).natAbs.Prime) (h2 : m ^ 2 + n ^ 2 ≠ 2) :
    ∃ δ : ℝ, 1 / 12 ≤ δ ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CircleField m n (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            ((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ).HasDensity δ
        {p | p.Prime} := by
  have h : Good m n := ⟨hℓ, h2⟩
  have hset : ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * m * n : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹,
            ((m ^ 2 - n ^ 2 : ℤ) : ZMod p) * ((m ^ 2 + n ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ) = CircleSet m n := by
    ext p
    exact (circleSetIff m n h p).symm
  rw [hset]
  exact circleMain m n h (circlePieces m n h)

/-- The case `(m, n) = (2, 1)`: `π/π̄ = (3 + 4i)/5`. -/
example : (2 : ℤ) ^ 2 + 1 ^ 2 = 5 ∧ ((2 : ℤ) ^ 2 + 1 ^ 2).natAbs.Prime := by
  refine ⟨by norm_num, ?_⟩
  norm_num

end

end PiArtin

#print axioms PiArtin.pi_artin
#print axioms PiArtin.pi_circle_artin
