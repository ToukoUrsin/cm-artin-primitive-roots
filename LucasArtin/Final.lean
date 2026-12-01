/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Part LFINAL (NEW, 1 December 2026), assembled after the model PiArtin/Final.lean (same plan, with the
square trick of LucasArtin/W/SQ.lean, SQB.lean for pairs (P, Q) that are not coprime).

Artin's conjecture for every one-dimensional torus that is anisotropic over ℝ, i.e. for every element of
norm one (not a root of unity) of every imaginary quadratic field, i.e. for every Lucas sequence with
negative discriminant: every piece of LucasArtin/ plugged in.

Parameters: integers P, Q with D = P² - 4Q < 0 and P² ∉ {0, Q, 2Q, 3Q}.  α, β are the roots of
X² - P X + Q, s = α - β (s² = D), V = P² - 2Q = α² + β², and a = α/β = (V + P s)/(2Q) = (P + s)/(P - s),
an element of norm one of ℚ(√D) that is not a root of unity.

Axioms: the torus/circle theorems (lucas_torus_artin, lucas_conic_artin, lucas_rank_artin,
circle_point_artin, circle_rational_point_artin) use only LiteratureERH.totallyReal_poleRemovedZeta (the
Riemann hypothesis for ζ_K, K totally real); the split theorems (lucas_split_artin, gauss_ratio_artin)
use only LiteratureERH.centralConj_poleRemovedZeta (K CM or totally real).  Both are theorems of
AxiomMath/erh-totally-real, proved there modulo three literature axioms; at K = ℚ they are the Riemann
hypothesis.  That repository was not rebuilt here: the statements are copied.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import CircleArtin.Final
import CircleArtin.FinalG
import LucasArtin.W.FIELD
import LucasArtin.W.GFIELD
import LucasArtin.W.ROOTS
import LucasArtin.W.SPLIT
import LucasArtin.W.GSPLIT
import LucasArtin.W.TIDX
import LucasArtin.W.ORD
import LucasArtin.W.TRANS
import LucasArtin.W.CALC
import LucasArtin.W.DEG
import LucasArtin.W.DISC
import LucasArtin.W.BD
import LucasArtin.W.BU
import LucasArtin.W.GBD
import LucasArtin.W.SQ
import LucasArtin.W.SQB
import LucasArtin.W.CONIC
import LucasArtin.W.RANK
import LucasArtin.W.CIRC
import LucasArtin.W.MAIN
import LucasArtin.W.GMAIN

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace LucasArtin

noncomputable section
open scoped Classical

/-! ## The pieces -/

/-- The upper bound for one prime q, for every non-degenerate (P, Q): proved for the coprime pair
(sqP P Q, sqQ P Q) (the pair of a², where the discriminant bound is available) and transferred. -/
theorem torusSingleUpper (P Q : ℤ) (h : NonDeg P Q) (hZF : CircleArtin.TotallyRealZeroFree) :
    TorusSingleUpper P Q := by
  have hU : RankArtin.SplitThetaUpperQ (1 / 2) (1 / 2) :=
    RankArtin.quasiUpper _ (by norm_num) (by norm_num)
  obtain ⟨h', hc⟩ := sqPairGood P Q h
  have hcalc : TorusCalc (sqP P Q) (sqQ P Q) := torusCalc _ _ h'
  have hsplit : TorusSplitting (sqP P Q) (sqQ P Q) :=
    torusSplittingOf _ _ h' (divPolySeparableMod _ _ h') (torusRootsMod _ _ h')
  have hci' : TIndexLemmas (sqP P Q) (sqQ P Q) := tIndexLemmas _ _ h'
  exact torusSingleTransfer P Q h (tIndexLemmas P Q h) hci'
    (torusBridgeUpper _ _ h' hU hZF (torusTotallyReal _ _ h') hsplit
      (torusDiscFromCalc _ _ h' hc hcalc) (torusDegreeLower _ _ h' hcalc) hci')

theorem torusPieces (P Q : ℤ) (h : NonDeg P Q) : TorusPieces P Q := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    RankArtin.quasiAsympFromSmoothed _ (RankArtin.quasiSmoothed _ (by norm_num) (by norm_num))
  have hsplit : TorusSplitting P Q :=
    torusSplittingOf P Q h (divPolySeparableMod P Q h) (torusRootsMod P Q h)
  have hci : TIndexLemmas P Q := tIndexLemmas P Q h
  exact
    { series := RankArtin.primeSeriesBound
      bt := weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := RankArtin.sieveDensity5
      tidx := hci
      ord := torusOrderBound P Q h
      single := torusSingleUpper P Q h CircleArtin.totallyRealZeroFree
      dens := torusBridgeDensity P Q h hA CircleArtin.totallyRealZeroFree (torusGalois P Q)
        (torusTotallyReal P Q h) hsplit hci
      trans := torusDensityTranslation P Q h }

theorem splitPieces (P Q : ℤ) (h : NonDeg P Q) : SplitPieces P Q := by
  have hA : RankArtin.SplitThetaAsympQ (1 / 2) :=
    RankArtin.quasiAsympFromSmoothed _ (RankArtin.quasiSmoothed _ (by norm_num) (by norm_num))
  have hci : TIndexLemmas P Q := tIndexLemmas P Q h
  exact
    { series := RankArtin.primeSeriesBound
      bt := weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := RankArtin.sieveDensity5
      tidx := hci
      ord := torusOrderBound P Q h
      single := torusSingleUpper P Q h CircleArtin.totallyRealZeroFree_of_centralConj
      dens := cmBridgeDensity P Q h hA CircleArtin.centralConjZeroFree (cmGalois P Q)
        (cmCentralConj P Q h) (cmSplitting P Q h) hci
      one := cmFieldOne P Q h
      trans := splitSetTranslation P Q h }

theorem torusStatement (P Q : ℤ) (h : NonDeg P Q) : TorusStatement P Q :=
  torusMain P Q h (torusPieces P Q h)

theorem splitStatement (P Q : ℤ) (h : NonDeg P Q) : SplitStatement P Q :=
  splitMain P Q h (splitPieces P Q h)

/-! ## The theorems -/

/-- **Artin's conjecture for the one-dimensional tori that are anisotropic over ℝ (order form).**
Let P, Q be integers with D = P² - 4Q < 0 and P² ∉ {0, Q, 2Q, 3Q}; V = P² - 2Q.  The matrix of the
statement is the multiplication by a = (V + P s)/(2Q), s² = D, in the basis (1, s), reduced modulo p
(this is `rot P Q p`); a = α/β for the roots α, β of X² - P X + Q, a number of norm one of ℚ(√D)
that is not a root of unity.  It lies in the group of 𝔽_p-points of the torus x² - D y² = 1, which has
p - (D/p) elements: p - 1 if D is a square modulo p, else p + 1 (this is `tcard P Q p`).
The primes p for which the matrix has this order, i.e. a generates the group of 𝔽_p-points of the
torus, have a natural density δ in the primes;
δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ], k = ∏ T, where M_k (`TorusField P Q k`) is the
splitting field over ℚ of D_k(X, Q²) - V Q^(k-1), D_k(X, c) the Dickson polynomial
(D_k(u + c/u, c) = u^k + (c/u)^k); M_k is the field of the k-division points of a on the torus, the
maximal totally real subfield of ℚ(√D, ζ_k, a^(1/k)).  The series ∑_q 1/[M_q : ℚ] over the primes q
converges and δ ≥ 1 - ∑_q 1/[M_q : ℚ]. -/
theorem lucas_torus_artin (P Q : ℤ) (h1 : P ^ 2 < 4 * Q) (h2 : P ≠ 0) (h3 : P ^ 2 ≠ Q)
    (h4 : P ^ 2 ≠ 2 * Q) (h5 : P ^ 2 ≠ 3 * Q) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (TorusField P Q (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes => ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes, ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧
        orderOf (!![((P ^ 2 - 2 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹,
            (P : ZMod p) * ((P ^ 2 - 4 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹;
            (P : ZMod p) * (2 * (Q : ZMod p))⁻¹,
            ((P ^ 2 - 2 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) =
          if IsSquare ((P ^ 2 - 4 * Q : ℤ) : ZMod p) then p - 1 else p + 1} : Set ℕ).HasDensity δ
        {p | p.Prime} :=
  torusStatement P Q ⟨h1, h2, h3, h4, h5⟩

/-- **The same theorem on the conic.**  P, Q, D = P² - 4Q, V = P² - 2Q as in `lucas_torus_artin`.
The points of the conic x² - D y² = 1 multiply as the numbers x + y s, s² = D; the point (x, y) is the
matrix [x, D y; y, x].  The primes p such that every point of the conic over 𝔽_p is a power of the
point (V/(2Q), P/(2Q)) have the natural density δ of `lucas_torus_artin` in the primes
(M_k = `TorusField P Q k` is the splitting field over ℚ of D_k(X, Q²) - V Q^(k-1), D_k Dickson). -/
theorem lucas_conic_artin (P Q : ℤ) (h1 : P ^ 2 < 4 * Q) (h2 : P ≠ 0) (h3 : P ^ 2 ≠ Q)
    (h4 : P ^ 2 ≠ 2 * Q) (h5 : P ^ 2 ≠ 3 * Q) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (TorusField P Q (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes => ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes, ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧
        ∀ x y : ZMod p, x ^ 2 - ((P ^ 2 - 4 * Q : ℤ) : ZMod p) * y ^ 2 = 1 → ∃ j : ℕ,
          (!![((P ^ 2 - 2 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹,
            (P : ZMod p) * ((P ^ 2 - 4 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹;
            (P : ZMod p) * (2 * (Q : ZMod p))⁻¹,
            ((P ^ 2 - 2 * Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j =
            !![x, ((P ^ 2 - 4 * Q : ℤ) : ZMod p) * y; y, x]} : Set ℕ).HasDensity δ
        {p | p.Prime} := by
  have h : NonDeg P Q := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hlim, hsum, hlow, hdens⟩ := torusStatement P Q h
  refine ⟨δ, hlim, hsum, hlow, ?_⟩
  refine densityCongr (TorusSet P Q) _ (bad P Q) ?_ δ hdens
  intro p hp hB
  rw [torusSetConic P Q h p hp (h.not_dvd_bad_of_lt hB)]
  exact ⟨fun H => ⟨hp, H⟩, fun H => H.2⟩

/-- **Artin's conjecture for the Lucas sequences with negative discriminant.**  Let P, Q be integers
with D = P² - 4Q < 0 and P² ∉ {0, Q, 2Q, 3Q} (the sequence is not degenerate), and
U_0 = 0, U_1 = 1, U_(n+2) = P U_(n+1) - Q U_n (`lucasU P Q n`; U_n = (αⁿ - βⁿ)/(α - β)).  The rank of
appearance of a prime p is the least n > 0 with p ∣ U_n; for p ∤ 2QD it divides p - (D/p), so it is at
most p + 1.  The primes p whose rank of appearance is p - 1 or p + 1 have a natural density δ in the
primes, the δ of `lucas_torus_artin`:
δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ], k = ∏ T, M_k (`TorusField P Q k`) the splitting
field over ℚ of D_k(X, Q²) - (P² - 2Q) Q^(k-1), D_k the Dickson polynomial; ∑_q 1/[M_q : ℚ] over the
primes q converges and δ ≥ 1 - ∑_q 1/[M_q : ℚ]. -/
theorem lucas_rank_artin (P Q : ℤ) (h1 : P ^ 2 < 4 * Q) (h2 : P ≠ 0) (h3 : P ^ 2 ≠ Q)
    (h4 : P ^ 2 ≠ 2 * Q) (h5 : P ^ 2 ≠ 3 * Q) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (TorusField P Q (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes => ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes, ((Module.finrank ℚ (TorusField P Q q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧
        (IsLeast {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} (p - 1) ∨
          IsLeast {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} (p + 1))} : Set ℕ).HasDensity δ
        {p | p.Prime} := by
  have h : NonDeg P Q := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hlim, hsum, hlow, hdens⟩ := torusStatement P Q h
  refine ⟨δ, hlim, hsum, hlow, ?_⟩
  refine densityCongr (TorusSet P Q) _ (max (bad P Q) 3) ?_ δ hdens
  intro p hp hB
  have hb : ¬ p ∣ bad P Q := h.not_dvd_bad_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_right _ _) hB
  rw [torusSetRank P Q h p hp hb hp3]
  exact ⟨fun H => ⟨hp, H⟩, fun H => H.2⟩

/-- **Artin's primitive root conjecture for the elements of norm one of imaginary quadratic fields.**
Let P, Q be integers with D = P² - 4Q < 0 and P² ∉ {0, Q, 2Q, 3Q}, and a = α/β = (P + s)/(P - s),
s² = D, α, β the roots of X² - P X + Q: a number of norm one of ℚ(√D) that is not a root of unity (every
such number of every imaginary quadratic field has this form).  The primes p such that
(P + s)/(P - s) is a primitive root modulo p, for a square root s of D modulo p, have a natural
density δ in the primes; δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ], k = ∏ T, where K_k
(`CMField P Q k`) is the splitting field over ℚ of Y^(2k) - (P² - 2Q) Q^(k-1) Y^k + Q^(2k), i.e. the CM
field ℚ(√D, ζ_k, a^(1/k)).  The series ∑_q 1/[K_q : ℚ] over the primes q converges and
δ ≥ 1/2 - ∑_q 1/[K_q : ℚ]. -/
theorem lucas_split_artin (P Q : ℤ) (h1 : P ^ 2 < 4 * Q) (h2 : P ≠ 0) (h3 : P ^ 2 ≠ Q)
    (h4 : P ^ 2 ≠ 2 * Q) (h5 : P ^ 2 ≠ 3 * Q) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank ℚ (CMField P Q (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes => ((Module.finrank ℚ (CMField P Q q) : ℝ))⁻¹) ∧
      1 / 2 - ∑' q : Nat.Primes, ((Module.finrank ℚ (CMField P Q q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧ ∃ s : ZMod p, s ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ∧
        orderOf (((P : ZMod p) + s) * ((P : ZMod p) - s)⁻¹) = p - 1} : Set ℕ).HasDensity δ
        {p | p.Prime} :=
  splitStatement P Q ⟨h1, h2, h3, h4, h5⟩

/-- **Artin's conjecture on the circle, for every rational point that is not a root of unity.**
Let c, d be non-zero integers with c² ≠ d², and the rational point
((c² - d²)/(c² + d²), 2cd/(c² + d²)) of the circle x² + y² = 1 (every rational point off the axes is
of this form, see `circle_rational_point_artin`; it has infinite order).  The primes p such that
this point generates the group of 𝔽_p-points of the circle (every point (x, y) of the circle over 𝔽_p,
as the rotation matrix [x, -y; y, x], is a power of the rotation by the point; the group has
p - (-1/p) elements) have a natural density δ in the primes;
δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ], k = ∏ T, where M_k
(`TorusField (2 * c) (c ^ 2 + d ^ 2) k`) is the splitting field over ℚ of
D_k(X, ℓ²) - 2(c² - d²) ℓ^(k-1), ℓ = c² + d², D_k the Dickson polynomial: the field of the k-division
points of the point, totally real.  ∑_q 1/[M_q : ℚ] over the primes q converges and
δ ≥ 1 - ∑_q 1/[M_q : ℚ].  (This is `lucas_torus_artin` for (P, Q) = (2c, c² + d²), D = -4d².) -/
theorem circle_point_artin (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ 2 ≠ d ^ 2) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T /
          (Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ,
        (!![((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
            -(((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹);
            ((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
            ((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![x, -y; y, x]} : Set ℕ).HasDensity δ
        {p | p.Prime} := by
  have h : NonDeg (2 * c) (c ^ 2 + d ^ 2) := nonDeg_circle c d hc hd hcd
  obtain ⟨δ, hlim, hsum, hlow, hdens⟩ := torusStatement _ _ h
  refine ⟨δ, hlim, hsum, hlow, ?_⟩
  refine densityCongr (TorusSet (2 * c) (c ^ 2 + d ^ 2)) _ (bad (2 * c) (c ^ 2 + d ^ 2)) ?_ δ hdens
  intro p hp hB
  rw [circleSetIff c d hc hd hcd p hp (h.not_dvd_bad_of_lt hB)]
  exact ⟨fun H => ⟨hp, H⟩, fun H => H.2⟩

/-- **Artin's conjecture on the circle, for every rational point** (x, y), x² + y² = 1, other than
(±1, 0), (0, ±1) (the four rational points of finite order).  There are non-zero integers c, d with
c² ≠ d², x = (c² - d²)/(c² + d²), y = 2cd/(c² + d²), and for them the conclusion of
`circle_point_artin`: the primes p such that (x, y) (reduced modulo p; the matrix below is the
rotation by (x, y) modulo p) generates the group of 𝔽_p-points of the circle have a natural density δ
in the primes, δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [M_k : ℚ], k = ∏ T, M_k
(`TorusField (2 * c) (c ^ 2 + d ^ 2) k`) the splitting field over ℚ of
D_k(X, ℓ²) - 2(c² - d²) ℓ^(k-1), ℓ = c² + d², D_k the Dickson polynomial, and
δ ≥ 1 - ∑_q 1/[M_q : ℚ] (a convergent series over the primes q). -/
theorem circle_rational_point_artin (x y : ℚ) (h : x ^ 2 + y ^ 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ c ^ 2 ≠ d ^ 2 ∧
      x = ((c ^ 2 - d ^ 2 : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) ∧
      y = ((2 * c * d : ℤ) : ℚ) / ((c ^ 2 + d ^ 2 : ℤ) : ℚ) ∧
      ∃ δ : ℝ,
        Tendsto (fun N : ℕ => ∑ T ∈ N.primesBelow.powerset,
          (-1 : ℝ) ^ #T /
            (Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
        Summable (fun q : Nat.Primes =>
          ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹) ∧
        1 - ∑' q : Nat.Primes,
          ((Module.finrank ℚ (TorusField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹ ≤ δ ∧
        ({p : ℕ | p.Prime ∧ ∀ u v : ZMod p, u ^ 2 + v ^ 2 = 1 → ∃ j : ℕ,
          (!![((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
              -(((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹);
              ((2 * c * d : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹,
              ((c ^ 2 - d ^ 2 : ℤ) : ZMod p) * ((c ^ 2 + d ^ 2 : ℤ) : ZMod p)⁻¹] :
            Matrix (Fin 2) (Fin 2) (ZMod p)) ^ j = !![u, -v; v, u]} : Set ℕ).HasDensity δ
          {p | p.Prime} := by
  obtain ⟨c, d, hc, hd, hcd, ex, ey⟩ := circleParam x y h hx hy
  exact ⟨c, d, hc, hd, hcd, ex, ey, circle_point_artin c d hc hd hcd⟩

/-- **Artin's primitive root conjecture for the Gaussian numbers of norm one.**  Let c, d be non-zero
integers with c² ≠ d², and a = (c + d i)/(c - d i), a Gaussian number of norm one that is not a root of
unity (every such number is of this form).  The primes p such that (c + d ι)/(c - d ι) is a primitive
root modulo p, for a square root ι of -1 modulo p, have a natural density δ in the primes;
δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [K_k : ℚ], k = ∏ T, where K_k
(`CMField (2 * c) (c ^ 2 + d ^ 2) k`) is the splitting field over ℚ of
Y^(2k) - 2(c² - d²) ℓ^(k-1) Y^k + ℓ^(2k), ℓ = c² + d², i.e. ℚ(i, ζ_k, a^(1/k)).  The series
∑_q 1/[K_q : ℚ] over the primes q converges and δ ≥ 1/2 - ∑_q 1/[K_q : ℚ].
(This is `lucas_split_artin` for (P, Q) = (2c, c² + d²), D = -4d², s = 2dι.) -/
theorem gauss_ratio_artin (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ 2 ≠ d ^ 2) :
    ∃ δ : ℝ,
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T /
          (Module.finrank ℚ (CMField (2 * c) (c ^ 2 + d ^ 2) (∏ q ∈ T, q)) : ℝ)) atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank ℚ (CMField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹) ∧
      1 / 2 - ∑' q : Nat.Primes,
        ((Module.finrank ℚ (CMField (2 * c) (c ^ 2 + d ^ 2) q) : ℝ))⁻¹ ≤ δ ∧
      ({p : ℕ | p.Prime ∧ ∃ ι : ZMod p, ι ^ 2 = -1 ∧
        orderOf (((c : ZMod p) + (d : ZMod p) * ι) * ((c : ZMod p) - (d : ZMod p) * ι)⁻¹) = p - 1} :
        Set ℕ).HasDensity δ {p | p.Prime} := by
  have h : NonDeg (2 * c) (c ^ 2 + d ^ 2) := nonDeg_circle c d hc hd hcd
  obtain ⟨δ, hlim, hsum, hlow, hdens⟩ := splitStatement _ _ h
  refine ⟨δ, hlim, hsum, hlow, ?_⟩
  refine densityCongr (SplitSet (2 * c) (c ^ 2 + d ^ 2)) _ (bad (2 * c) (c ^ 2 + d ^ 2)) ?_ δ hdens
  intro p hp hB
  rw [gaussSetIff c d hc hd hcd p hp (h.not_dvd_bad_of_lt hB)]
  exact ⟨fun H => ⟨hp, H⟩, fun H => H.2⟩

end

end LucasArtin

#print axioms LucasArtin.lucas_torus_artin
#print axioms LucasArtin.lucas_conic_artin
#print axioms LucasArtin.lucas_rank_artin
#print axioms LucasArtin.lucas_split_artin
#print axioms LucasArtin.circle_point_artin
#print axioms LucasArtin.circle_rational_point_artin
#print axioms LucasArtin.gauss_ratio_artin
