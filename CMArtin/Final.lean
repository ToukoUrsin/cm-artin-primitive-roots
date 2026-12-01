/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CFIN: the final theorems of stage 2, every piece plugged in.

* `cm_artin`: Artin's primitive root conjecture for an element `a` of absolute value `1` at every
  embedding, not a root of unity, of an arbitrary CM (or totally real) field `F`, counted over the
  prime ideals of `F` of degree one.
* `root_artin`, `root_artin_density`: the same in terms of the roots modulo `p` of an irreducible
  integer polynomial all of whose complex roots have absolute value `1`.

Axioms: `LiteratureERH.centralConj_poleRemovedZeta` (the Riemann hypothesis for `ζ_K`, `K` with a
central complex conjugation; a theorem of AxiomMath/erh-totally-real, stated as an axiom in
`CircleArtin/Upstream.lean`), used for the Kummer fields `F(ζ_k, a^(1/k))`.
-/
import Mathlib
import CMArtin.Interfaces
import ArtinPrimitiveRoots.W.BT3
import RankArtin.W.CBT
import RankArtin.W.CBTM
import CircleArtin.W.GZF
import CMArtin.W.PS
import CMArtin.W.HOM
import CMArtin.W.HTH
import CMArtin.W.KUM
import CMArtin.W.RES
import CMArtin.W.FT
import CMArtin.W.FN
import CMArtin.W.FC
import CMArtin.W.DEN
import CMArtin.W.DISCC
import CMArtin.W.DEG
import CMArtin.W.ORD
import CMArtin.W.BD
import CMArtin.W.MAIN
import CMArtin.W.BU
import CMArtin.W.POLY
import CMArtin.W.POLY2

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-! ## Part 1: the index is one iff the residue is a primitive root -/

/-- For a prime `p`: the index is `1` iff the residue of `a` has order `p - 1`. -/
theorem CFIN_idx_eq_one_iff_order (F : Type) [Field F] [NumberField F] (a : F) (p : ℕ)
    (hp : p.Prime) (ρ : 𝓞 F →+* ZMod p) :
    idx F a p ρ = 1 ↔ orderOf (res F a p ρ) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  constructor
  · intro h
    unfold idx at h
    have ho : orderOf (res F a p ρ) ≠ 0 := by
      intro h0
      rw [h0, Nat.div_zero] at h
      exact zero_ne_one h
    have hres : res F a p ρ ≠ 0 := by
      intro h0
      apply ho
      rw [h0, orderOf_eq_zero_iff']
      intro n hn
      rw [zero_pow hn.ne']
      exact zero_ne_one
    obtain ⟨m, hm⟩ : orderOf (res F a p ρ) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hres)
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ho)] at h
    rw [hm, h, mul_one]
  · intro h
    unfold idx
    rw [h, Nat.div_self hp1]

/-- The residue is not `0` only if `a` has a representation `u/v` with `ρ v ≠ 0`. -/
theorem CFIN_exists_of_res_ne_zero (F : Type) [Field F] [NumberField F] (a : F) (p : ℕ)
    (ρ : 𝓞 F →+* ZMod p) (h : res F a p ρ ≠ 0) :
    ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 := by
  by_contra hne
  exact h (by simp only [res, hne, ↓reduceDIte])

/-- **Translation.**  For a prime `p` and a prime ideal of degree one `ρ : 𝓞 F →+* 𝔽_p`: the index
of `a` at `ρ` is `1` iff `a = u/v` with `u, v` integral, `ρ v ≠ 0` and `ρ u / ρ v` a primitive
root modulo `p`. -/
theorem idx_eq_one_iff (F : Type) [Field F] [NumberField F] (a : F) (p : ℕ) (hp : p.Prime)
    (ρ : 𝓞 F →+* ZMod p) :
    idx F a p ρ = 1 ↔ ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧
      orderOf (ρ u * (ρ v)⁻¹) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [CFIN_idx_eq_one_iff_order F a p hp ρ]
  constructor
  · intro h
    have hres : res F a p ρ ≠ 0 := by
      intro h0
      rw [h0] at h
      have h2 : orderOf (0 : ZMod p) = 0 := by
        rw [orderOf_eq_zero_iff']
        intro n hn
        rw [zero_pow hn.ne']
        exact zero_ne_one
      omega
    obtain ⟨u, v, huv, hv⟩ := CFIN_exists_of_res_ne_zero F a p ρ hres
    exact ⟨u, v, huv, hv, by rw [← resSpec F a p hp ρ u v huv hv, h]⟩
  · rintro ⟨u, v, huv, hv, ho⟩
    rw [resSpec F a p hp ρ u v huv hv, ho]

/-! ## Part 2: the theorem -/

/-- All pieces, from the piece `PairBridgeUpper`. -/
theorem CFIN_pieces (F : Type) [Field F] [NumberField F] (a : F)
    (hF : ∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x))
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1)
    (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) (c : ℕ) (hc : Clears F a c)
    (hBU : PairBridgeUpper F a c) : Pieces F a c := by
  have ha0 : a ≠ 0 := CG_ne_zero F a ha
  have hG : KumGalois F a := kumGalois F a
  have hR : KumRoots F a := kumRoots F a ha0
  have hK := kumCentralConj F a hF ha
  have hidx : IdxLemmas F a c := idxLemmas F a ha0 c hc
  have hFC : FibreCount F a c :=
    fibreCount F a c (fibreTorsor F a ha0 c hc hG hR) (fibreNonempty F a ha0 c hc hG hR)
  have hH : HomCountKum F a c := homCountKum F a c homFinite hidx hFC
  exact
    { bt := Artin.weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := pairSieveDensity
      finite := homFinite
      cardLe := homCardLe
      idx := hidx
      ord := pairOrderBound F a c hc ha hnu homFinite homCardLe
      single := hBU (homThetaUpper homQh) homFinite homCardLe CircleArtin.centralConjZeroFree hK hH
        (kumDiscBound' F a ha0 (denomCoprime F a ha0)) (kumDegreeLower F a ha hnu)
      dens := pairBridgeDensity F a c hc.1 homCardLe (homThetaAsymp homQh) homFinite
        CircleArtin.centralConjZeroFree hK hH }

/-- The number of all pairs is asymptotic to the number of primes (`PairDensity` at `k = 1`). -/
theorem CFIN_pairTotal (F : Type) [Field F] [NumberField F] (a : F) (h : PairDensity F a) :
    PairTotal F := by
  have h1 := h 1 squarefree_one
  rw [finrank_kum_one, Nat.cast_one, inv_one] at h1
  refine h1.congr fun N => ?_
  unfold pairCount
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun ρ => one_dvd _)

/-- The explicit form of `Statement F a` together with `PairTotal F`. -/
theorem CFIN_explicit (F : Type) [Field F] [NumberField F] (a : F) (hS : Statement F a)
    (hT : PairTotal F) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p //
          ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧ orderOf (ρ u * (ρ v)⁻¹) = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ, hlev, hsum, hlow, hdens⟩ := hS
  have hcount : ∀ N : ℕ, pairCount F a (fun _ i => i = 1) N =
      ∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p //
        ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧ orderOf (ρ u * (ρ v)⁻¹) = p - 1} := by
    intro N
    unfold pairCount
    refine Finset.sum_congr rfl fun p hp => ?_
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ρ =>
      idx_eq_one_iff F a p (Nat.prime_of_mem_primesBelow hp) ρ)
  have hdens' : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p //
          ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧ orderOf (ρ u * (ρ v)⁻¹) = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) :=
    hdens.congr fun N => by rw [hcount N]
  refine ⟨δ, hdens', hT, hlev, hsum, hlow, ?_, ?_⟩
  · exact ge_of_tendsto' hdens' fun N => by positivity
  · refine le_of_tendsto_of_tendsto' hdens' hT fun N => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.sum_le_sum fun p hp => ?_)
    have : Finite (𝓞 F →+* ZMod p) := homFinite F p (Nat.prime_of_mem_primesBelow hp)
    exact Finite.card_subtype_le _

/-- **Artin's primitive root conjecture for the elements of absolute value one of a CM field, over
the prime ideals of degree one.**

Let `F` be a number field with a central complex conjugation (`hF`: for every `x` there is `y` with
`φ y = conj (φ x)` at every embedding `φ : F → ℂ`; that is, `F` is a CM field or totally real), and
`a ∈ F` with `|φ(a)| = 1` at every embedding (`ha`), not a root of unity (`hnu`).  A prime ideal of
degree one of `F` above the prime `p` is a ring homomorphism `ρ : 𝓞 F →+* ZMod p`.  Say that `a` is
a primitive root at `ρ` if `a = u/v` with `u, v ∈ 𝓞 F`, `ρ v ≠ 0` and `ρ u / ρ v` of order `p - 1`
in `𝔽_p` (this does not depend on `u, v`).  Then there is a real number `δ` such that

* the number of pairs `(p, ρ)`, `p < N`, at which `a` is a primitive root, divided by the number
  `π'(N)` of primes `p < N`, tends to `δ`;
* the number of all pairs `(p, ρ)`, `p < N`, divided by `π'(N)` tends to `1` (so `δ` is the density
  among the prime ideals of degree one);
* `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [F(ζ_k, a^(1/k)) : F]`, `k = ∏ T`, where
  `F(ζ_k, a^(1/k))` is the splitting field of `X^k - a` over `F`;
* `∑_q 1/[F(ζ_q, a^(1/q)) : F]` over the primes `q` converges, and `δ` is at least `1` minus this sum;
* `0 ≤ δ ≤ 1`.

The proof uses the Riemann hypothesis for the Dedekind zeta functions of the fields
`F(ζ_k, a^(1/k))`, which have a central complex conjugation: the upstream theorem
`LiteratureERH.centralConj_poleRemovedZeta` (an axiom here). -/
theorem cm_artin (F : Type) [Field F] [NumberField F] (a : F)
    (hF : ∀ x : F, ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x))
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1)
    (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ : 𝓞 F →+* ZMod p //
          ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧ orderOf (ρ u * (ρ v)⁻¹) = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨c, hc⟩ := clearsExists F a (CG_ne_zero F a ha)
  have hP := CFIN_pieces F a hF ha hnu c hc
    (pairBridgeUpper F a c hc.1 (idxLemmas F a (CG_ne_zero F a ha) c hc))
  exact CFIN_explicit F a (main F a c hP) (CFIN_pairTotal F a hP.dens)

/-! ## Part 3: polynomial forms -/

/-- Ratios whose numerators are sums over the primes of terms that agree at the primes above `B`
have the same limit (the difference of the numerators is bounded, `π'(N) → ∞`). -/
theorem CFIN_ratio_congr (f g : ℕ → ℕ) (B : ℕ) (h : ∀ p : ℕ, p.Prime → B < p → f p = g p) (L : ℝ)
    (hf : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, f p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, g p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 L) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ p ∈ Finset.range (B + 1), |(g p : ℝ) - (f p : ℝ)| := ⟨_, rfl⟩
  have hd : ∀ N : ℕ, |((∑ p ∈ N.primesBelow, g p : ℕ) : ℝ) -
      ((∑ p ∈ N.primesBelow, f p : ℕ) : ℝ)| ≤ K := by
    intro N
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ N.primesBelow, ((g p : ℝ) - (f p : ℝ))|
        ≤ ∑ p ∈ N.primesBelow, |(g p : ℝ) - (f p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ N.primesBelow.filter (fun p => p ≤ B), |(g p : ℝ) - (f p : ℝ)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p hp => ?_
          split_ifs with hpB
          · rfl
          · rw [h p (Nat.prime_of_mem_primesBelow hp) (not_le.mp hpB), sub_self, abs_zero]
      _ ≤ K := by
          rw [hK]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
  have hπ : Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
  have hz : Tendsto (fun N : ℕ => (((∑ p ∈ N.primesBelow, g p : ℕ) : ℝ) -
      ((∑ p ∈ N.primesBelow, f p : ℕ) : ℝ)) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => K / (Nat.primeCounting' N : ℝ)) (fun N => ?_)
      (tendsto_const_nhds.div_atTop hπ)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hd N) (Nat.cast_nonneg _)
  have h2 := hf.add hz
  rw [add_zero] at h2
  refine h2.congr fun N => ?_
  ring

/-- Under a bijection `e` between the homomorphisms `𝓞 F →+* 𝔽_p` and the roots of `f` modulo `p`
with `e ρ = res F a p ρ`: the homomorphisms at which `a` is a primitive root correspond to the
roots that are primitive roots. -/
theorem CFIN_root_card (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X]) (p : ℕ)
    (hp : p.Prime)
    (e : (𝓞 F →+* ZMod p) ≃ {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r})
    (he : ∀ ρ, ((e ρ : ZMod p)) = res F a p ρ) :
    Nat.card {ρ : 𝓞 F →+* ZMod p // ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 ∧
        orderOf (ρ u * (ρ v)⁻¹) = p - 1} =
      Nat.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r ∧ orderOf r = p - 1} := by
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquiv (q := fun r : {r : ZMod p //
      (f.map (Int.castRingHom (ZMod p))).IsRoot r} => orderOf (r : ZMod p) = p - 1) e
    (fun ρ => ?_)).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun r : ZMod p => orderOf r = p - 1))
  rw [← idx_eq_one_iff F a p hp ρ, CFIN_idx_eq_one_iff_order F a p hp ρ, he ρ]

/-- **Artin's conjecture for the roots of a polynomial with all roots on the unit circle (field
form).**  Let `f ∈ ℤ[X]` be irreducible, all of whose complex roots have absolute value `1`, not
dividing any `X^n - 1`, and `F = ℚ(a)` with `f(a) = 0`.  Then there is `δ` such that the number of
pairs `(p, r)`, `p < N` prime, `r ∈ 𝔽_p` a root of `f` modulo `p` that is a primitive root modulo
`p`, divided by the number of primes `p < N`, tends to `δ`; the number of all pairs `(p, r)`,
`r` a root of `f` modulo `p`, divided by the number of primes tends to `1`; and `δ` is the limit of
the inclusion–exclusion sums over the degrees `[F(ζ_k, a^(1/k)) : F]`, with
`1 - ∑_q 1/[F(ζ_q, a^(1/q)) : F] ≤ δ` and `0 ≤ δ ≤ 1`. -/
theorem root_artin (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X]) (h0 : aeval a f = 0)
    (hgen : Algebra.adjoin ℚ {a} = ⊤) (hf : Irreducible f)
    (h1 : ∀ z : ℂ, aeval z f = 0 → ‖z‖ = 1) (hcyc : ∀ n : ℕ, n ≠ 0 → ¬ f ∣ X ^ n - 1) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r ∧ orderOf r = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨hF, ha⟩ := polyField F a f h0 hgen hf.ne_zero h1
  have hnu := poly_not_root_of_unity F a f h0 hf hcyc
  obtain ⟨δ, hd, ht, hl, hs, hlow, hδ0, hδ1⟩ := cm_artin F a hF ha hnu
  obtain ⟨B, hB⟩ := polyHomRoots F a f h0 hgen hf
  refine ⟨δ, ?_, ?_, hl, hs, hlow, hδ0, hδ1⟩
  · refine CFIN_ratio_congr _ _ B (fun p hp hBp => ?_) δ hd
    obtain ⟨e, he⟩ := hB p hp hBp
    exact CFIN_root_card F a f p hp e he
  · refine CFIN_ratio_congr _ _ B (fun p hp hBp => ?_) 1 ht
    obtain ⟨e, -⟩ := hB p hp hBp
    exact Nat.card_congr e

/-- `AdjoinRoot g` is a number field generated by its root, for `g ∈ ℚ[X]` irreducible. -/
theorem CFIN_adjoinRoot (g : ℚ[X]) [Fact (Irreducible g)] :
    NumberField (AdjoinRoot g) ∧ Algebra.adjoin ℚ {AdjoinRoot.root g} = ⊤ := by
  have hg : Irreducible g := Fact.out
  have key : ∀ alg : Algebra ℚ (AdjoinRoot g), @Module.Finite ℚ (AdjoinRoot g) _ _ alg.toModule →
      @Algebra.adjoin ℚ (AdjoinRoot g) _ _ alg {AdjoinRoot.root g} = ⊤ →
      NumberField (AdjoinRoot g) ∧ Algebra.adjoin ℚ {AdjoinRoot.root g} = ⊤ := by
    intro alg h1 h2
    obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact ⟨{ to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot g)).injective
             to_finiteDimensional := h1 }, h2⟩
  exact key _ (AdjoinRoot.powerBasis hg.ne_zero).finite AdjoinRoot.adjoinRoot_eq_top

/-- **Artin's conjecture for the roots of a polynomial with all roots on the unit circle.**  Let
`f ∈ ℤ[X]` be irreducible and not constant, all of whose complex roots have absolute value `1`, not
dividing any `X^n - 1` (`f` is not cyclotomic).  Then the number of pairs `(p, r)`, `p < N` prime,
`r ∈ 𝔽_p` a root of `f` modulo `p` that is a primitive root modulo `p`, divided by the number of
primes `p < N`, tends to a limit `δ ∈ [0, 1]`; the number of all pairs `(p, r)`, `r` a root of `f`
modulo `p`, divided by the number of primes tends to `1`.  (`hd` is needed: for `f` a constant
prime `ℓ` the second count is `ℓ` for all `N > ℓ`, and the ratio tends to `0`.) -/
theorem root_artin_density (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (h1 : ∀ z : ℂ, aeval z f = 0 → ‖z‖ = 1) (hcyc : ∀ n : ℕ, n ≠ 0 → ¬ f ∣ X ^ n - 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r ∧ orderOf r = p - 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {r : ZMod p //
          (f.map (Int.castRingHom (ZMod p))).IsRoot r} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) := by
  have hprim : f.IsPrimitive := hf.isPrimitive hd
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hf
  have : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨hirr⟩
  obtain ⟨hNF, hgen⟩ := CFIN_adjoinRoot (f.map (Int.castRingHom ℚ))
  have h0 : aeval (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) f = 0 := by
    rw [aeval_def, show algebraMap ℤ (AdjoinRoot (f.map (Int.castRingHom ℚ))) =
      (AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Int.castRingHom ℚ) from
      RingHom.ext_int _ _, ← eval₂_map]
    exact AdjoinRoot.eval₂_root _
  obtain ⟨δ, a1, a2, -, -, -, a6, a7⟩ :=
    root_artin (AdjoinRoot (f.map (Int.castRingHom ℚ)))
      (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) f h0 hgen hf h1 hcyc
  exact ⟨δ, a6, a7, a1, a2⟩

end

end CMArtin

#print axioms CMArtin.idx_eq_one_iff
#print axioms CMArtin.cm_artin
#print axioms CMArtin.root_artin
#print axioms CMArtin.root_artin_density
