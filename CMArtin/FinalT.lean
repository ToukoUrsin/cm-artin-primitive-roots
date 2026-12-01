/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TM: the final theorem of stage 3, every piece plugged in.

* `torus_artin`: Artin's conjecture for the norm-one torus of a CM field `F` over its maximal totally
  real subfield `F0`, counted over the primes of degree one of `F0`.

Axioms: `LiteratureERH.centralConj_poleRemovedZeta` (the Riemann hypothesis for `ζ_K`, `K` with a
central complex conjugation; a theorem of AxiomMath/erh-totally-real, stated as an axiom in
`CircleArtin/Upstream.lean`), used for the Kummer fields `F(ζ_k, a^(1/k))` and their maximal real
subfields.
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.InterfacesT
import CMArtin.Final
import CMArtin.W.TA
import CMArtin.W.TC
import CMArtin.W.TD
import CMArtin.W.TE
import CMArtin.W.TS
import CMArtin.W.TO
import CMArtin.W.TF1
import CMArtin.W.TF2
import CMArtin.W.TG
import CMArtin.W.TH
import CMArtin.W.TI
import CMArtin.W.TJ
import CMArtin.W.TK
import CMArtin.W.TL

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-! ## Part 1: small lemmas on counts -/

theorem TM_div_eq_one {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) : n / d = 1 ↔ d = n := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left _ hd0]
  constructor
  · rintro rfl
    rw [mul_one]
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_one]; exact h.symm)

theorem TM_card_split {β : Type*} [Finite β] (P X : β → Prop) :
    Nat.card {b : β // X b} =
      Nat.card {b : β // P b ∧ X b} + Nat.card {b : β // ¬ P b ∧ X b} := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)).trans
    (TH_card_or (fun b => P b ∧ X b) (fun b => ¬ P b ∧ X b) (fun b h1 h2 => h2.1 h1.1))
  exact ⟨fun hx => (em (P b)).elim (fun hp => Or.inl ⟨hp, hx⟩) (fun hp => Or.inr ⟨hp, hx⟩),
    fun h => h.elim (fun h => h.2) (fun h => h.2)⟩

theorem TM_card_total {β : Type*} [Finite β] (P : β → Prop) :
    Nat.card β = Nat.card {b : β // P b} + Nat.card {b : β // ¬ P b} := by
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl P)).symm

/-- If `2 s(p) = g(p)` for the primes `p > B` and `∑ g / π' → L`, then `∑ s / π' → L/2`. -/
theorem TM_half (s g : ℕ → ℕ) (B : ℕ) (h : ∀ p : ℕ, p.Prime → B < p → 2 * s p = g p) (L : ℝ)
    (hg : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, g p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, s p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (L / 2)) := by
  have h1 := CFIN_ratio_congr g (fun p => 2 * s p) B (fun p hp hB => (h p hp hB).symm) L hg
  refine (h1.div_const 2).congr fun N => ?_
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- Limits of ratios add. -/
theorem TM_add (f g t : ℕ → ℕ) (h : ∀ p : ℕ, p.Prime → t p = f p + g p) (L1 L2 : ℝ)
    (hf : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, f p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 L1))
    (hg : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, g p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 L2)) :
    Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, t p : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (L1 + L2)) := by
  refine (hf.add hg).congr fun N => ?_
  rw [← add_div, ← Nat.cast_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun p hp => (h p (Nat.prime_of_mem_primesBelow hp)).symm

/-! ## Part 2: the pieces of stage 3 -/

variable (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F] (a : F)

/-- All pieces of stage 3 at one bound `B` (the maximum of the bounds of the pieces). -/
theorem TM_pieces (h : CMData F0 F a) (c : ℕ) (hc : Clears F a c) (hPD : PairDensity F a) :
    ∃ B : ℕ, c ≤ B ∧ InertLemmas F0 F a B ∧ SplitHalf F0 F a B ∧ SplitOrder F0 F a B ∧
      InertDensity F0 F a ∧ InertStatement F0 F a := by
  have ha0 : a ≠ 0 := CG_ne_zero F a h.norm
  have hC : ConjF F0 F a := conjF F0 F a h
  have hK : KumConj0 F0 F a := kumConj0 F0 F a h
  have hMF : MKumFacts F0 F a := mkumFacts F0 F a h hK (mkumDisc F0 F a)
  have hI := inertLemmas F0 F a h hC c hc
  obtain ⟨B1, hB1c, hSL⟩ := splitLemmas F0 F a h hC c hc
  obtain ⟨B2, -, hSO⟩ := splitOrder F0 F a h hC c hc
  obtain ⟨B3, -, hIf⟩ := fibreMIf F0 F a h hC hK c hc hI
  obtain ⟨B4, -, hOnly⟩ := fibreMOnlyIf F0 F a h hC hK c hc hI
  obtain ⟨B5, -, hFree⟩ := mFree F0 F a h hC hK c hc
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = max B1 (max B2 (max B3 (max B4 B5))) := ⟨_, rfl⟩
  have h1 : B1 ≤ B := by rw [hB]; exact le_max_left _ _
  have h2 : B2 ≤ B := by
    rw [hB]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h3 : B3 ≤ B := by
    rw [hB]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : B4 ≤ B := by
    rw [hB]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have h5 : B5 ≤ B := by
    rw [hB]
    exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hcB : c ≤ B := hB1c.trans h1
  have hIL : InertLemmas F0 F a B := hI B hcB
  have hSH : SplitHalf F0 F a B := splitHalf F0 F a B (hSL B h1) homFinite
  have hHC : HomCountM F0 F a B :=
    homCountM F0 F a h hMF B (hIf B h3) (hOnly B h4) (hFree B h5) homFinite
  have hDens : InertDensity F0 F a :=
    inertBridgeDensity F0 F a B (homThetaAsymp homQh) homFinite homCardLe
      CircleArtin.centralConjZeroFree hMF hHC hSH hPD
  have hUp : InertSingleUpper F0 F a :=
    inertBridgeUpper F0 F a B (homThetaUpper homQh) homFinite homCardLe
      CircleArtin.centralConjZeroFree hMF hHC (kumDiscBound' F a ha0 (denomCoprime F a ha0))
      (kumDegreeLower F a h.norm h.nu) hIL
  have hP : InertPieces F0 F a B :=
    { bt := Artin.weakBrunTitchmarsh
      btNeg := RankArtin.weakBrunTitchmarshNeg
      middle := RankArtin.middleFromBT5
      sieve := pairSieveDensity
      finite := homFinite
      cardLe := homCardLe
      idx := hIL
      ord := inertOrderBound F0 F a h c hc homFinite homCardLe B hcB
      single := hUp
      dens := hDens }
  exact ⟨B, hcB, hIL, hSH, hSO B h2, hDens, inertMain F0 F a B hP⟩

/-! ## Part 3: the counts at one prime -/

/-- At an inert prime `p > B`: index `1` iff the residue has order `p + 1`. -/
theorem TM_inert_card (B : ℕ) (hIL : InertLemmas F0 F a B) (p : ℕ) (hp : p.Prime) (hBp : B < p) :
    Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0 ∧ tidx F0 F a p ρ0 = 1} =
      Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 => and_congr_right fun hns => ?_)
  obtain ⟨-, -, hpow, -, -⟩ := hIL p hp hBp ρ0 hns
  unfold tidx
  exact TM_div_eq_one (orderOf_dvd_of_pow_eq_one hpow) (Nat.succ_pos p)

/-- At `p > B`: twice the number of split `ρ0` with residue of order `p - 1` is the number of
`ρ` of index `1`. -/
theorem TM_split_card (B : ℕ) (hSH : SplitHalf F0 F a B) (hSO : SplitOrder F0 F a B) (p : ℕ)
    (hp : p.Prime) (hBp : B < p) :
    2 * Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p - 1} =
      Nat.card {ρ : 𝓞 F →+* ZMod p // idx F a p ρ = 1} := by
  have h2 : 2 * Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ idx F a p ρ = 1} =
      Nat.card {ρ : 𝓞 F →+* ZMod p // idx F a p ρ = 1} := hSH (fun i => i = 1) p hp hBp
  rw [← h2]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 => ?_)
  constructor
  · rintro ⟨⟨ρ, rfl⟩, ho⟩
    refine ⟨ρ, rfl, (CFIN_idx_eq_one_iff_order F a p hp ρ).mpr ?_⟩
    rw [← hSO p hp hBp ρ]
    exact ho
  · rintro ⟨ρ, rfl, hi⟩
    refine ⟨⟨ρ, rfl⟩, ?_⟩
    rw [hSO p hp hBp ρ]
    exact (CFIN_idx_eq_one_iff_order F a p hp ρ).mp hi

/-- At `p > B`: twice the number of split `ρ0` is the number of all `ρ`. -/
theorem TM_split_total (B : ℕ) (hSH : SplitHalf F0 F a B) (p : ℕ) (hp : p.Prime) (hBp : B < p) :
    2 * Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // SplitsAt F0 F p ρ0} =
      Nat.card (𝓞 F →+* ZMod p) := by
  have h2 : 2 * Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ∃ ρ : 𝓞 F →+* ZMod p, ρ.comp (algebraMap (𝓞 F0) (𝓞 F)) = ρ0 ∧ True} =
      Nat.card {ρ : 𝓞 F →+* ZMod p // True} := hSH (fun _ => True) p hp hBp
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : 𝓞 F →+* ZMod p => trivial)] at h2
  rw [← h2]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 => ?_)
  exact ⟨fun ⟨ρ, h⟩ => ⟨ρ, h, trivial⟩, fun ⟨ρ, h, _⟩ => ⟨ρ, h⟩⟩

/-- The torus count at a prime: split part plus inert part. -/
theorem TM_torus_card (p : ℕ) (hp : p.Prime) :
    Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1} =
      Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p - 1} +
        Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1} := by
  have : Finite (𝓞 F0 →+* ZMod p) := homFinite F0 p hp
  rw [TM_card_split (fun ρ0 : 𝓞 F0 →+* ZMod p => SplitsAt F0 F p ρ0)
    (fun ρ0 : 𝓞 F0 →+* ZMod p =>
      orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1)]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 =>
      and_congr_right fun hs => by rw [if_pos hs])
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 =>
      and_congr_right fun hs => by rw [if_neg hs])

/-! ## Part 4: the theorem -/

/-- **Artin's conjecture for the norm-one torus of a CM field, over the primes of degree one of its
totally real subfield.**

Let `F` be a CM field, `F0 ⊂ F` its maximal totally real subfield, and `a ∈ F` of absolute value
`1` at every embedding, not a root of unity (`h : CMData F0 F a`: `[F : F0] = 2`, `F0` is real at
every embedding of `F`, complex conjugation on `F` does not depend on the embedding, `|φ(a)| = 1`
for all `φ : F → ℂ`, `a^n ≠ 1` for `n ≠ 0`).  A prime `𝔭` of degree one of `F0` above the prime
`p` is a ring homomorphism `ρ0 : 𝓞 F0 →+* ZMod p` (`𝔭 = ker ρ0`).  `𝓞 F/𝔭𝓞 F` has `p²` elements;
`𝔭` is split (`SplitsAt F0 F p ρ0`) if some `ρ : 𝓞 F →+* ZMod p` restricts to `ρ0`, and then (for
large `p`) the group of norm-one elements of `𝓞 F/𝔭𝓞 F ≅ 𝔽_p × 𝔽_p` is cyclic of order `p - 1`;
otherwise (`𝔭` inert) `𝓞 F/𝔭𝓞 F = 𝔽_(p²)` and that group is cyclic of order `p + 1`.  These are the
`𝔽_𝔭`-points of the norm-one torus of `F/F0`, and `resQ F0 F a p ρ0`, the residue of `a` in
`𝓞 F/𝔭𝓞 F`, lies in it.  Say that `a` generates the torus at `ρ0` if the order of the residue is
`p - 1` (split) resp. `p + 1` (not split).  Then there is a real number `δ` such that

* the number of pairs `(p, ρ0)`, `p < N`, at which `a` generates the torus, divided by the number
  `π'(N)` of primes `p < N`, tends to `δ`;
* the number of those among them that are not split (residue of order `p + 1`), divided by
  `π'(N)`, tends to `δ/2` (so the split ones also have density `δ/2`);
* the number of all pairs `(p, ρ0)`, `p < N`, with `ρ0` not split, divided by `π'(N)`, tends to
  `1/2`;
* the number of all pairs `(p, ρ0)`, `p < N`, divided by `π'(N)` tends to `1` (so `δ` is the density
  among the primes of degree one of `F0`);
* `δ = lim_y ∑_{T ⊆ primes < y} (-1)^{|T|} / [F(ζ_k, a^(1/k)) : F]`, `k = ∏ T`, where
  `F(ζ_k, a^(1/k))` is the splitting field of `X^k - a` over `F` (the same `δ` as in `cm_artin`);
* `∑_q 1/[F(ζ_q, a^(1/q)) : F]` over the primes `q` converges, and `δ` is at least `1` minus this sum;
* `0 ≤ δ ≤ 1`.

The proof uses the Riemann hypothesis for the Dedekind zeta functions of the fields
`F(ζ_k, a^(1/k))` and of their maximal totally real subfields, all of which have a central complex
conjugation: the upstream theorem `LiteratureERH.centralConj_poleRemovedZeta` (an axiom here). -/
theorem torus_artin (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F]
    (a : F) (h : CMData F0 F a) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0} : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F0 →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1 := by
  -- stage 2
  have ha0 : a ≠ 0 := CG_ne_zero F a h.norm
  obtain ⟨c, hc⟩ := clearsExists F a ha0
  have hP := CFIN_pieces F a h.conj h.norm h.nu c hc
    (pairBridgeUpper F a c hc.1 (idxLemmas F a ha0 c hc))
  have hT : PairTotal F := CFIN_pairTotal F a hP.dens
  obtain ⟨δ, hlev, hsum, hlow, hdens⟩ := main F a c hP
  -- stage 3
  obtain ⟨B, -, hIL, hSH, hSO, hID, hIS⟩ := TM_pieces F0 F a h c hc hP.dens
  -- clause 2: inert, order p + 1
  have L2 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1} : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2)) :=
    CFIN_ratio_congr
      (fun p => Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0 ∧ tidx F0 F a p ρ0 = 1})
      (fun p => Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ¬ SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p + 1}) B
      (fun p hp hBp => TM_inert_card F0 F a B hIL p hp hBp) (δ / 2) (hIS δ hlev)
  -- split, order p - 1
  have S1 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p - 1} : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2)) :=
    TM_half
      (fun p => Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        SplitsAt F0 F p ρ0 ∧ orderOf (resQ F0 F a p ρ0) = p - 1})
      (fun p => Nat.card {ρ : 𝓞 F →+* ZMod p // idx F a p ρ = 1}) B
      (fun p hp hBp => TM_split_card F0 F a B hSH hSO p hp hBp) δ hdens
  -- clause 1
  have L1 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1} : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) := by
    have h12 := TM_add _ _
      (fun p => Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        orderOf (resQ F0 F a p ρ0) = if SplitsAt F0 F p ρ0 then p - 1 else p + 1})
      (fun p hp => TM_torus_card F0 F a p hp) _ _ S1 L2
    rwa [add_halves] at h12
  -- clause 3: all inert
  have L3 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      ¬ SplitsAt F0 F p ρ0} : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h3 := hID 1 squarefree_one
    rw [finrank_kum_one, Nat.cast_one, mul_one] at h3
    refine h3.congr fun N => ?_
    unfold inertCount
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ρ0 => and_iff_left (one_dvd _))
  -- all split
  have S0 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
      SplitsAt F0 F p ρ0} : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / 2)) :=
    TM_half
      (fun p => Nat.card {ρ0 : 𝓞 F0 →+* ZMod p // SplitsAt F0 F p ρ0})
      (fun p => Nat.card (𝓞 F →+* ZMod p)) B
      (fun p hp hBp => TM_split_total F0 F a B hSH p hp hBp) 1 hT
  -- clause 4
  have L4 : Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 F0 →+* ZMod p) : ℕ) : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) := by
    have h04 := TM_add _ _ (fun p => Nat.card (𝓞 F0 →+* ZMod p))
      (fun p hp => by
        have : Finite (𝓞 F0 →+* ZMod p) := homFinite F0 p hp
        exact TM_card_total (fun ρ0 : 𝓞 F0 →+* ZMod p => SplitsAt F0 F p ρ0)) _ _ S0 L3
    rwa [add_halves] at h04
  refine ⟨δ, L1, L2, L3, L4, hlev, hsum, hlow, ?_, ?_⟩
  · exact ge_of_tendsto' L1 fun N => by positivity
  · refine le_of_tendsto_of_tendsto' L1 L4 fun N => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.sum_le_sum fun p hp => ?_)
    have : Finite (𝓞 F0 →+* ZMod p) := homFinite F0 p (Nat.prime_of_mem_primesBelow hp)
    exact Finite.card_subtype_le _

end

end CMArtin

#print axioms CMArtin.torus_artin
