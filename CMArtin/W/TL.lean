/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TL: the composition `InertPieces F0 F a B → InertStatement F0 F a`
(piece `InertMain`).  Port of `CMArtin/W/MAIN.lean` (part CMAIN, `CMAIN_main_of_ne_zero`),
1 December 2026: the slots above `p` are the primes `ρ0` of degree one of `F0` that are not split in
`F`, the index is `tidx`, `n p = p + 1`, `w T = 1/(2 [Kum F a (∏ T) : F])`; the statement only keeps
the density (`δ/2` by uniqueness of limits).  No case distinction on `B` (`InertLemmas F0 F a B`
speaks about all `p > B`, also for `B = 0`).
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.InterfacesT
import CMArtin.W.MAINA

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture Artin

namespace CMArtin

noncomputable section
open scoped Classical

variable (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F] [Algebra F0 F] (a : F)

/-- The indices `tidx` of the primes of degree one of `F0` above `p` that are not split in `F`. -/
def TL_idx (p : ℕ) : Multiset ℕ :=
  if p.Prime then CMAIN_ms {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0}
    (fun ρ0 => tidx F0 F a p ρ0.1) else 0

theorem TL_idx_prime (p : ℕ) (hp : p.Prime) :
    TL_idx F0 F a p = CMAIN_ms {ρ0 : 𝓞 F0 →+* ZMod p // ¬ SplitsAt F0 F p ρ0}
      (fun ρ0 => tidx F0 F a p ρ0.1) := by
  unfold TL_idx
  rw [if_pos hp]

/-- The counts of the sieve are the inert counts (exactly, for every `N`). -/
theorem TL_sum_countP (hfin : HomFinite) (Φ : ℕ → ℕ → Prop) [∀ p, DecidablePred (Φ p)] (N : ℕ) :
    ∑ p ∈ N.primesBelow, Multiset.countP (Φ p) (TL_idx F0 F a p) = inertCount F0 F a Φ N := by
  unfold inertCount
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
  haveI : Finite (𝓞 F0 →+* ZMod p) := hfin F0 p hpp
  rw [TL_idx_prime F0 F a p hpp, CMAIN_ms_countP]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun ρ0 : 𝓞 F0 →+* ZMod p => ¬ SplitsAt F0 F p ρ0) (fun ρ0 => Φ p (tidx F0 F a p ρ0)))

theorem TL_idx_card_le (hfin : HomFinite) (hcard : HomCardLe) (p : ℕ) :
    Multiset.card (TL_idx F0 F a p) ≤ Module.finrank ℚ F0 := by
  by_cases hp : p.Prime
  · haveI : Finite (𝓞 F0 →+* ZMod p) := hfin F0 p hp
    rw [TL_idx_prime F0 F a p hp, CMAIN_ms_card]
    exact (Finite.card_subtype_le _).trans (hcard F0 p hp)
  · unfold TL_idx
    rw [if_neg hp]
    simp

theorem TL_idx_mem (hfin : HomFinite) (p : ℕ) (hp : p.Prime) (i : ℕ)
    (hi : i ∈ TL_idx F0 F a p) :
    ∃ ρ0 : 𝓞 F0 →+* ZMod p, ¬ SplitsAt F0 F p ρ0 ∧ tidx F0 F a p ρ0 = i := by
  haveI : Finite (𝓞 F0 →+* ZMod p) := hfin F0 p hp
  rw [TL_idx_prime F0 F a p hp] at hi
  obtain ⟨x, hx⟩ := CMAIN_ms_mem _ _ i hi
  exact ⟨x.1, x.2, hx⟩

/-- The inert primes of degree one of `F0` with `tidx = 1` have density `δ/2`, from the pieces. -/
theorem inertMain (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (B : ℕ) : InertMain F0 F a B := by
  intro P
  obtain ⟨A, C, N₀, hSU⟩ := P.single
  obtain ⟨c₁, hc₁⟩ := P.ord
  have hfin : HomFinite := P.finite
  let S : PairSieve :=
    { idx := TL_idx F0 F a
      n := fun p => p + 1
      m := Module.finrank ℚ F0
      B := B
      w := fun T => 1 / (2 * (Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ))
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
      card_le := TL_idx_card_le F0 F a hfin P.cardLe
      n_le := fun p => le_rfl
      n_pos := fun p _ _ => Nat.succ_pos p
      i_dvd := fun p hp hB i hi => by
        obtain ⟨ρ0, hns, rfl⟩ := TL_idx_mem F0 F a hfin p hp i hi
        exact (P.idx p hp hB ρ0 hns).2.2.2.1
      dens := fun T hT => by
        have h := P.dens _ (KSIEVE_sqfree T hT)
        refine h.congr (fun N => ?_)
        rw [← TL_sum_countP F0 F a hfin]
        simp only [RankArtin.forall_dvd_iff_prod_dvd T hT]
      single := fun N hN q hq => by
        have h := hSU N hN q hq
        rw [mul_one_div, TL_sum_countP F0 F a hfin (fun _ i => q ∣ i)]
        exact h
      u_nonneg := fun q => by
        rcases Nat.eq_zero_or_pos q with h | h
        · simp [h]
        · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      summable := RankArtin.primeSeriesBound.1
      ord := fun z N => by
        refine le_trans ?_ (hc₁ z N)
        rw [← TL_sum_countP F0 F a hfin (fun p i => B < p ∧ p + 1 ≤ z * i)]
        have h1 : ∑ p ∈ N.primesBelow with B < p,
            Multiset.countP (fun i => p + 1 ≤ z * i) (TL_idx F0 F a p) =
            ∑ p ∈ N.primesBelow with B < p,
              Multiset.countP (fun i => B < p ∧ p + 1 ≤ z * i) (TL_idx F0 F a p) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hcp : B < p := (Finset.mem_filter.mp hp).2
          simp only [hcp, true_and]
        have h2 : ∑ p ∈ N.primesBelow with B < p,
            Multiset.countP (fun i => p + 1 ≤ z * i) (TL_idx F0 F a p) ≤
            ∑ p ∈ N.primesBelow,
              Multiset.countP (fun i => B < p ∧ p + 1 ≤ z * i) (TL_idx F0 F a p) := by
          rw [h1]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact_mod_cast h2
      middle := P.middle P.bt P.btNeg (1 / 2) le_rfl (by norm_num) (fun p => p + 1)
        (fun _ => Or.inr rfl) }
  obtain ⟨D, hlev, hdens, -, -⟩ := P.sieve S
  intro δ hδ
  have hlev' : Tendsto S.level atTop (𝓝 (δ / 2)) := by
    refine (hδ.div_const 2).congr (fun y => ?_)
    unfold PairSieve.level
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    show _ = (-1 : ℝ) ^ #T * (1 / (2 * (Module.finrank F (Kum F a (∏ q ∈ T, q)) : ℝ)))
    ring
  have hD : D = δ / 2 := tendsto_nhds_unique hlev hlev'
  rw [← hD]
  refine hdens.congr (fun N => ?_)
  show ((∑ p ∈ N.primesBelow, Multiset.countP (fun i => i = 1) (TL_idx F0 F a p) : ℕ) : ℝ) / _ = _
  rw [TL_sum_countP F0 F a hfin (fun _ i => i = 1)]

end

end CMArtin

#print axioms CMArtin.TL_sum_countP
#print axioms CMArtin.inertMain
