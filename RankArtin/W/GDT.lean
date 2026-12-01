/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
`GenDensityTranslation`: `GenSet S` has density `D` in the primes iff
`#{p < N : gindex S p = 1} / π'(N) → D`, for `0 ∉ S`.

The hypothesis `0 ∉ S` is needed: the first version of the interface statement had no such
hypothesis and was false for `S = {0, 2}` (see `RankArtin/W/GDTX.lean`); the interface was corrected
on 30 November 2026.
-/
import Mathlib
import RankArtin.Interfaces

open Filter Finset
open scoped Topology

namespace RankArtin

open scoped Classical

/-- `GenDensityTranslation` restricted to the sets `S` with `0 ∉ S`. -/
def GenDensityTranslationNZ : Prop :=
  GIndexLemmas → ∀ (S : Finset ℕ) (D : ℝ), 0 ∉ S → ((GenSet S).HasDensity D {p | p.Prime} ↔
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | gindex S p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D))

lemma GDT_partialDensity (S : Finset ℕ) (N : ℕ) :
    (GenSet S).partialDensity {p | p.Prime} N =
      (#{p ∈ N.primesBelow | p ∈ GenSet S} : ℝ) / (Nat.primeCounting' N : ℝ) := by
  simp only [Set.partialDensity]
  have h1 : ({p | p.Prime} ∩ Set.Iio N : Set ℕ) = ↑N.primesBelow := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  rw [h1, Set.ncard_coe_finset, Nat.primesBelow_card_eq_primeCounting']
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, coe_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hg, hp⟩, hN⟩
    exact ⟨⟨hN, hp⟩, hg⟩
  · rintro ⟨⟨hN, hp⟩, hg⟩
    exact ⟨⟨hg, hp⟩, hN⟩

lemma GDT_card_le (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (B N : ℕ) (h : ∀ p, p.Prime → B < p → P p → Q p) :
    #{p ∈ N.primesBelow | P p} ≤ #{p ∈ N.primesBelow | Q p} + (B + 1) := by
  calc #{p ∈ N.primesBelow | P p} ≤ #({p ∈ N.primesBelow | Q p} ∪ Finset.range (B + 1)) := by
        refine card_le_card fun p hp => ?_
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        by_cases hB : B < p
        · exact Or.inl ⟨hp.1, h p (Nat.prime_of_mem_primesBelow hp.1) hB hp.2⟩
        · exact Or.inr (by omega)
    _ ≤ #{p ∈ N.primesBelow | Q p} + (B + 1) :=
        (card_union_le _ _).trans (by rw [Finset.card_range])

theorem genDensityTranslation : GenDensityTranslation := by
  intro hG S D h0
  unfold Set.HasDensity
  have hiff : ∀ p : ℕ, p.Prime → S.sup id < p → (p ∈ GenSet S ↔ gindex S p = 1) := by
    intro p hp hB
    have hnd : ∀ ℓ ∈ S, ¬ p ∣ ℓ := fun ℓ hℓ hd => by
      have h1 : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
      have h2 : ℓ ≠ 0 := fun h => h0 (h ▸ hℓ)
      have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) hd
      omega
    rw [(hG S p hp hnd).2.1]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  apply tendsto_iff_of_dist
  have hπ : Tendsto (fun N : ℕ => ((S.sup id + 1 : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ))
      atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting') _
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hπ
  rw [GDT_partialDensity, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.primeCounting' N : ℝ) from Nat.cast_nonneg _)]
  have h1 := GDT_card_le (fun p => p ∈ GenSet S) (fun p => gindex S p = 1) (S.sup id) N
    (fun p hp hB => (hiff p hp hB).1)
  have h2 := GDT_card_le (fun p => gindex S p = 1) (fun p => p ∈ GenSet S) (S.sup id) N
    (fun p hp hB => (hiff p hp hB).2)
  have h1' : (#{p ∈ N.primesBelow | p ∈ GenSet S} : ℝ) ≤
      (#{p ∈ N.primesBelow | gindex S p = 1} : ℝ) + ((S.sup id + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (#{p ∈ N.primesBelow | gindex S p = 1} : ℝ) ≤
      (#{p ∈ N.primesBelow | p ∈ GenSet S} : ℝ) + ((S.sup id + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : |(#{p ∈ N.primesBelow | p ∈ GenSet S} : ℝ) -
      (#{p ∈ N.primesBelow | gindex S p = 1} : ℝ)| ≤ ((S.sup id + 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

end RankArtin

#print axioms RankArtin.genDensityTranslation
