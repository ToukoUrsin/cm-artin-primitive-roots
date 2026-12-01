/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 30 November 2026 (part CORD): the proof of `RankArtin.genDensityTranslation`
(RankArtin/W/GDT.lean) was adapted from `(ZMod p)ˣ` to the rotation `rot p` of the circle
(`CircleArtin/W/CORD.lean`).
Changed 30 November 2026 (part GBRIDGE): `circleDensityTranslation` adapted from `CircleSet` to
`GaussSet`; new: the comparison of `orderOf (rot p)` with the order of `(3 + 4ι)/5` in `ZMod p`.
Changed 30 November 2026 (part PSPLIT): port of CircleArtin/W/GDT.lean to the parameters
`(m, n)`.
Changed 1 December 2026 (part LTRANS): port of `circleDensityTranslation` (PiArtin/W/ORD.lean)
and `gaussSetTranslation` (PiArtin/W/GDT.lean) to the parameters `(P, Q)`:
`p % 4 = 1 ↦ IsSquare (D : ZMod p)`, `(m + nι)/(m - nι) ↦ (P + s)/(P - s)`, `s² = D`;
new: the general statement `densityCongr`.
-/
/-
TRANS: `LucasArtin.densityCongr`, `LucasArtin.torusDensityTranslation`,
`LucasArtin.splitSetTranslation`.

* Two sets of primes that agree above `B` have counting functions that differ by at most `B + 1`,
  so they have the same density relative to the primes (`PiArtin.PSPLIT_density_iff`, used twice).
* For a prime `p ∤ bad P Q` and `s ∈ 𝔽_p` with `s² = D`: `rot P Q p ^ j = 1 ↔
  ((P + s)/(P - s))^j = 1` for all `j` (`ROOTS_rot_pow_eq_one_iff_div`, part LROOTS), so the two
  orders agree; `∃ s, s² = D` is `IsSquare D`, and then `tcard P Q p = p - 1`.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.ROOTSA
import PiArtin.W.ORD

open Filter Finset
open scoped Topology

namespace LucasArtin

open scoped Classical

/-- Two sets of primes that agree above `B` have the same density relative to the primes. -/
theorem densityCongr : DensityCongr := by
  intro S S' B hiff D hS
  have h1 := (PiArtin.PSPLIT_density_iff S (fun p => p ∈ S') B hiff D).1 hS
  exact (PiArtin.PSPLIT_density_iff S' (fun p => p ∈ S') 0 (fun p _ _ => Iff.rfl) D).2 h1

theorem torusDensityTranslation (P Q : ℤ) (h : NonDeg P Q) : TorusDensityTranslation P Q := by
  intro hC D
  refine PiArtin.PSPLIT_density_iff (TorusSet P Q) (fun p => tindex P Q p = 1) (bad P Q) ?_ D
  intro p hp hB
  rw [(hC p hp (h.not_dvd_bad_of_lt hB)).2.1]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨hp, h1⟩⟩

/-- `rot P Q p` and `(P + s)/(P - s)`, `s² = D` in `ZMod p`, have the same order. -/
theorem LTRANS_orderOf_eq (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} [Fact p.Prime]
    (hpb : ¬ p ∣ bad P Q) (s : ZMod p) (hs : s ^ 2 = ((disc P Q : ℤ) : ZMod p)) :
    orderOf (rot P Q p) = orderOf (((P : ZMod p) + s) * ((P : ZMod p) - s)⁻¹) := by
  rw [orderOf_eq_orderOf_iff]
  intro j
  exact ROOTS_rot_pow_eq_one_iff_div P Q h hpb s hs j

/-- For primes `p ∤ bad P Q`: `(P + s)/(P - s)` is a primitive root modulo `p` for a square root
`s` of `D` iff `D` is a square modulo `p` and `a` generates the group of points of the torus. -/
theorem LTRANS_mem_splitSet_iff (P Q : ℤ) (h : NonDeg P Q) (hC : TIndexLemmas P Q) {p : ℕ}
    (hp : p.Prime) (hpb : ¬ p ∣ bad P Q) :
    p ∈ SplitSet P Q ↔ IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1 := by
  have := Fact.mk hp
  have hC2 := (hC p hp hpb).2.1
  constructor
  · rintro ⟨-, s, hs, hord⟩
    have hs' : s ^ 2 = ((disc P Q : ℤ) : ZMod p) := hs
    have hsq : IsSquare ((disc P Q : ℤ) : ZMod p) := ⟨s, by rw [← hs', pow_two]⟩
    have hcc : tcard P Q p = p - 1 := by simp [tcard, hsq]
    refine ⟨hsq, hC2.2 ?_⟩
    rw [LTRANS_orderOf_eq P Q h hpb s hs', hord, hcc]
  · rintro ⟨hsq, h1⟩
    have hcc : tcard P Q p = p - 1 := by simp [tcard, hsq]
    obtain ⟨s, hs⟩ := hsq
    have hs' : s ^ 2 = ((disc P Q : ℤ) : ZMod p) := by rw [pow_two, ← hs]
    refine ⟨hp, s, hs', ?_⟩
    rw [← LTRANS_orderOf_eq P Q h hpb s hs', hC2.1 h1, hcc]

theorem splitSetTranslation (P Q : ℤ) (h : NonDeg P Q) : SplitSetTranslation P Q := by
  intro hC D
  refine PiArtin.PSPLIT_density_iff (SplitSet P Q)
    (fun p => IsSquare ((disc P Q : ℤ) : ZMod p) ∧ tindex P Q p = 1) (bad P Q) ?_ D
  intro p hp hB
  exact LTRANS_mem_splitSet_iff P Q h hC hp (h.not_dvd_bad_of_lt hB)

end LucasArtin

#print axioms LucasArtin.densityCongr
#print axioms LucasArtin.torusDensityTranslation
#print axioms LucasArtin.splitSetTranslation
