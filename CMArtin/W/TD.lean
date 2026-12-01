/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`CMArtin.TD_discr_le`, `CMArtin.mkumDisc` (part TD, 1 December 2026): the absolute discriminant
of a subfield of a number field is at most that of the field; instance `MKum F0 F a k ⊆ Kum F a k`.
From Mathlib's `NumberField.discr_dvd_discr` (the tower formula
`|d_K| = N(𝔡_(K/M)) |d_M| ^ [K : M]`) and `d_K ≠ 0`.
-/
import Mathlib
import CMArtin.Interfaces
import CMArtin.InterfacesT

open NumberField

namespace CMArtin

/-- `|d_M| ≤ |d_K|` for number fields `M ⊆ K`: `d_M ∣ d_K` and `d_K ≠ 0`. -/
theorem TD_discr_le (M K : Type) [Field M] [NumberField M] [Field K] [NumberField K]
    [Algebra M K] :
    (NumberField.discr M).natAbs ≤ (NumberField.discr K).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
    (Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr M K))

/-- The discriminant of the maximal real subfield of `Kum F a k` is at most that of `Kum F a k`
(the last clause of `MKumFacts`). -/
theorem mkumDisc (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) :
    ∀ k : ℕ, k ≠ 0 →
      (NumberField.discr (MKum F0 F a k)).natAbs ≤ (NumberField.discr (Kum F a k)).natAbs :=
  fun k _ => TD_discr_le (MKum F0 F a k) (Kum F a k)

end CMArtin

#print axioms CMArtin.TD_discr_le
#print axioms CMArtin.mkumDisc
