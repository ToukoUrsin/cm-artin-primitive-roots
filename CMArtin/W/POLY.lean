/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CPOLY: the polynomial form, part 1.  `CMArtin.polyField` (piece PolyField),
`CMArtin.poly_not_root_of_unity`, and the divisibility lemma `CPOLY_dvd_of_aeval_eq_zero`
(an irreducible integer polynomial with a root `a` in a field of characteristic zero divides every
integer polynomial vanishing at `a`).
-/
import CMArtin.Interfaces

open Polynomial NumberField

namespace CMArtin

/-- An irreducible `f : ℤ[X]` with a root `a` in a field of characteristic `0` divides every
integer polynomial vanishing at `a` (Gauss's lemma). -/
theorem CPOLY_dvd_of_aeval_eq_zero {F : Type} [Field F] [CharZero F] (a : F) (f h : ℤ[X])
    (h0 : aeval a f = 0) (hirr : Irreducible f) (hh : aeval a h = 0) : f ∣ h := by
  have hdeg : f.natDegree ≠ 0 := by
    intro hd
    rw [natDegree_eq_zero] at hd
    obtain ⟨c, rfl⟩ := hd
    rw [aeval_C] at h0
    have hc : c = 0 := by simpa using h0
    subst hc
    exact hirr.ne_zero (by simp)
  have hprim : f.IsPrimitive := hirr.isPrimitive hdeg
  have hfQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have h0Q : aeval a (f.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, h0]
  have hhQ : aeval a (h.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, hh]
  have h1 : f.map (algebraMap ℤ ℚ) ∣ minpoly ℚ a :=
    Dvd.intro _ (minpoly.eq_of_irreducible hfQ h0Q)
  have h2 : f.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := h1.trans (minpoly.dvd ℚ a hhQ)
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f h hprim).mpr h2

/-- `F = ℚ(a)`, `a` a root of `f ≠ 0` all of whose complex roots have absolute value `1`: then
complex conjugation on `F` does not depend on the embedding, and `|φ a| = 1` for all `φ`. -/
theorem polyField (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X]) : PolyField F a f := by
  intro h0 hadj _ hroots
  have hnorm : ∀ φ : F →+* ℂ, ‖φ a‖ = 1 := by
    intro φ
    apply hroots
    have h1 := congrArg φ h0
    rw [map_zero, aeval_def, hom_eval₂] at h1
    rw [aeval_def, ← h1]
    congr 1
    exact RingHom.ext_int _ _
  refine ⟨?_, hnorm⟩
  let S : Subalgebra ℚ F :=
    { carrier := {x | ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x)}
      mul_mem' := by
        rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y * y', fun φ => by rw [map_mul, map_mul, hy, hy', star_mul']⟩
      add_mem' := by
        rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y + y', fun φ => by rw [map_add, map_add, hy, hy', star_add]⟩
      algebraMap_mem' := by
        intro r
        exact ⟨algebraMap ℚ F r, fun φ => by simp⟩ }
  have ha : a ∈ S := ⟨a⁻¹, fun φ => by
    rw [map_inv₀, Complex.inv_eq_conj (hnorm φ)]; rfl⟩
  have hle : Algebra.adjoin ℚ {a} ≤ S := Algebra.adjoin_le (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact ha)
  intro x
  have hx : x ∈ S := hle (hadj ▸ Algebra.mem_top)
  exact hx

/-- A root of an irreducible integer polynomial that divides no `X^n - 1` is not a root of
unity. -/
theorem poly_not_root_of_unity (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X])
    (h0 : aeval a f = 0) (hirr : Irreducible f) (hcyc : ∀ n : ℕ, n ≠ 0 → ¬ f ∣ X ^ n - 1) :
    ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1 := by
  intro n hn han
  exact hcyc n hn (CPOLY_dvd_of_aeval_eq_zero a f _ h0 hirr (by simp [han]))

end CMArtin

#print axioms CMArtin.CPOLY_dvd_of_aeval_eq_zero
#print axioms CMArtin.polyField
#print axioms CMArtin.poly_not_root_of_unity
