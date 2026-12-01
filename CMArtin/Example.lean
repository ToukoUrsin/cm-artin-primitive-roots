/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part TX: the hypotheses of `torus_artin` and `cm_artin` in Mathlib's vocabulary, and
concrete instances (so the hypotheses are not vacuous).

* `cmData_of_isCMField`: for a CM field `F` in Mathlib's sense (`NumberField.IsCMField F`: `F` is
  totally complex and a quadratic extension of `NumberField.maximalRealSubfield F`, a `Subfield F`),
  `CMData (maximalRealSubfield F) F a` holds for every `a` of absolute value `1` at every embedding
  that is not a root of unity.  The algebra structure is the one of a subfield (`Subfield.toAlgebra`,
  found by instance search), the number field structure `NumberField.of_subfield`.
* `torus_artin_isCMField`, `cm_artin_isCMField`: the two theorems for `[IsCMField F]`.
* `cmData_three_five`: `CMData ℚ ℚ(i) ((3 + 4i)/5)`, with `ℚ(i) = CyclotomicField 4 ℚ`,
  `i = gaussI` (Mathlib's `IsCyclotomicExtension.zeta 4 ℚ _`).
* `cmData_zeta_eight`: a field of degree `4`: `F = CyclotomicField 8 ℚ = ℚ(ζ)`, `ζ = zetaEight`, `F0` its
  maximal real subfield (`ℚ(√2)`), `a = ζ (3 + 4ζ²)/5`.
* `cmData_three_five_of_isCMField`: the same in any CM field with a root of unity `ζ` and an
  element `i`, `i² = -1`.
-/
import Mathlib
import CMArtin.Final
import CMArtin.FinalT

open Filter Finset Polynomial NumberField
open scoped Topology

namespace CMArtin

noncomputable section
open scoped Classical

/-! ## Part 1: Mathlib's CM fields -/

/-- In a CM field complex conjugation does not depend on the embedding. -/
theorem TX_conj (F : Type) [Field F] [NumberField F] [IsCMField F] (x : F) :
    ∃ y : F, ∀ φ : F →+* ℂ, φ y = star (φ x) :=
  ⟨IsCMField.complexConj F x, fun φ => (IsCMField.isConj_complexConj F φ).eq x⟩

/-- **The hypotheses of `torus_artin` for a CM field in Mathlib's sense**, `F0` the maximal real
subfield of `F` (`NumberField.maximalRealSubfield F : Subfield F`). -/
theorem cmData_of_isCMField (F : Type) [Field F] [NumberField F] [IsCMField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    CMData (maximalRealSubfield F) F a where
  deg := Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F
  real := fun φ x => x.2 φ
  conj := TX_conj F
  norm := ha
  nu := hnu

/-- **Artin's conjecture for the norm-one torus of a CM field** (`NumberField.IsCMField F`) over its
maximal real subfield: `torus_artin` with `F0 = NumberField.maximalRealSubfield F`. -/
theorem torus_artin_isCMField (F : Type) [Field F] [NumberField F] [IsCMField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    ∃ δ : ℝ,
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 (maximalRealSubfield F) →+* ZMod p //
          orderOf (resQ (maximalRealSubfield F) F a p ρ0) = if SplitsAt (maximalRealSubfield F) F p ρ0 then p - 1 else p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 δ) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 (maximalRealSubfield F) →+* ZMod p //
          ¬ SplitsAt (maximalRealSubfield F) F p ρ0 ∧ orderOf (resQ (maximalRealSubfield F) F a p ρ0) = p + 1} : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 (δ / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card {ρ0 : 𝓞 (maximalRealSubfield F) →+* ZMod p //
          ¬ SplitsAt (maximalRealSubfield F) F p ρ0} : ℕ) : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun N : ℕ => ((∑ p ∈ N.primesBelow, Nat.card (𝓞 (maximalRealSubfield F) →+* ZMod p) : ℕ) : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T / (Module.finrank F (X ^ (∏ q ∈ T, q) - C a : F[X]).SplittingField : ℝ))
        atTop (𝓝 δ) ∧
      Summable (fun q : Nat.Primes =>
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹) ∧
      1 - ∑' q : Nat.Primes,
        ((Module.finrank F (X ^ (q : ℕ) - C a : F[X]).SplittingField : ℝ))⁻¹ ≤ δ ∧
      0 ≤ δ ∧ δ ≤ 1 :=
  torus_artin (maximalRealSubfield F) F a (cmData_of_isCMField F a ha hnu)

/-- **Artin's primitive root conjecture for the elements of absolute value one of a CM field**
(`NumberField.IsCMField F`), over the prime ideals of degree one of `F`: `cm_artin`. -/
theorem cm_artin_isCMField (F : Type) [Field F] [NumberField F] [IsCMField F] (a : F)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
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
      0 ≤ δ ∧ δ ≤ 1 :=
  cm_artin F a (TX_conj F) ha hnu

/-! ## Part 2: the element `(3 + 4i)/5` -/

theorem TX_norm_aux (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1 := by
  have h2 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- `|(3 + 4i)/5| = 1` at every embedding. -/
theorem TX_norm (F : Type) [Field F] (i : F) (hi : i ^ 2 = -1) (φ : F →+* ℂ) :
    ‖φ ((3 + 4 * i) / 5)‖ = 1 := by
  have h1 : (φ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have h2 : φ i = Complex.I ∨ φ i = -Complex.I := by
    have h3 : (φ i - Complex.I) * (φ i + Complex.I) = 0 := by
      linear_combination h1 - Complex.I_sq
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have h3 : φ ((3 + 4 * i) / 5) = (3 + 4 * φ i) / 5 := by
    simp only [map_div₀, map_add, map_mul, map_ofNat]
  rw [h3]
  rcases h2 with h | h
  · rw [h, show (3 + 4 * Complex.I) / 5 =
      ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact TX_norm_aux _ _ (by norm_num)
  · rw [h, show (3 + 4 * -Complex.I) / 5 =
      ((3 / 5 : ℝ) : ℂ) + ((-4 / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact TX_norm_aux _ _ (by norm_num)

/-- `(3 + 4i)/5` is not a root of unity: it would be an algebraic integer together with its inverse
`(3 - 4i)/5`, and their sum is `6/5`. -/
theorem TX_nu (F : Type) [Field F] [CharZero F] (i : F) (hi : i ^ 2 = -1) (n : ℕ) (hn : n ≠ 0) :
    ((3 + 4 * i) / 5 : F) ^ n ≠ 1 := by
  intro h
  have hinv : ((3 + 4 * i) / 5 : F) * ((3 - 4 * i) / 5) = 1 := by
    linear_combination (-16 / 25 : F) * hi
  have hint : IsIntegral ℤ ((3 + 4 * i) / 5 : F) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (h ▸ isIntegral_one)
  have h1 : ((3 + 4 * i) / 5 : F) * ((3 + 4 * i) / 5) ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), h]
  have ha0 : ((3 + 4 * i) / 5 : F) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hb : ((3 - 4 * i) / 5 : F) = ((3 + 4 * i) / 5) ^ (n - 1) :=
    mul_left_cancel₀ ha0 (hinv.trans h1.symm)
  have hint2 : IsIntegral ℤ ((3 - 4 * i) / 5 : F) := hb ▸ hint.pow _
  have hsum : ((3 + 4 * i) / 5 : F) + (3 - 4 * i) / 5 = algebraMap ℚ F (6 / 5) := by
    rw [map_div₀, map_ofNat, map_ofNat]
    ring
  have h65 : IsIntegral ℤ (algebraMap ℚ F (6 / 5)) := hsum ▸ hint.add hint2
  have h65' : IsIntegral ℤ (6 / 5 : ℚ) := isIntegral_algebraMap_iff.mp h65
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h65'
  rw [eq_intCast] at hm
  have h5 : ((5 * m : ℤ) : ℚ) = ((6 : ℤ) : ℚ) := by
    push_cast
    rw [hm]
    norm_num
  have h6 : 5 * m = 6 := by exact_mod_cast h5
  omega

/-- A primitive fourth root of unity has square `-1`. -/
theorem TX_sq_of_primitive {F : Type} [Field F] {ζ : F} (h : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 := by
  have h4 : ζ ^ 4 = 1 := h.pow_eq_one
  have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp h3 with h' | h'
  · exact absurd (sub_eq_zero.mp h') h2
  · exact eq_neg_of_add_eq_zero_left h'

/-- `ζ (3 + 4i)/5`, `ζ` a root of unity, `i² = -1`: of absolute value one at every embedding and not
a root of unity. -/
theorem TX_cmData_aux (F : Type) [Field F] [CharZero F] (ζ i : F) (N : ℕ) (hN : N ≠ 0)
    (hζ : ζ ^ N = 1) (hi : i ^ 2 = -1) :
    (∀ φ : F →+* ℂ, ‖φ (ζ * ((3 + 4 * i) / 5))‖ = 1) ∧
      ∀ n : ℕ, n ≠ 0 → (ζ * ((3 + 4 * i) / 5)) ^ n ≠ 1 := by
  refine ⟨fun φ => ?_, fun n hn h => ?_⟩
  · rw [map_mul, norm_mul, TX_norm F i hi φ, mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hN
  · refine TX_nu F i hi (N * n) (Nat.mul_ne_zero hN hn) ?_
    have h1 : (ζ * ((3 + 4 * i) / 5)) ^ (N * n) = 1 := by
      rw [mul_comm N n, pow_mul, h, one_pow]
    rwa [mul_pow, pow_mul ζ N n, hζ, one_pow, one_mul] at h1

/-- **The hypotheses of `torus_artin` hold in every CM field containing `i`**, for
`a = ζ (3 + 4i)/5` with `ζ` any root of unity of `F` (`ζ = 1`: `a = (3 + 4i)/5`). -/
theorem cmData_three_five_of_isCMField (F : Type) [Field F] [NumberField F] [IsCMField F]
    (ζ i : F) (N : ℕ) (hN : N ≠ 0) (hζ : ζ ^ N = 1) (hi : i ^ 2 = -1) :
    CMData (maximalRealSubfield F) F (ζ * ((3 + 4 * i) / 5)) :=
  cmData_of_isCMField F _ (TX_cmData_aux F ζ i N hN hζ hi).1 (TX_cmData_aux F ζ i N hN hζ hi).2

/-! ## Part 3: concrete fields -/

theorem TX_totient_four : Nat.totient 4 = 2 := by decide

theorem TX_totient_eight : Nat.totient 8 = 4 := by decide

/-- `CyclotomicField n ℚ` is a cyclotomic extension of `ℚ` for the `ℚ`-algebra structure of a field
of characteristic zero (the one instance search finds; Mathlib's instance is stated for the algebra
structure of the splitting field, which is equal to it, but not reducibly). -/
theorem TX_cyc (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

theorem finrank_cyclotomic_four : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have := TX_cyc 4
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
  exact TX_totient_four

theorem finrank_cyclotomic_eight : Module.finrank ℚ (CyclotomicField 8 ℚ) = 4 := by
  have := TX_cyc 8
  rw [IsCyclotomicExtension.Rat.finrank 8 (CyclotomicField 8 ℚ)]
  exact TX_totient_eight

theorem TX_isCMField_four : IsCMField (CyclotomicField 4 ℚ) :=
  have := TX_cyc 4
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by norm_num⟩

theorem TX_isCMField_eight : IsCMField (CyclotomicField 8 ℚ) :=
  have := TX_cyc 8
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField 8 ℚ) (S := {8}) ⟨8, rfl, by norm_num⟩

/-- `i ∈ ℚ(i) = CyclotomicField 4 ℚ`: Mathlib's primitive fourth root of unity
`IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)`. -/
def gaussI : CyclotomicField 4 ℚ :=
  haveI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := TX_cyc 4
  IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)

theorem gaussI_spec : IsPrimitiveRoot gaussI 4 :=
  haveI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := TX_cyc 4
  IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)

theorem gaussI_sq : gaussI ^ 2 = -1 := TX_sq_of_primitive gaussI_spec

/-- `ζ ∈ ℚ(ζ) = CyclotomicField 8 ℚ`: Mathlib's primitive eighth root of unity
`IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ)`. -/
def zetaEight : CyclotomicField 8 ℚ :=
  haveI : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := TX_cyc 8
  IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ)

theorem zetaEight_spec : IsPrimitiveRoot zetaEight 8 :=
  haveI : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := TX_cyc 8
  IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)

/-- **The hypotheses of `torus_artin` hold for `F = ℚ(i)`, `F0 = ℚ`, `a = (3 + 4i)/5`**
(`ℚ(i) = CyclotomicField 4 ℚ`, of degree `2`: `finrank_cyclotomic_four`; `i = gaussI`, a primitive
fourth root of unity: `gaussI_spec`). -/
theorem cmData_three_five : CMData ℚ (CyclotomicField 4 ℚ) ((3 + 4 * gaussI) / 5) := by
  have : IsCMField (CyclotomicField 4 ℚ) := TX_isCMField_four
  exact
    { deg := finrank_cyclotomic_four
      real := fun φ x => by
        rw [eq_ratCast (algebraMap ℚ (CyclotomicField 4 ℚ)) x, map_ratCast φ x]
        exact map_ratCast (starRingEnd ℂ) x
      conj := TX_conj _
      norm := TX_norm _ _ gaussI_sq
      nu := TX_nu _ _ gaussI_sq }

/-- **A field of degree four**: `F = ℚ(ζ)`, `ζ = zetaEight` a primitive eighth root of unity
(`CyclotomicField 8 ℚ`, of degree `4`: `finrank_cyclotomic_eight`), `F0` its maximal real subfield
(`ℚ(√2)`), `a = ζ (3 + 4ζ²)/5`. -/
theorem cmData_zeta_eight :
    CMData (maximalRealSubfield (CyclotomicField 8 ℚ)) (CyclotomicField 8 ℚ)
      (zetaEight * ((3 + 4 * zetaEight ^ 2) / 5)) := by
  have : IsCMField (CyclotomicField 8 ℚ) := TX_isCMField_eight
  have hi := TX_sq_of_primitive (zetaEight_spec.pow (by norm_num) (show 8 = 2 * 4 from rfl))
  exact cmData_three_five_of_isCMField _ _ _ 8 (by norm_num) zetaEight_spec.pow_eq_one hi

/-- `torus_artin` and `cm_artin` apply to the examples. -/
theorem TX_examples_apply : True := by
  have h1 := torus_artin ℚ (CyclotomicField 4 ℚ) _ cmData_three_five
  have h2 := torus_artin _ (CyclotomicField 8 ℚ) _ cmData_zeta_eight
  have h3 := cm_artin (CyclotomicField 4 ℚ) _ cmData_three_five.conj cmData_three_five.norm
    cmData_three_five.nu
  trivial

end

end CMArtin

#print axioms CMArtin.cmData_of_isCMField
#print axioms CMArtin.torus_artin_isCMField
#print axioms CMArtin.cm_artin_isCMField
#print axioms CMArtin.cmData_three_five_of_isCMField
#print axioms CMArtin.finrank_cyclotomic_four
#print axioms CMArtin.finrank_cyclotomic_eight
#print axioms CMArtin.gaussI_spec
#print axioms CMArtin.zetaEight_spec
#print axioms CMArtin.cmData_three_five
#print axioms CMArtin.cmData_zeta_eight
