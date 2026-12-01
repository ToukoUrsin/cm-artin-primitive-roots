/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Helper lemmas for `CMArtin.kumDifferent` (part CD, 1 December 2026): elements of the different
of a tower of number fields.  Uses `Artin.KDISC1.aeval_derivative_mem_different`.
-/
import Mathlib
import ArtinPrimitiveRoots.W.KDISC1
import CMArtin.Interfaces

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace CMArtin

/-- If `u ∈ 𝓞 L` generates `L` over `E` and `u ^ q = b ∈ 𝓞 E`, then `q b = u f'(u)`,
`f = X ^ q - b`, lies in the different of `L / E`. -/
lemma CD_pow_mem (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    (u : 𝓞 L) (b : 𝓞 E) {q : ℕ} (hq : 0 < q) (hpow : u ^ q = algebraMap (𝓞 E) (𝓞 L) b)
    (htop : Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) :
    (q : 𝓞 L) * algebraMap (𝓞 E) (𝓞 L) b ∈ differentIdeal (𝓞 E) (𝓞 L) := by
  have hroot : aeval u (X ^ q - C b) = 0 := by simp [hpow]
  have hder := Artin.KDISC1.aeval_derivative_mem_different E L u htop _ hroot
  have hval : aeval u (derivative (X ^ q - C b)) = (q : 𝓞 L) * u ^ (q - 1) := by
    simp [derivative_X_pow]
  have h := Ideal.mul_mem_left _ u hder
  rwa [hval, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hq, hpow] at h

attribute [local instance] FractionRing.liftAlgebra in
/-- Transitivity of the different in a tower `ℚ ⊆ F ⊆ M ⊆ L`, for natural numbers. -/
lemma CD_tower (F M L : Type) [Field F] [Field M] [Field L] [NumberField F] [NumberField M]
    [NumberField L] [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]
    (s t u : ℕ) (hs : (s : 𝓞 M) ∈ differentIdeal (𝓞 F) (𝓞 M))
    (ht : (t : 𝓞 L) ∈ differentIdeal (𝓞 M) (𝓞 L))
    (hu : (u : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F)) :
    ((t * s * u : ℕ) : 𝓞 L) ∈ differentIdeal ℤ (𝓞 L) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 L),
    differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 F) (𝓞 M) (𝓞 L)]
  push_cast
  refine Ideal.mul_mem_mul (Ideal.mul_mem_mul ht ?_) ?_
  · rw [← map_natCast (algebraMap (𝓞 M) (𝓞 L))]; exact Ideal.mem_map_of_mem _ hs
  · rw [← map_natCast (algebraMap (𝓞 F) (𝓞 L))]; exact Ideal.mem_map_of_mem _ hu

/-- `M(θ) = L` as fields gives `M[θ] = L` as algebras. -/
lemma CD_adjoin_top {M L : Type} [Field M] [Field L] [Algebra M L] [FiniteDimensional M L]
    (θ : L) (h : M⟮θ⟯ = ⊤) : Algebra.adjoin M {θ} = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic θ), h, IntermediateField.top_toSubalgebra]

/-- The generator of F(ζ) generates it as an F-algebra. -/
lemma CD_gen_top {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] (ζ : L) :
    Algebra.adjoin F {(⟨ζ, mem_adjoin_simple_self F ζ⟩ : F⟮ζ⟯)} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : (z : L) ∈ F⟮ζ⟯ := z.2
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)] at hz
  have hmap : Algebra.adjoin F {ζ} =
      (Algebra.adjoin F {(⟨ζ, mem_adjoin_simple_self F ζ⟩ : F⟮ζ⟯)}).map (F⟮ζ⟯).val := by
    rw [AlgHom.map_adjoin_singleton]; rfl
  rw [hmap] at hz
  obtain ⟨z', hz', hzz⟩ := hz
  have hzz' : z' = z := Subtype.ext hzz
  rwa [← hzz']

/-- Step (c): L = M(w), w ^ q = a ∈ M, x a and c a⁻¹ integral; then q c x ^ q lies in the
different of L / M.  (x w is integral, generates L if x ≠ 0, and (x w) ^ q = x ^ (q - 1) (x a).) -/
lemma CD_xpow_mem (M L : Type) [Field M] [Field L] [NumberField M] [NumberField L] [Algebra M L]
    {q : ℕ} (hq : 0 < q) (a : M) (ha : a ≠ 0) (w : L) (hw : w ^ q = algebraMap M L a)
    (hgen : M⟮w⟯ = ⊤) (x : 𝓞 M) (hx : IsIntegral ℤ (algebraMap (𝓞 M) M x * a)) (c : ℕ)
    (hc : IsIntegral ℤ ((c : M) * a⁻¹)) :
    ((q * c : ℕ) : 𝓞 L) * algebraMap (𝓞 M) (𝓞 L) (x ^ q) ∈ differentIdeal (𝓞 M) (𝓞 L) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow hq.ne', map_zero, mul_zero]
    exact zero_mem _
  let xa : 𝓞 M := ⟨algebraMap (𝓞 M) M x * a, hx⟩
  let ca : 𝓞 M := ⟨(c : M) * a⁻¹, hc⟩
  have hxa : algebraMap (𝓞 M) M xa = algebraMap (𝓞 M) M x * a := rfl
  have hca : algebraMap (𝓞 M) M ca = (c : M) * a⁻¹ := rfl
  let b : 𝓞 M := x ^ (q - 1) * xa
  have hb : algebraMap (𝓞 M) M b = algebraMap (𝓞 M) M x ^ q * a := by
    rw [map_mul, map_pow, hxa, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
  have hθq : (algebraMap M L (algebraMap (𝓞 M) M x) * w) ^ q =
      algebraMap M L (algebraMap (𝓞 M) M b) := by
    rw [mul_pow, hw, hb, map_mul, map_pow]
  have hθi : IsIntegral ℤ (algebraMap M L (algebraMap (𝓞 M) M x) * w) := by
    refine IsIntegral.of_pow hq ?_
    rw [hθq]
    exact map_isIntegral_int (algebraMap M L) (RingOfIntegers.isIntegral_coe b)
  let θ : 𝓞 L := ⟨algebraMap M L (algebraMap (𝓞 M) M x) * w, hθi⟩
  have hθ : algebraMap (𝓞 L) L θ = algebraMap M L (algebraMap (𝓞 M) M x) * w := rfl
  have htow : ∀ z : 𝓞 M, algebraMap (𝓞 L) L (algebraMap (𝓞 M) (𝓞 L) z) =
      algebraMap M L (algebraMap (𝓞 M) M z) := fun z =>
    (IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 L) L z).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 M) M L z)
  have hpow : θ ^ q = algebraMap (𝓞 M) (𝓞 L) b := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, hθ, htow, hθq]
  have hx0' : algebraMap M L (algebraMap (𝓞 M) M x) ≠ 0 := by
    intro h
    apply hx0
    apply RingOfIntegers.coe_injective
    rw [map_zero]
    exact (algebraMap M L).injective (by rw [h, map_zero])
  have htop : Algebra.adjoin M {algebraMap (𝓞 L) L θ} = ⊤ := by
    apply CD_adjoin_top
    rw [eq_top_iff, ← hgen, adjoin_simple_le_iff, hθ]
    have h1 : algebraMap M L (algebraMap (𝓞 M) M x) * w ∈
        M⟮algebraMap M L (algebraMap (𝓞 M) M x) * w⟯ := mem_adjoin_simple_self M _
    have h2 : algebraMap M L (algebraMap (𝓞 M) M x) ∈
        M⟮algebraMap M L (algebraMap (𝓞 M) M x) * w⟯ := IntermediateField.algebraMap_mem _ _
    have h3 := mul_mem (inv_mem h2) h1
    rwa [inv_mul_cancel_left₀ hx0'] at h3
  have h := CD_pow_mem M L θ b hq hpow htop
  have h' := Ideal.mul_mem_right (algebraMap (𝓞 M) (𝓞 L) ca) _ h
  have e : b * ca = (c : 𝓞 M) * x ^ q := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, hb, hca, map_mul, map_natCast, map_pow]
    field_simp
  have e' : ((q * c : ℕ) : 𝓞 L) * algebraMap (𝓞 M) (𝓞 L) (x ^ q) =
      (q : 𝓞 L) * algebraMap (𝓞 M) (𝓞 L) b * algebraMap (𝓞 M) (𝓞 L) ca := by
    rw [mul_assoc, ← map_mul, e, map_mul, map_natCast]
    push_cast
    ring
  rw [e']
  exact h'

/-- The whole computation for abstract F ⊆ L: L = F(w, ζ), w ^ q = a, ζ ^ q = 1,
x + y = 1 with x a, y a⁻¹ integral, c a, c a⁻¹ integral.  Then q² c |d_F| lies in the
different of L / ℚ. -/
lemma CD_core (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (a : F) (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) (w ζ : L) (hw : w ^ q = algebraMap F L a)
    (hζ : ζ ^ q = 1) (hgen : IntermediateField.adjoin F {w, ζ} = ⊤)
    (x y : 𝓞 F) (hxy : x + y = 1) (hx : IsIntegral ℤ (algebraMap (𝓞 F) F x * a))
    (hy : IsIntegral ℤ (algebraMap (𝓞 F) F y * a⁻¹))
    (c : ℕ) (hc : IsIntegral ℤ ((c : F) * a)) (hc' : IsIntegral ℤ ((c : F) * a⁻¹)) :
    ((q ^ 2 * (c * absNorm (differentIdeal ℤ (𝓞 F))) : ℕ) : 𝓞 L) ∈
      differentIdeal ℤ (𝓞 L) := by
  let M : IntermediateField F L := F⟮ζ⟯
  let ζ' : M := ⟨ζ, mem_adjoin_simple_self F ζ⟩
  -- (b): q lies in the different of M / F
  have hζ'q : ζ' ^ q = 1 := Subtype.ext hζ
  have hζi : IsIntegral ℤ ζ' := IsIntegral.of_pow hq (by rw [hζ'q]; exact isIntegral_one)
  let u : 𝓞 M := ⟨ζ', hζi⟩
  have hu : u ^ q = algebraMap (𝓞 F) (𝓞 M) 1 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_one, map_one]
    exact hζ'q
  have hb := CD_pow_mem F M u 1 hq hu (CD_gen_top ζ)
  rw [map_one, mul_one] at hb
  -- (c): q c lies in the different of L / M
  have hMw : M⟮w⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let T : IntermediateField F L := (M⟮w⟯).restrictScalars F
    have hwT : w ∈ T := mem_adjoin_simple_self M w
    have hζT : ζ ∈ T := (M⟮w⟯).algebraMap_mem ζ'
    have hle : IntermediateField.adjoin F {w, ζ} ≤ T :=
      adjoin_le_iff.mpr (by rintro r (rfl | rfl) <;> assumption)
    have hz : z ∈ T := hle (by rw [hgen]; exact IntermediateField.mem_top)
    exact hz
  have ha' : algebraMap F M a ≠ 0 := by
    intro h; exact ha ((algebraMap F M).injective (by rw [h, map_zero]))
  have hw' : w ^ q = algebraMap M L (algebraMap F M a) := by
    rw [← IsScalarTower.algebraMap_apply]; exact hw
  have hwi : (w⁻¹) ^ q = algebraMap M L (algebraMap F M a)⁻¹ := by
    rw [inv_pow, hw', map_inv₀]
  have hMw' : M⟮w⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← hMw, adjoin_simple_le_iff]
    have := inv_mem (mem_adjoin_simple_self M w⁻¹)
    rwa [inv_inv] at this
  have htow : ∀ z : 𝓞 F, algebraMap (𝓞 M) M (algebraMap (𝓞 F) (𝓞 M) z) =
      algebraMap F M (algebraMap (𝓞 F) F z) := fun z =>
    (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M z).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 F) F M z)
  have hx' : IsIntegral ℤ (algebraMap (𝓞 M) M (algebraMap (𝓞 F) (𝓞 M) x) * algebraMap F M a) := by
    rw [htow, ← map_mul]; exact map_isIntegral_int (algebraMap F M) hx
  have hy' : IsIntegral ℤ
      (algebraMap (𝓞 M) M (algebraMap (𝓞 F) (𝓞 M) y) * (algebraMap F M a)⁻¹) := by
    rw [htow, ← map_inv₀, ← map_mul]; exact map_isIntegral_int (algebraMap F M) hy
  have hcM : IsIntegral ℤ ((c : M) * (algebraMap F M a)⁻¹) := by
    rw [← map_inv₀, ← map_natCast (algebraMap F M), ← map_mul]
    exact map_isIntegral_int (algebraMap F M) hc'
  have hcM' : IsIntegral ℤ ((c : M) * ((algebraMap F M a)⁻¹)⁻¹) := by
    rw [inv_inv, ← map_natCast (algebraMap F M), ← map_mul]
    exact map_isIntegral_int (algebraMap F M) hc
  have h1 := CD_xpow_mem M L hq (algebraMap F M a) ha' w hw' hMw
    (algebraMap (𝓞 F) (𝓞 M) x) hx' c hcM
  have h2 := CD_xpow_mem M L hq (algebraMap F M a)⁻¹ (inv_ne_zero ha') w⁻¹ hwi hMw'
    (algebraMap (𝓞 F) (𝓞 M) y) hy' c hcM'
  have hcL : ((q * c : ℕ) : 𝓞 L) ∈ differentIdeal (𝓞 M) (𝓞 L) := by
    obtain ⟨r, s, hrs⟩ : IsCoprime (x ^ q) (y ^ q) :=
      IsCoprime.pow ⟨1, 1, by rw [one_mul, one_mul]; exact hxy⟩
    have hrs' := congrArg (fun z => algebraMap (𝓞 M) (𝓞 L) (algebraMap (𝓞 F) (𝓞 M) z)) hrs
    simp only [map_add, map_mul, map_pow, map_one] at hrs'
    have e : ((q * c : ℕ) : 𝓞 L) =
        algebraMap (𝓞 M) (𝓞 L) (algebraMap (𝓞 F) (𝓞 M) r) *
          (((q * c : ℕ) : 𝓞 L) * algebraMap (𝓞 M) (𝓞 L) (algebraMap (𝓞 F) (𝓞 M) x ^ q)) +
        algebraMap (𝓞 M) (𝓞 L) (algebraMap (𝓞 F) (𝓞 M) s) *
          (((q * c : ℕ) : 𝓞 L) * algebraMap (𝓞 M) (𝓞 L) (algebraMap (𝓞 F) (𝓞 M) y ^ q)) := by
      simp only [map_pow]
      linear_combination (-((q * c : ℕ) : 𝓞 L)) * hrs'
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hF : ((absNorm (differentIdeal ℤ (𝓞 F)) : ℕ) : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) :=
    Ideal.absNorm_mem _
  have h := CD_tower F M L q (q * c) _ hb hcL hF
  have e : q ^ 2 * (c * absNorm (differentIdeal ℤ (𝓞 F))) =
      q * c * q * absNorm (differentIdeal ℤ (𝓞 F)) := by ring
  rw [e]
  exact h

end CMArtin

#print axioms CMArtin.CD_core
