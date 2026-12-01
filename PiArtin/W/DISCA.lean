/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Helper lemmas for `PiArtin.circleDiscFromCalc` (part PDEG, 30 November 2026): the arithmetic of
the two integers `4 B² q² ℓ^(2q-2)` and `4 ℓ² q² B'²`, and the core bound.
Adapted from `CircleArtin/W/CDISCA.lean` and `CDISCB.lean` (part CDISC); changed on
30 November 2026: the constants `5, 4` are replaced by a prime `l` and an integer `b ≠ 0`
(`1600 = 4·4²·5²` becomes `4 b² l²`), and `tOf`, `x_eq` have the parameters `m, n`.  The
different-ideal lemmas and the field-generation lemmas of `CDISCA`/`CDISCB` are imported.
-/
import Mathlib
import ArtinPrimitiveRoots.W.KDISC1
import PiArtin.Interfaces
import CircleArtin.W.CDISCA
import CircleArtin.W.CDISCB

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace PiArtin

/-- The arithmetic: `4 b² l² q² = a · 4 b² q² l^(2q-2) + b² c · 4 l² q² B²` when
`a l^(2q-4) + c B² = 1`. -/
lemma PDEG_bezout {R : Type} [CommRing R] (I : Ideal R) (q : ℕ) (hq : 3 ≤ q) (l b B : ℤ)
    (hl : Prime l) (h5 : ¬ l ∣ B)
    (m₁ : 4 * (b : R) ^ 2 * (q : R) ^ 2 * (l : R) ^ (2 * q - 2) ∈ I)
    (m₂ : 4 * (l : R) ^ 2 * (q : R) ^ 2 * (B : R) ^ 2 ∈ I) :
    ((4 * b ^ 2 * l ^ 2 * (q : ℤ) ^ 2 : ℤ) : R) ∈ I := by
  have hcop : IsCoprime (l ^ (2 * q - 4)) (B ^ 2) := ((hl.coprime_iff_not_dvd).mpr h5).pow
  obtain ⟨a, c, hac⟩ := hcop
  have hac' : (a : R) * (l : R) ^ (2 * q - 4) + (c : R) * (B : R) ^ 2 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) hac
  have hpow : (l : R) ^ (2 * q - 2) = (l : R) ^ 2 * (l : R) ^ (2 * q - 4) := by
    rw [← pow_add]; congr 1; omega
  have e : ((4 * b ^ 2 * l ^ 2 * (q : ℤ) ^ 2 : ℤ) : R) =
      (a : R) * (4 * (b : R) ^ 2 * (q : R) ^ 2 * (l : R) ^ (2 * q - 2)) +
        (b : R) ^ 2 * (c : R) * (4 * (l : R) ^ 2 * (q : R) ^ 2 * (B : R) ^ 2) := by
    rw [hpow]; push_cast
    linear_combination (-(4 * (b : R) ^ 2 * (l : R) ^ 2 * (q : R) ^ 2)) * hac'
  rw [e]
  exact I.add_mem (I.mul_mem_left _ m₁) (I.mul_mem_left _ m₂)

/-- The core bound: two generators `x`, `t` of `L` over the base, roots of monic integer
polynomials `F`, `G` with `F'(x)² (4l² - x²) = 4 b² q² l^(2q-2)` and
`G'(t)² (4l - t²) = 4 l² q² B²`, `l ∤ B`, put `4 b² l² q²` into the different. The identities may
be given in any extension `Ω` of `L`. -/
lemma PDEG_core {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (I : Ideal (𝓞 L)) (P : L → Prop)
    (hI : ∀ (u : 𝓞 L) (f : ℤ[X]), P (algebraMap (𝓞 L) L u) → aeval u f = 0 →
      aeval u (derivative f) ∈ I)
    (x t : L) (hPx : P x) (hPt : P t) (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hx : aeval (algebraMap L Ω x) F = 0) (ht : aeval (algebraMap L Ω t) G = 0)
    (q : ℕ) (hq : 3 ≤ q) (l b B : ℤ) (hl : Prime l) (hb : b ≠ 0) (h5 : ¬ l ∣ B)
    (h₁ : aeval (algebraMap L Ω x) (derivative F) ^ 2 *
        (4 * (l : Ω) ^ 2 - algebraMap L Ω x ^ 2) =
      4 * (b : Ω) ^ 2 * (q : Ω) ^ 2 * (l : Ω) ^ (2 * q - 2))
    (h₂ : aeval (algebraMap L Ω t) (derivative G) ^ 2 * (4 * (l : Ω) - algebraMap L Ω t ^ 2) =
      4 * (l : Ω) ^ 2 * (q : Ω) ^ 2 * (B : Ω) ^ 2) :
    absNorm I ≤ ((4 * b ^ 2 * l ^ 2).natAbs * q ^ 2) ^ Module.finrank ℚ L := by
  let ι : 𝓞 L →ₐ[ℤ] Ω := ((algebraMap L Ω).comp (algebraMap (𝓞 L) L)).toIntAlgHom
  have hι : Function.Injective ι :=
    (algebraMap L Ω).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  have hxi : IsIntegral ℤ x :=
    IsIntegral.tower_bot_of_field (B := Ω) ⟨F, hFm, by rw [← aeval_def]; exact hx⟩
  have hti : IsIntegral ℤ t :=
    IsIntegral.tower_bot_of_field (B := Ω) ⟨G, hGm, by rw [← aeval_def]; exact ht⟩
  let u : 𝓞 L := ⟨x, hxi⟩
  let v : 𝓞 L := ⟨t, hti⟩
  have hιu : ι u = algebraMap L Ω x := rfl
  have hιv : ι v = algebraMap L Ω t := rfl
  have hu0 : aeval u F = 0 := hι (by rw [← aeval_algHom_apply, map_zero, hιu]; exact hx)
  have hv0 : aeval v G = 0 := hι (by rw [← aeval_algHom_apply, map_zero, hιv]; exact ht)
  have hu := hI u F hPx hu0
  have hv := hI v G hPt hv0
  have m₁ : 4 * (b : 𝓞 L) ^ 2 * (q : 𝓞 L) ^ 2 * (l : 𝓞 L) ^ (2 * q - 2) ∈ I := by
    have e : aeval u (derivative F) ^ 2 * (4 * (l : 𝓞 L) ^ 2 - u ^ 2) =
        4 * (b : 𝓞 L) ^ 2 * (q : 𝓞 L) ^ 2 * (l : 𝓞 L) ^ (2 * q - 2) := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_ofNat, map_natCast, map_intCast]
      rw [← aeval_algHom_apply, hιu]; exact h₁
    rw [← e, pow_two, mul_assoc]
    exact I.mul_mem_right _ hu
  have m₂ : 4 * (l : 𝓞 L) ^ 2 * (q : 𝓞 L) ^ 2 * (B : 𝓞 L) ^ 2 ∈ I := by
    have e : aeval v (derivative G) ^ 2 * (4 * (l : 𝓞 L) - v ^ 2) =
        4 * (l : 𝓞 L) ^ 2 * (q : 𝓞 L) ^ 2 * (B : 𝓞 L) ^ 2 := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_ofNat, map_natCast, map_intCast]
      rw [← aeval_algHom_apply, hιv]; exact h₂
    rw [← e, pow_two, mul_assoc]
    exact I.mul_mem_right _ hv
  have hmem := PDEG_bezout I q hq l b B hl h5 m₁ m₂
  have hq0 : (q : ℤ) ≠ 0 := by
    have : 0 < q := by omega
    exact_mod_cast this.ne'
  have hz : 4 * b ^ 2 * l ^ 2 * (q : ℤ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))
      (pow_ne_zero _ hl.ne_zero)) (pow_ne_zero _ hq0)
  have hfin := Artin.KDISC1.absNorm_le_of_intCast_mem I hz hmem
  rwa [Int.natAbs_mul, Int.natAbs_pow (q : ℤ), Int.natAbs_natCast] at hfin

/-- `t = tOf m n q x` lies in every field containing `x`. -/
lemma PDEG_tOf_mem (m n : ℤ) (q : ℕ) (T : IntermediateField ℚ (CircleField m n q))
    {x : CircleField m n q} (hx : x ∈ T) : tOf m n q x ∈ T := by
  unfold tOf dOf
  exact div_mem (sub_mem (mul_mem (intCast_mem T m) hx) (mul_mem (intCast_mem T n)
    (div_mem (neg_mem (mul_mem (mul_mem (ofNat_mem T 2) (intCast_mem T _))
      (pow_mem (intCast_mem T _) _))) (CircleArtin.CDISC_aeval_mem T hx _)))) (intCast_mem T _)

/-- `x` lies in every field containing `t = tOf m n q x`. -/
lemma PDEG_x_mem (m n : ℤ) (q : ℕ) (T : IntermediateField ℚ (CircleField m n q))
    {x : CircleField m n q} (hc : CircleCalcAt m n q x) (ht : tOf m n q x ∈ T) : x ∈ T := by
  have h := hc.x_eq
  have hmem : (m : CircleField m n q) * tOf m n q x +
      2 * (n : CircleField m n q) * (ell m n : CircleField m n q) *
        (((gaussPow m n (q - 2)).2 : ℤ) : CircleField m n q) /
        aeval (tOf m n q x) (dickson 2 (ell m n : ℚ) (q - 1)) ∈ T :=
    add_mem (mul_mem (intCast_mem T m) ht)
      (div_mem (mul_mem (mul_mem (mul_mem (ofNat_mem T 2) (intCast_mem T n)) (intCast_mem T _))
        (intCast_mem T _)) (CircleArtin.CDISC_aeval_mem T ht _))
  rw [← h] at hmem
  exact hmem

/-! ### Roots of `divPolyZ m n k` in `CircleField m n k` -/

lemma PDEG_splits (m n : ℤ) (k : ℕ) :
    ((divPolyZ m n k).map (algebraMap ℤ (CircleField m n k))).Splits := by
  have h : (((divPolyZ m n k).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (CircleField m n k))).Splits :=
    IsSplittingField.splits (CircleField m n k) (divPoly m n k)
  rw [Polynomial.map_map] at h
  have e : (algebraMap ℚ (CircleField m n k)).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (CircleField m n k) := RingHom.ext_int _ _
  rwa [e] at h

lemma PDEG_of_mem_rootSet (m n : ℤ) (k : ℕ) {r : CircleField m n k}
    (hr : r ∈ (divPoly m n k).rootSet (CircleField m n k)) : aeval r (divPolyZ m n k) = 0 := by
  have h : aeval r ((divPolyZ m n k).map (algebraMap ℤ ℚ)) = 0 := (mem_rootSet.mp hr).2
  rwa [aeval_map_algebraMap] at h

end PiArtin
