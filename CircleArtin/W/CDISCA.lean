/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Helper lemmas for `CircleArtin.circleDiscFromCalc` (part CDISC, 30 November 2026): the
different-ideal lemmas (built on the lemmas of the namespace `Artin.KDISC1` of
`ArtinPrimitiveRoots/W/KDISC1.lean`, which are imported, not copied), the arithmetic of the two
integers `64 q² 5^(2q-2)` and `100 q² B²`, and the fact that the Dickson polynomials are monic.
-/
import Mathlib
import ArtinPrimitiveRoots.W.KDISC1
import CircleArtin.Interfaces

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace CircleArtin

/-- `f'(u)` lies in the different of `L / ℚ` when `L = ℚ(u)` and `f(u) = 0`, `f ∈ ℤ[X]`. -/
lemma CDISC_mem_differentZ (L : Type) [Field L] [NumberField L] (u : 𝓞 L)
    (hgen : Algebra.adjoin ℚ {algebraMap (𝓞 L) L u} = ⊤) (f : ℤ[X]) (hf : aeval u f = 0) :
    aeval u (derivative f) ∈ differentIdeal ℤ (𝓞 L) := by
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd
    (Algebra.IsIntegral.isIntegral u : IsIntegral ℤ u) hf
  have key : aeval u (derivative (minpoly ℤ u * g)) =
      aeval u (derivative (minpoly ℤ u)) * aeval u g := by
    simp [derivative_mul, minpoly.aeval]
  rw [key]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal ℤ ℚ L u hgen)

/-- `f'(u)` lies in the different of `L / E` when `L = E(u)` and `f(u) = 0`, `f ∈ ℤ[X]`. -/
lemma CDISC_mem_differentE (E L : Type) [Field E] [Field L] [NumberField E]
    [NumberField L] [Algebra E L] (u : 𝓞 L)
    (hgen : Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) (f : ℤ[X]) (hf : aeval u f = 0) :
    aeval u (derivative f) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
  have h := Artin.KDISC1.aeval_derivative_mem_different E L u hgen
    (f.map (algebraMap ℤ (𝓞 E))) (by rwa [aeval_map_algebraMap])
  rwa [derivative_map, aeval_map_algebraMap] at h

/-- The arithmetic: `1600 q² = a · 64 q² 5^(2q-2) + 16 b · 100 q² B²` when
`a 5^(2q-4) + b B² = 1`. -/
lemma CDISC_bezout {R : Type} [CommRing R] (I : Ideal R) (q : ℕ) (hq : 3 ≤ q) (B : ℤ)
    (h5 : ¬ (5 : ℤ) ∣ B)
    (m₁ : 64 * (q : R) ^ 2 * 5 ^ (2 * q - 2) ∈ I)
    (m₂ : 100 * (q : R) ^ 2 * (B : R) ^ 2 ∈ I) :
    (((1600 * q ^ 2 : ℕ) : ℤ) : R) ∈ I := by
  have hcop : IsCoprime ((5 : ℤ) ^ (2 * q - 4)) (B ^ 2) := by
    have h5p : Prime (5 : ℤ) := by norm_num
    exact ((h5p.coprime_iff_not_dvd).mpr h5).pow
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : R) * 5 ^ (2 * q - 4) + (b : R) * (B : R) ^ 2 = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hab
  have hpow : (5 : R) ^ (2 * q - 2) = 25 * 5 ^ (2 * q - 4) := by
    rw [show 2 * q - 2 = 2 + (2 * q - 4) by omega, pow_add]; norm_num
  have e : (((1600 * q ^ 2 : ℕ) : ℤ) : R) =
      (a : R) * (64 * (q : R) ^ 2 * 5 ^ (2 * q - 2)) +
        16 * (b : R) * (100 * (q : R) ^ 2 * (B : R) ^ 2) := by
    rw [hpow]; push_cast; linear_combination (-(1600 * (q : R) ^ 2)) * hab'
  rw [e]
  exact I.add_mem (I.mul_mem_left _ m₁) (I.mul_mem_left _ m₂)

/-- The core bound: two generators `x`, `t` of `L` over the base, roots of monic integer
polynomials `F`, `G` with `F'(x)² (100 - x²) = 64 q² 5^(2q-2)` and
`G'(t)² (20 - t²) = 100 q² B²`, `5 ∤ B`, put `1600 q²` into the different. The identities may
be given in any extension `Ω` of `L`. -/
lemma CDISC_core {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (I : Ideal (𝓞 L)) (P : L → Prop)
    (hI : ∀ (u : 𝓞 L) (f : ℤ[X]), P (algebraMap (𝓞 L) L u) → aeval u f = 0 →
      aeval u (derivative f) ∈ I)
    (x t : L) (hPx : P x) (hPt : P t) (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hx : aeval (algebraMap L Ω x) F = 0) (ht : aeval (algebraMap L Ω t) G = 0)
    (q : ℕ) (hq : 3 ≤ q) (B : ℤ) (h5 : ¬ (5 : ℤ) ∣ B)
    (h₁ : aeval (algebraMap L Ω x) (derivative F) ^ 2 * (100 - algebraMap L Ω x ^ 2) =
      64 * (q : Ω) ^ 2 * 5 ^ (2 * q - 2))
    (h₂ : aeval (algebraMap L Ω t) (derivative G) ^ 2 * (20 - algebraMap L Ω t ^ 2) =
      100 * (q : Ω) ^ 2 * (B : Ω) ^ 2) :
    absNorm I ≤ (1600 * q ^ 2) ^ Module.finrank ℚ L := by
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
  have m₁ : 64 * (q : 𝓞 L) ^ 2 * 5 ^ (2 * q - 2) ∈ I := by
    have e : aeval u (derivative F) ^ 2 * (100 - u ^ 2) =
        64 * (q : 𝓞 L) ^ 2 * 5 ^ (2 * q - 2) := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_ofNat, map_natCast]
      rw [← aeval_algHom_apply, hιu]; exact h₁
    rw [← e, pow_two, mul_assoc]
    exact I.mul_mem_right _ hu
  have m₂ : 100 * (q : 𝓞 L) ^ 2 * (B : 𝓞 L) ^ 2 ∈ I := by
    have e : aeval v (derivative G) ^ 2 * (20 - v ^ 2) =
        100 * (q : 𝓞 L) ^ 2 * (B : 𝓞 L) ^ 2 := by
      apply hι
      simp only [map_mul, map_pow, map_sub, map_ofNat, map_natCast, map_intCast]
      rw [← aeval_algHom_apply, hιv]; exact h₂
    rw [← e, pow_two, mul_assoc]
    exact I.mul_mem_right _ hv
  have hmem := CDISC_bezout I q hq B h5 m₁ m₂
  have hz : ((1600 * q ^ 2 : ℕ) : ℤ) ≠ 0 := by
    have : 0 < q := by omega
    positivity
  have h := Artin.KDISC1.absNorm_le_of_intCast_mem I hz hmem
  rwa [Int.natAbs_natCast] at h

/-! ### Dickson polynomials are monic -/

lemma CDISC_dickson_aux (a : ℤ) : ∀ n : ℕ, (dickson 1 a (n + 1)).Monic ∧
    (dickson 1 a (n + 1)).natDegree = n + 1 ∧ (dickson 1 a n).natDegree ≤ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, by simp, ?_⟩
    have : dickson 1 a 0 = C 2 := by
      rw [dickson_zero]; norm_num
    rw [this, natDegree_C]
  | succ n ih =>
    obtain ⟨hm, hd, hle⟩ := ih
    have hXm : (X * dickson 1 a (n + 1)).Monic := monic_X.mul hm
    have hXd : (X * dickson 1 a (n + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul hm.ne_zero, hd]
    have hlt : (C a * dickson 1 a n).natDegree < (X * dickson 1 a (n + 1)).natDegree := by
      rw [hXd]
      exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    refine ⟨?_, ?_, hd.le⟩
    · rw [dickson_add_two]
      exact hXm.sub_of_left (degree_lt_degree hlt)
    · rw [dickson_add_two, natDegree_sub_eq_left_of_natDegree_lt hlt, hXd]

lemma CDISC_dickson_sub_C_monic (a c : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (dickson 1 a k - C c).Monic ∧ (dickson 1 a k - C c).natDegree = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨hm, hd, -⟩ := CDISC_dickson_aux a n
  refine ⟨hm.sub_of_left ?_, by rw [natDegree_sub_C, hd]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero, hd]
  exact_mod_cast Nat.succ_pos n

lemma CDISC_divPolyZ_monic {k : ℕ} (hk : k ≠ 0) :
    (divPolyZ k).Monic ∧ (divPolyZ k).natDegree = k :=
  CDISC_dickson_sub_C_monic _ _ hk

lemma CDISC_auxPolyZ_monic {k : ℕ} (hk : k ≠ 0) :
    (auxPolyZ k).Monic ∧ (auxPolyZ k).natDegree = k :=
  CDISC_dickson_sub_C_monic _ _ hk

end CircleArtin
