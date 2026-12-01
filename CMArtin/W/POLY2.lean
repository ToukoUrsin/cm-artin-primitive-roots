/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CPOLY: the polynomial form, part 2.  `CMArtin.polyHomRoots` (piece PolyHomRoots):
for large `p` the ring homomorphisms `𝓞 F →+* ZMod p` are the roots of `f` modulo `p`, via
the residue of `a`.
-/
import CMArtin.W.POLY

open Polynomial NumberField

namespace CMArtin

/-- The residue does not depend on the representation (the instance of `ResSpec` needed here,
proved from the definition). -/
theorem CPOLY_res_spec (F : Type) [Field F] [NumberField F] (a : F) (p : ℕ) [Fact p.Prime]
    (ρ : 𝓞 F →+* ZMod p) (u v : 𝓞 F) (huv : (v : F) * a = (u : F)) (hv : ρ v ≠ 0) :
    res F a p ρ = ρ u * (ρ v)⁻¹ := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 := ⟨u, v, huv, hv⟩
  have hres : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧ ρ v' ≠ 0 ∧
      res F a p ρ = ρ u' * (ρ v')⁻¹ := by
    rw [res, dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  obtain ⟨u', v', h1, h2, hr⟩ := hres
  have key : u' * v = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    show (u' : F) * (v : F) = (u : F) * (v' : F)
    rw [← h1, ← huv]; ring
  have key2 : ρ u' * ρ v = ρ u * ρ v' := by
    rw [← map_mul, key, map_mul]
  rw [hr, eq_mul_inv_iff_mul_eq₀ hv, mul_right_comm, key2, mul_inv_cancel_right₀ h2]

/-- A nonzero integer of absolute value less than `p` is nonzero modulo `p`. -/
theorem CPOLY_cast_ne_zero (p : ℕ) (l : ℤ) (hl : l ≠ 0) (h : l.natAbs < p) :
    (l : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h0
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hl) h0
  omega

/-- `d · 𝓞 F ⊆ ℤ[θ]` for a nonzero integer `d` (the discriminant of the power basis of `θ`). -/
theorem CPOLY_exists_denominator (F : Type) [Field F] [NumberField F] (θ : 𝓞 F)
    (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : 𝓞 F, ∃ q : ℤ[X], (d : 𝓞 F) * x = aeval θ q := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hintQ : IsIntegral ℚ (θ : F) := hint.tower_top
  let B : PowerBasis ℚ F := PowerBasis.ofAdjoinEqTop hintQ hθ
  have hB : B.gen = (θ : F) := rfl
  have hBint : IsIntegral ℤ B.gen := hint
  have hdint : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [B.basis_eq_pow]; exact hBint.pow _)
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact Algebra.discr_not_zero_of_basis ℚ B.basis hd.symm
  refine ⟨d, hd0, fun x => ?_⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) hBint
    (RingOfIntegers.isIntegral_coe x)
  rw [hB, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_mul, map_intCast, ← aeval_algebraMap_apply]
  rw [← hd] at hq
  show (d : F) * (x : F) = aeval (θ : F) q
  rw [show aeval (θ : F) q = (algebraMap ℤ ℚ d) • (x : F) from hq, Algebra.smul_def]
  simp

/-- A multiple `θ = l a` of `a` that is integral and still generates `F`. -/
theorem CPOLY_setup (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X])
    (h0 : aeval a f = 0) (hadj : Algebra.adjoin ℚ {a} = ⊤) (hf : f ≠ 0) :
    ∃ (l : ℤ) (θ : 𝓞 F), l ≠ 0 ∧ (θ : F) = (l : F) * a ∧ Algebra.adjoin ℚ {(θ : F)} = ⊤ := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hint : IsIntegral ℤ ((f.leadingCoeff : F) * a) := by
    have := isIntegral_leadingCoeff_smul f a h0
    rwa [zsmul_eq_mul] at this
  refine ⟨f.leadingCoeff, ⟨_, hint⟩, hl, rfl, ?_⟩
  show Algebra.adjoin ℚ {(f.leadingCoeff : F) * a} = ⊤
  rw [eq_top_iff, ← hadj]
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  have hmem : (f.leadingCoeff : F) * a ∈ Algebra.adjoin ℚ {(f.leadingCoeff : F) * a} :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have h2 := Subalgebra.smul_mem _ hmem ((f.leadingCoeff : ℚ)⁻¹)
  have h3 : ((f.leadingCoeff : ℚ)⁻¹) • ((f.leadingCoeff : F) * a) = a := by
    rw [Algebra.smul_def]
    have : (f.leadingCoeff : F) ≠ 0 := Int.cast_ne_zero.mpr hl
    simp only [map_inv₀, eq_ratCast, Rat.cast_intCast]
    field_simp
  rw [h3] at h2
  rw [hx]; exact h2

/-- `ρ (q(θ)) = (q mod p)(ρ θ)`. -/
theorem CPOLY_hom_aeval (F : Type) [Field F] [NumberField F] (p : ℕ)
    (ρ : 𝓞 F →+* ZMod p) (θ : 𝓞 F) (q : ℤ[X]) :
    ρ (aeval θ q) = eval₂ (Int.castRingHom (ZMod p)) (ρ θ) q := by
  rw [aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- If `q(θ) = 0`, `θ = l a`, and `s` is a root of `f` modulo `p`, then `l s` is a root of
`q` modulo `p`. -/
theorem CPOLY_ker (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X])
    (h0 : aeval a f = 0) (hirr : Irreducible f) (l : ℤ) (θ : 𝓞 F) (hθ : (θ : F) = (l : F) * a)
    (p : ℕ) (s : ZMod p) (hs : eval₂ (Int.castRingHom (ZMod p)) s f = 0) (q : ℤ[X])
    (hq : aeval θ q = 0) :
    eval₂ (Int.castRingHom (ZMod p)) ((l : ZMod p) * s) q = 0 := by
  have h1 : aeval a (q.comp (C l * X)) = 0 := by
    rw [aeval_comp]
    have h2 : aeval a (C l * X : ℤ[X]) = (θ : F) := by
      rw [hθ]; simp
    rw [h2]
    have h3 := congrArg (algebraMap (𝓞 F) F) hq
    rw [map_zero, ← aeval_algebraMap_apply] at h3
    exact h3
  obtain ⟨k, hk⟩ := CPOLY_dvd_of_aeval_eq_zero a f _ h0 hirr h1
  have h4 : eval₂ (Int.castRingHom (ZMod p)) s (q.comp (C l * X)) = 0 := by
    rw [hk, eval₂_mul, hs, zero_mul]
  rw [eval₂_comp] at h4
  have h5 : eval₂ (Int.castRingHom (ZMod p)) s (C l * X : ℤ[X]) = (l : ZMod p) * s := by
    rw [eval₂_mul, eval₂_C, eval₂_X, eq_intCast]
  rwa [h5] at h4

/-- The homomorphism `𝓞 F →+* ZMod p` with `θ ↦ l s`, for a root `s` of `f` modulo `p`. -/
theorem CPOLY_exists_hom (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X])
    (h0 : aeval a f = 0) (hirr : Irreducible f) (l : ℤ) (θ : 𝓞 F) (hθ : (θ : F) = (l : F) * a)
    (d : ℤ) (hD : ∀ x : 𝓞 F, ∃ q : ℤ[X], (d : 𝓞 F) * x = aeval θ q)
    (p : ℕ) [Fact p.Prime] (hd : (d : ZMod p) ≠ 0)
    (s : ZMod p) (hs : eval₂ (Int.castRingHom (ZMod p)) s f = 0) :
    ∃ ρ : 𝓞 F →+* ZMod p, ρ θ = (l : ZMod p) * s := by
  choose qx hqx using hD
  let ev : ℤ[X] →+* ZMod p := eval₂RingHom (Int.castRingHom (ZMod p)) ((l : ZMod p) * s)
  have hker : ∀ q : ℤ[X], aeval θ q = 0 → ev q = 0 := fun q hq =>
    CPOLY_ker F a f h0 hirr l θ hθ p s hs q hq
  have hker' : ∀ q q' : ℤ[X], aeval θ q = aeval θ q' → ev q = ev q' := by
    intro q q' h
    have := hker (q - q') (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have hevC : ∀ n : ℤ, ev (C n) = (n : ZMod p) := by
    intro n; simp [ev]
  have hone : ev (qx 1) = (d : ZMod p) := by
    rw [← hevC]
    apply hker'
    rw [← hqx, aeval_C]; simp
  have hmul : ∀ x y : 𝓞 F, (d : ZMod p) * ev (qx (x * y)) = ev (qx x) * ev (qx y) := by
    intro x y
    rw [← hevC, ← map_mul, ← map_mul]
    apply hker'
    rw [map_mul, map_mul, ← hqx, ← hqx, ← hqx, aeval_C]
    simp only [eq_intCast]
    ring
  have hadd : ∀ x y : 𝓞 F, ev (qx (x + y)) = ev (qx x) + ev (qx y) := by
    intro x y
    rw [← map_add]
    apply hker'
    rw [map_add, ← hqx, ← hqx, ← hqx]
    ring
  have hzero : ev (qx 0) = 0 := by
    apply hker
    rw [← hqx, mul_zero]
  have hθ' : ev (qx θ) = (d : ZMod p) * ((l : ZMod p) * s) := by
    have h1 : ev (C d * X) = (d : ZMod p) * ((l : ZMod p) * s) := by
      show eval₂ (Int.castRingHom (ZMod p)) ((l : ZMod p) * s) (C d * X) = _
      rw [eval₂_mul, eval₂_C, eval₂_X, eq_intCast]
    rw [← h1]
    apply hker'
    rw [← hqx]; simp
  let ρ : 𝓞 F →+* ZMod p :=
    { toFun := fun x => ev (qx x) * (d : ZMod p)⁻¹
      map_one' := by
        show ev (qx 1) * (d : ZMod p)⁻¹ = 1
        rw [hone, mul_inv_cancel₀ hd]
      map_mul' := by
        intro x y
        show ev (qx (x * y)) * (d : ZMod p)⁻¹ =
          ev (qx x) * (d : ZMod p)⁻¹ * (ev (qx y) * (d : ZMod p)⁻¹)
        have h := hmul x y
        field_simp
        rw [← h]; ring
      map_zero' := by
        show ev (qx 0) * (d : ZMod p)⁻¹ = 0
        rw [hzero, zero_mul]
      map_add' := by
        intro x y
        show ev (qx (x + y)) * (d : ZMod p)⁻¹ =
          ev (qx x) * (d : ZMod p)⁻¹ + ev (qx y) * (d : ZMod p)⁻¹
        rw [hadd, add_mul] }
  refine ⟨ρ, ?_⟩
  show ev (qx θ) * (d : ZMod p)⁻¹ = (l : ZMod p) * s
  rw [hθ']
  field_simp

/-- For large `p` the homomorphisms `𝓞 F →+* ZMod p` are the roots of `f` modulo `p`, the
root being the residue of `a`. -/
theorem polyHomRoots (F : Type) [Field F] [NumberField F] (a : F) (f : ℤ[X]) :
    PolyHomRoots F a f := by
  intro h0 hadj hirr
  obtain ⟨l, θ, hl, hθ, hθtop⟩ := CPOLY_setup F a f h0 hadj hirr.ne_zero
  obtain ⟨d, hd, hD⟩ := CPOLY_exists_denominator F θ hθtop
  refine ⟨max l.natAbs d.natAbs, fun p hp hB => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlp : (l : ZMod p) ≠ 0 :=
    CPOLY_cast_ne_zero p l hl (lt_of_le_of_lt (le_max_left _ _) hB)
  have hdp : (d : ZMod p) ≠ 0 :=
    CPOLY_cast_ne_zero p d hd (lt_of_le_of_lt (le_max_right _ _) hB)
  -- the residue
  have hres : ∀ ρ : 𝓞 F →+* ZMod p, res F a p ρ = ρ θ * (l : ZMod p)⁻¹ := by
    intro ρ
    have h1 : ρ (l : 𝓞 F) = (l : ZMod p) := map_intCast ρ l
    have h2 := CPOLY_res_spec F a p ρ θ (l : 𝓞 F) (by rw [hθ]; simp) (by rw [h1]; exact hlp)
    rw [h2, h1]
  -- the residue is a root
  have hG : aeval θ (scaleRoots f l) = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_zero, ← aeval_algebraMap_apply]
    have h1 : algebraMap (𝓞 F) F θ = algebraMap ℤ F l * a := by
      show (θ : F) = _
      rw [hθ]; simp
    rw [h1]
    exact scaleRoots_aeval_eq_zero h0
  have hroot : ∀ ρ : 𝓞 F →+* ZMod p,
      (f.map (Int.castRingHom (ZMod p))).IsRoot (res F a p ρ) := by
    intro ρ
    have h1 := congrArg ρ hG
    rw [map_zero, CPOLY_hom_aeval] at h1
    have h2 : ρ θ = Int.castRingHom (ZMod p) l * res F a p ρ := by
      rw [hres, eq_intCast, mul_comm, inv_mul_cancel_right₀ hlp]
    rw [h2, scaleRoots_eval₂_mul] at h1
    rw [IsRoot.def, eval_map]
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by rw [eq_intCast]; exact hlp))
    · exact h3
  -- injective
  have hinj : ∀ ρ₁ ρ₂ : 𝓞 F →+* ZMod p, res F a p ρ₁ = res F a p ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ ρ₂ h
    rw [hres, hres] at h
    have hθeq : ρ₁ θ = ρ₂ θ := mul_right_cancel₀ (inv_ne_zero hlp) h
    ext x
    obtain ⟨q, hq⟩ := hD x
    have e1 := congrArg ρ₁ hq
    have e2 := congrArg ρ₂ hq
    rw [map_mul, map_intCast, CPOLY_hom_aeval] at e1 e2
    rw [hθeq, ← e2] at e1
    exact mul_left_cancel₀ hdp e1
  -- surjective
  have hsurj : ∀ s : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot s →
      ∃ ρ : 𝓞 F →+* ZMod p, res F a p ρ = s := by
    intro s hs
    rw [IsRoot.def, eval_map] at hs
    obtain ⟨ρ, hρ⟩ := CPOLY_exists_hom F a f h0 hirr l θ hθ d hD p hdp s hs
    refine ⟨ρ, ?_⟩
    rw [hres, hρ, mul_comm, inv_mul_cancel_left₀ hlp]
  refine ⟨Equiv.ofBijective (fun ρ => ⟨res F a p ρ, hroot ρ⟩) ⟨?_, ?_⟩, fun ρ => rfl⟩
  · intro ρ₁ ρ₂ h
    exact hinj ρ₁ ρ₂ (congrArg Subtype.val h)
  · rintro ⟨s, hs⟩
    obtain ⟨ρ, hρ⟩ := hsurj s hs
    exact ⟨ρ, Subtype.ext hρ⟩

end CMArtin

#print axioms CMArtin.CPOLY_res_spec
#print axioms CMArtin.CPOLY_exists_denominator
#print axioms CMArtin.CPOLY_setup
#print axioms CMArtin.CPOLY_exists_hom
#print axioms CMArtin.polyHomRoots
