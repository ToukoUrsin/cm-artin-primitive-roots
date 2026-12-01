/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

HOM (part CH1): the ring homomorphisms `𝓞 K →+* ZMod p` are the prime ideals of norm `p`.
`CMArtin.homFinite : HomFinite`, `CMArtin.homCardLe : HomCardLe`, `CMArtin.homQh : HomQh`.
-/
import Mathlib
import CMArtin.Interfaces

open Finset NumberField Ideal
open scoped Classical

namespace CMArtin

noncomputable section

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- A ring homomorphism to `ZMod p` is determined by its kernel. -/
lemma CH1_eq_of_ker_eq (p : ℕ) [Fact p.Prime] (ρ ρ' : 𝓞 K →+* ZMod p)
    (h : RingHom.ker ρ = RingHom.ker ρ') : ρ = ρ' := by
  refine RingHom.ext fun x => ?_
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (ρ x)
  have h1 : x - (n : 𝓞 K) ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, sub_self]
  rw [h, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h1
  rw [h1, hn]

/-- The kernel of a ring homomorphism to `ZMod p` has norm `p`. -/
lemma CH1_absNorm_ker (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) :
    absNorm (RingHom.ker ρ) = p := by
  rw [absNorm_apply, Submodule.cardQuot_apply]
  have e := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective ρ)
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod p)

/-- A prime ideal of norm `p` is the kernel of a ring homomorphism to `ZMod p`. -/
lemma CH1_exists_hom (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : absNorm P = p) :
    ∃ ρ : 𝓞 K →+* ZMod p, RingHom.ker ρ = P := by
  have hc : Nat.card (𝓞 K ⧸ P) = p := by
    rw [← hP, absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hc' : Fintype.card (𝓞 K ⧸ P) = p := by rw [← Nat.card_eq_fintype_card, hc]
  let e : ZMod p ≃+* (𝓞 K ⧸ P) := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp hc'
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P), ?_⟩
  rw [RingHom.ker_equiv_comp, Ideal.mk_ker]

/-- The map `ρ ↦ (ker ρ, 0)` to the index set of `L0.qh K p`. -/
def CH1_toU (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) :
    {u : L0.q8 K × ℕ // L0.vd K u = p} :=
  ⟨(⟨RingHom.ker ρ, RingHom.ker_isPrime ρ, fun h => by
      have := CH1_absNorm_ker K p ρ
      rw [h, Ideal.absNorm_bot] at this
      exact (Fact.out : p.Prime).ne_zero this.symm⟩, 0), by
    rw [L0.vd]
    simpa using CH1_absNorm_ker K p ρ⟩

lemma CH1_toU_bijective (p : ℕ) [Fact p.Prime] : Function.Bijective (CH1_toU K p) := by
  constructor
  · intro ρ ρ' h
    apply CH1_eq_of_ker_eq K p
    have := congrArg (fun u : {u : L0.q8 K × ℕ // L0.vd K u = p} => u.val.1.val) h
    exact this
  · rintro ⟨⟨⟨P, hP1, hP2⟩, j⟩, hu⟩
    have hu' : absNorm P ^ (j + 1) = p := hu
    obtain ⟨hN, hj⟩ := ((Fact.out : p.Prime).pow_eq_iff).mp hu'
    obtain rfl : j = 0 := by omega
    obtain ⟨ρ, hρ⟩ := CH1_exists_hom K p Fact.out P hN
    refine ⟨ρ, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hρ
    · rfl

lemma CH1_absNorm_of_vd (p : ℕ) (hp : p.Prime) (u : {u : L0.q8 K × ℕ // L0.vd K u = p}) :
    absNorm u.val.1.val = p := by
  have hu : absNorm u.val.1.val ^ (u.val.2 + 1) = p := u.property
  exact (hp.pow_eq_iff.mp hu).1

theorem homQh : HomQh := by
  intro K _ _ p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [L0.qh]
  rw [tsum_congr (fun u : {u : L0.q8 K × ℕ // L0.vd K u = p} => by
    rw [CH1_absNorm_of_vd K p hp u]), tsum_const, nsmul_eq_mul,
    Nat.card_congr (Equiv.ofBijective _ (CH1_toU_bijective K p))]

theorem homFinite : HomFinite := by
  intro K _ _ p hp
  have : Fact p.Prime := ⟨hp⟩
  let b := RingOfIntegers.basis K
  refine Finite.of_injective (fun (ρ : 𝓞 K →+* ZMod p) i => ρ (b i)) ?_
  intro ρ ρ' h
  have hl : ρ.toAddMonoidHom.toIntLinearMap = ρ'.toAddMonoidHom.toIntLinearMap :=
    b.ext fun i => congrFun h i
  exact RingHom.ext fun x => LinearMap.congr_fun hl x

theorem homCardLe : HomCardLe := by
  intro K _ _ p hp
  have h1 := L0.qdl K p
  rw [homQh K p hp, ArithmeticFunction.vonMangoldt_apply_prime hp] at h1
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact_mod_cast le_of_mul_le_mul_right h1 hlog

end

end CMArtin

#print axioms CMArtin.homFinite
#print axioms CMArtin.homCardLe
#print axioms CMArtin.homQh
