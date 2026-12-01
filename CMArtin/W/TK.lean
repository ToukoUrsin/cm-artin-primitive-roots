/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, torus form, part TK: the order bound for the inert pairs (p, ρ0) (piece InertOrderBound).

For p > B ≥ c and ρ0 : 𝓞 F0 →+* ZMod p with p + 1 ≤ z * tidx the order o of the residue of a in
𝓞 F/𝔭𝓞 F (𝔭 = ker ρ0) is in [1, z], so β_o = u^o - c^o (u = c a) lies in 𝔭𝓞 F, a proper ideal
containing p, so p divides the non-zero integer N(β_o), which is at most (2 c^o)^d ≤ 2^((c+1) o d)
in absolute value (d = [F : ℚ]).  Hence at most z (c+1) z d primes, and at most [F0 : ℚ]
homomorphisms ρ0 for each.
Port of CMArtin/W/ORD.lean (pairOrderBound, part CO), 1 December 2026: the residue field 𝔽_p is
replaced by the ring 𝓞 F/𝔭𝓞 F, p - 1 by p + 1, "ρ β = 0 so p ∣ N β" by TK_dvd_norm.
-/
import Mathlib
import CMArtin.InterfacesT
import CMArtin.W.ORD

open Finset NumberField

namespace CMArtin

/-- The prime p lies in 𝔭𝓞 F. -/
lemma TK_p_mem (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) :
    (p : 𝓞 F) ∈ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) := by
  have h3 : (p : 𝓞 F) = algebraMap (𝓞 F0) (𝓞 F) (p : 𝓞 F0) := (map_natCast _ p).symm
  rw [h3]
  exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, map_natCast]; exact ZMod.natCast_self p)

/-- 𝔭𝓞 F is a proper ideal. -/
lemma TK_ne_top (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) (hp : p.Prime) (ρ0 : 𝓞 F0 →+* ZMod p) :
    (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  rw [Ideal.map_eq_top_iff (algebraMap (𝓞 F0) (𝓞 F)) (RingOfIntegers.algebraMap.injective F0 F)
    (algebraMap_isIntegral_iff.2 inferInstance)] at h
  exact (RingHom.ker_ne_top ρ0) h

/-- A natural number prime to p is a unit modulo 𝔭𝓞 F. -/
lemma TK_unit (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (p : ℕ) (hp : p.Prime) (ρ0 : 𝓞 F0 →+* ZMod p) (c : ℕ) (hpc : ¬ p ∣ c) :
    IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) := by
  have hcop : IsCoprime (c : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc).symm
  obtain ⟨m, n, hmn⟩ := hcop
  have h1 : (m : 𝓞 F) * (c : 𝓞 F) + (n : 𝓞 F) * (p : 𝓞 F) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 F)) hmn
    simpa using h
  have h2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) h1
  rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (TK_p_mem F0 F p ρ0), mul_zero,
    add_zero, map_one] at h2
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h2)

/-- The residue in 𝓞 F/𝔭𝓞 F does not depend on the representation a = u/v.
(The same statement as TO_resQ_spec of CMArtin/W/TO.lean, proved again so that this file only
depends on the interface and ORD.lean.) -/
lemma TK_resQ_spec (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (p : ℕ) (ρ0 : 𝓞 F0 →+* ZMod p) (u v : 𝓞 F)
    (huv : (v : F) * a = (u : F))
    (hv : IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) :
    resQ F0 F a p ρ0 = Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) := by
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) :=
    ⟨u, v, huv, hv⟩
  obtain ⟨u', v', h1, h2, hr⟩ : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧
      IsUnit (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') ∧
      resQ F0 F a p ρ0 =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
        Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') := by
    rw [resQ, dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  have key : u' * v = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    show (u' : F) * (v : F) = (u : F) * (v' : F)
    rw [← h1, ← huv]; ring
  have key2 := congrArg (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))) key
  rw [map_mul, map_mul] at key2
  have e1 := Ring.mul_inverse_cancel _ hv
  have e2 := Ring.mul_inverse_cancel _ h2
  rw [hr]
  linear_combination
    (-(Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u' *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v'))) * e1 +
    (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v)) * e2 +
    Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v) *
      Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) v') * key2

/-- A proper ideal containing the prime p and β forces p ∣ N(β). -/
lemma TK_dvd_norm (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊤) (hpI : (p : 𝓞 F) ∈ I) (β : 𝓞 F) (hβ : β ∈ I) :
    p ∣ (Algebra.norm ℤ β).natAbs := by
  by_contra hnd
  have hm : ((Ideal.absNorm (Ideal.span ({β} : Set (𝓞 F))) : ℕ) : 𝓞 F) ∈
      Ideal.span ({β} : Set (𝓞 F)) := Ideal.absNorm_mem _
  rw [Ideal.absNorm_span_singleton] at hm
  have hN : (((Algebra.norm ℤ β).natAbs : ℕ) : 𝓞 F) ∈ I :=
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 hβ)) hm
  have hcop : IsCoprime (((Algebra.norm ℤ β).natAbs : ℕ) : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  obtain ⟨m, n, hmn⟩ := hcop
  have h1 : (m : 𝓞 F) * (((Algebra.norm ℤ β).natAbs : ℕ) : 𝓞 F) + (n : 𝓞 F) * (p : 𝓞 F) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 F)) hmn
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  refine hI ((Ideal.eq_top_iff_one I).2 ?_)
  rw [← h1]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hN) (Ideal.mul_mem_left _ _ hpI)

theorem inertOrderBound (F0 F : Type) [Field F0] [NumberField F0] [Field F] [NumberField F]
    [Algebra F0 F] (a : F) (h : CMData F0 F a) (c : ℕ) (hc : Clears F a c)
    (hfin : HomFinite) (hcard : HomCardLe) :
    ∀ B : ℕ, c ≤ B → InertOrderBound F0 F a B := by
  intro B hcB
  have ha := h.norm
  have hnu := h.nu
  obtain ⟨hc0, hca, -⟩ := hc
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Module.finrank ℚ F := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, d0 = Module.finrank ℚ F0 := ⟨_, rfl⟩
  refine ⟨(((c + 1) * d * d0 : ℕ) : ℝ), fun z N => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, (u : F) = (c : F) * a := ⟨⟨_, hca⟩, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ,
      ∀ m, n m = (Algebra.norm ℤ (u ^ m - (c : 𝓞 F) ^ m)).natAbs := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (Finset.Icc 1 z).biUnion (fun m => (n m).primeFactors) := ⟨_, rfl⟩
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.2 hc0
  have hcoe : ∀ m : ℕ, ((u ^ m - (c : 𝓞 F) ^ m : 𝓞 F) : F) = ((c : F) * a) ^ m - (c : F) ^ m := by
    intro m
    show algebraMap (𝓞 F) F (u ^ m - (c : 𝓞 F) ^ m) = _
    rw [map_sub, map_pow, map_pow, map_natCast, ← hu]
  -- the norms are not zero
  have hn0 : ∀ m, 1 ≤ m → n m ≠ 0 := by
    intro m hm h0
    rw [hn, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] at h0
    have h1 := hcoe m
    have h2 : ((0 : 𝓞 F) : F) = 0 := map_zero _
    rw [h0, h2, mul_pow] at h1
    refine hnu m (by omega) (mul_left_cancel₀ (pow_ne_zero m hcF) ?_)
    rw [mul_one]
    exact (sub_eq_zero.1 h1.symm)
  -- the norms are small
  have hnle : ∀ m, 1 ≤ m → n m ≤ 2 ^ ((c + 1) * m * d) := by
    intro m hm
    have hB : ∀ φ : F →+* ℂ,
        ‖φ ((u ^ m - (c : 𝓞 F) ^ m : 𝓞 F) : F)‖ ≤ ((2 * c ^ m : ℕ) : ℝ) := by
      intro φ
      rw [hcoe, map_sub, map_pow, map_pow, map_mul, map_natCast]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, norm_mul, ha φ, mul_one, Complex.norm_natCast]
      push_cast
      linarith
    have h1 := CO_natAbs_norm_le F _ _ hB
    rw [← hd] at h1
    rw [hn]
    refine h1.trans ?_
    have h2 : 2 * c ^ m ≤ 2 ^ ((c + 1) * m) := by
      have h3 : c ^ m ≤ 2 ^ (c * m) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
      have h4 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc 2 * c ^ m ≤ 2 ^ m * 2 ^ (c * m) := Nat.mul_le_mul h4 h3
        _ = 2 ^ ((c + 1) * m) := by rw [← pow_add]; congr 1; ring
    calc (2 * c ^ m) ^ d ≤ (2 ^ ((c + 1) * m)) ^ d := Nat.pow_le_pow_left h2 d
      _ = 2 ^ ((c + 1) * m * d) := (pow_mul _ _ _).symm
  -- the primes of the pairs lie in T
  have hmem : ∀ p : ℕ, p.Prime → ∀ ρ0 : 𝓞 F0 →+* ZMod p, B < p →
      p + 1 ≤ z * tidx F0 F a p ρ0 → p ∈ T := by
    intro p hp ρ0 hBp hle
    have hpc : ¬ p ∣ c := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) h) (by omega)
    have hunit := TK_unit F0 F p hp ρ0 c hpc
    have hres := TK_resQ_spec F0 F a p ρ0 u (c : 𝓞 F)
      (by rw [hu]; simp) hunit
    obtain ⟨o, ho⟩ : ∃ o, o = orderOf (resQ F0 F a p ρ0) := ⟨_, rfl⟩
    have hidx : tidx F0 F a p ρ0 = (p + 1) / o := by rw [ho]; rfl
    rw [hidx] at hle
    have hq : 0 < (p + 1) / o := by
      rcases Nat.eq_zero_or_pos ((p + 1) / o) with h0 | h0
      · rw [h0, mul_zero] at hle; omega
      · exact h0
    have ho1 : 1 ≤ o := by
      rcases Nat.eq_zero_or_pos o with h0 | h0
      · rw [h0, Nat.div_zero] at hq; omega
      · exact h0
    have hoz : o ≤ z :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_div_le (p + 1) o).trans hle) hq
    have hpow : resQ F0 F a p ρ0 ^ o = 1 := by rw [ho]; exact pow_orderOf_eq_one _
    have hpow2 : Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ o =
        Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ^ o := by
      have e := Ring.inverse_mul_cancel _ hunit
      calc Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ o
          = Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u ^ o *
            (Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))
              (c : 𝓞 F)) *
              Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F)) ^ o := by
            rw [e, one_pow, mul_one]
        _ = (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) u *
            Ring.inverse (Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)))
              (c : 𝓞 F))) ^ o *
            Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ^ o := by
            ring
        _ = Ideal.Quotient.mk ((RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F))) (c : 𝓞 F) ^ o := by
            rw [← hres, hpow, one_mul]
    have hβ : u ^ o - (c : 𝓞 F) ^ o ∈ (RingHom.ker ρ0).map (algebraMap (𝓞 F0) (𝓞 F)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow, hpow2, sub_self]
    have hdvd := TK_dvd_norm F p hp _ (TK_ne_top F0 F p hp ρ0) (TK_p_mem F0 F p ρ0) _ hβ
    rw [← hn] at hdvd
    rw [hT, Finset.mem_biUnion]
    exact ⟨o, Finset.mem_Icc.2 ⟨ho1, hoz⟩, Nat.mem_primeFactors.2 ⟨hp, hdvd, hn0 o ho1⟩⟩
  -- T is small
  have hTcard : T.card ≤ z * ((c + 1) * z * d) := by
    rw [hT]
    refine card_biUnion_le.trans ?_
    calc ∑ m ∈ Finset.Icc 1 z, (n m).primeFactors.card
        ≤ ∑ m ∈ Finset.Icc 1 z, (c + 1) * z * d := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          refine (CO_card_primeFactors_le (hn0 m hm.1) (hnle m hm.1)).trans ?_
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm.2)
      _ = z * ((c + 1) * z * d) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  -- at most d0 pairs above each prime of T, none above the others
  have hterm : ∀ p ∈ N.primesBelow,
      Nat.card {ρ0 : 𝓞 F0 →+* ZMod p //
        ¬ SplitsAt F0 F p ρ0 ∧ (B < p ∧ p + 1 ≤ z * tidx F0 F a p ρ0)} ≤
        if p ∈ T then d0 else 0 := by
    intro p hpN
    have hp := Nat.prime_of_mem_primesBelow hpN
    split_ifs with hpT
    · have := hfin F0 p hp
      rw [hd0]
      exact (Finite.card_subtype_le _).trans (hcard F0 p hp)
    · have : IsEmpty {ρ0 : 𝓞 F0 →+* ZMod p //
          ¬ SplitsAt F0 F p ρ0 ∧ (B < p ∧ p + 1 ≤ z * tidx F0 F a p ρ0)} :=
        ⟨fun x => hpT (hmem p hp x.1 x.2.2.1 x.2.2.2)⟩
      exact (Nat.card_of_isEmpty).le
  have hcount : inertCount F0 F a (fun p i => B < p ∧ p + 1 ≤ z * i) N ≤ T.card * d0 := by
    unfold inertCount
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have h1 : (inertCount F0 F a (fun p i => B < p ∧ p + 1 ≤ z * i) N : ℝ) ≤
      ((z * ((c + 1) * z * d) * d0 : ℕ) : ℝ) := by
    exact_mod_cast hcount.trans (Nat.mul_le_mul_right _ hTcard)
  rw [Real.rpow_two]
  push_cast at h1 ⊢
  have h2 : (0 : ℝ) ≤ ((c : ℝ) + 1) * d * d0 := by positivity
  nlinarith

end CMArtin

#print axioms CMArtin.inertOrderBound
