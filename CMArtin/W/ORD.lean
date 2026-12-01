/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

CMArtin, part CO: the order bound for pairs (p, ρ) (piece PairOrderBound).

For p > c and ρ : 𝓞 F →+* ZMod p with p - 1 ≤ z * idx F a p ρ the order o of the residue of a is in
[1, z], so ρ kills β_o = u^o - c^o (u = c a), so p divides the non-zero integer N(β_o), which is at
most (2 c^o)^d ≤ 2^((c+1) o d) in absolute value (d = [F : ℚ]).  Hence at most z (c+1) z d primes,
and at most d homomorphisms for each.
Shape of the counting argument: LucasArtin/W/ORD.lean (torusOrderBound).  The lemma CO_res_eq is
clears_res of CMArtin/W/RES.lean (part CR) proved again here (1 December 2026), so that this file
only depends on the interface.
-/
import Mathlib
import CMArtin.Interfaces

open Finset NumberField

namespace CMArtin

/-- The residue of `a` from a clearing integer: `res = ρ(c a) / c` for `p ∤ c`. -/
lemma CO_res_eq (F : Type) [Field F] [NumberField F] (a : F) (c p : ℕ) (hp : p.Prime)
    (hpc : ¬ p ∣ c) (ρ : 𝓞 F →+* ZMod p) (u : 𝓞 F) (hu : (u : F) = (c : F) * a) :
    res F a p ρ = ρ u * ((c : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hcp : (c : ZMod p) ≠ 0 := fun h => hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
  have hv : ρ (c : 𝓞 F) ≠ 0 := by rw [map_natCast]; exact hcp
  have h : ∃ u v : 𝓞 F, (v : F) * a = (u : F) ∧ ρ v ≠ 0 :=
    ⟨u, (c : 𝓞 F), by rw [hu]; simp, hv⟩
  obtain ⟨u', v', h1, h2, hr⟩ : ∃ u' v' : 𝓞 F, (v' : F) * a = (u' : F) ∧ ρ v' ≠ 0 ∧
      res F a p ρ = ρ u' * (ρ v')⁻¹ := by
    rw [res, dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2, rfl⟩
  have key : u' * (c : 𝓞 F) = u * v' := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, map_natCast]
    show (u' : F) * (c : F) = (u : F) * (v' : F)
    rw [← h1, hu]; ring
  have key2 : ρ u' * (c : ZMod p) = ρ u * ρ v' := by
    rw [← map_natCast ρ c, ← map_mul, key, map_mul]
  rw [hr, eq_mul_inv_iff_mul_eq₀ hcp, mul_right_comm, key2, mul_inv_cancel_right₀ h2]

/-- A non-zero `n ≤ 2^k` has at most `k` prime divisors. -/
lemma CO_card_primeFactors_le {n k : ℕ} (hn : n ≠ 0) (h : n ≤ 2 ^ k) :
    n.primeFactors.card ≤ k := by
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans (h2.trans h))

/-- `|N(x)| ≤ B^d` if `|φ x| ≤ B` at every embedding. -/
lemma CO_abs_norm_le (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) :
    |((Algebra.norm ℚ x : ℚ) : ℝ)| ≤ B ^ Module.finrank ℚ F := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) (fun w _ => ?_)
  refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
  rw [← InfinitePlace.norm_embedding_eq]
  exact h _

lemma CO_natAbs_norm_le (F : Type) [Field F] [NumberField F] (β : 𝓞 F) (B : ℕ)
    (h : ∀ φ : F →+* ℂ, ‖φ (β : F)‖ ≤ (B : ℝ)) :
    (Algebra.norm ℤ β).natAbs ≤ B ^ Module.finrank ℚ F := by
  have h1 := CO_abs_norm_le F (β : F) B h
  rw [← Algebra.coe_norm_int] at h1
  have h2 : (((Algebra.norm ℤ β).natAbs : ℕ) : ℝ) ≤ ((B ^ Module.finrank ℚ F : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast at h1 ⊢
    exact h1
  exact_mod_cast h2

/-- A prime ideal of degree one containing `β` lies above a prime dividing `N(β)`. -/
lemma CO_dvd_norm (F : Type) [Field F] [NumberField F] (p : ℕ) (ρ : 𝓞 F →+* ZMod p) (β : 𝓞 F)
    (h : ρ β = 0) : p ∣ (Algebra.norm ℤ β).natAbs := by
  have hm : ((Ideal.absNorm (Ideal.span ({β} : Set (𝓞 F))) : ℕ) : 𝓞 F) ∈
      Ideal.span ({β} : Set (𝓞 F)) := Ideal.absNorm_mem _
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at hm
  obtain ⟨t, ht⟩ := hm
  have h1 := congrArg ρ ht
  rw [map_natCast, map_mul, h, zero_mul] at h1
  exact (ZMod.natCast_eq_zero_iff _ _).1 h1

theorem pairOrderBound (F : Type) [Field F] [NumberField F] (a : F) (c : ℕ) (hc : Clears F a c)
    (ha : ∀ φ : F →+* ℂ, ‖φ a‖ = 1) (hnu : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) (hfin : HomFinite)
    (hcard : HomCardLe) : PairOrderBound F a c := by
  obtain ⟨hc0, hca, -⟩ := hc
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Module.finrank ℚ F := ⟨_, rfl⟩
  refine ⟨(((c + 1) * d * d : ℕ) : ℝ), fun z N => ?_⟩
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
  have hmem : ∀ p : ℕ, p.Prime → ∀ ρ : 𝓞 F →+* ZMod p, c < p → p - 1 ≤ z * idx F a p ρ →
      p ∈ T := by
    intro p hp ρ hcp hle
    have : Fact p.Prime := ⟨hp⟩
    have hpc : ¬ p ∣ c := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) h) (by omega)
    have hcz : (c : ZMod p) ≠ 0 := fun h => hpc ((ZMod.natCast_eq_zero_iff c p).mp h)
    have hres := CO_res_eq F a c p hp hpc ρ u hu
    have hp2 := hp.two_le
    obtain ⟨o, ho⟩ : ∃ o, o = orderOf (res F a p ρ) := ⟨_, rfl⟩
    have hidx : idx F a p ρ = (p - 1) / o := by rw [ho]; rfl
    rw [hidx] at hle
    have hq : 0 < (p - 1) / o := by
      rcases Nat.eq_zero_or_pos ((p - 1) / o) with h0 | h0
      · rw [h0, mul_zero] at hle; omega
      · exact h0
    have ho1 : 1 ≤ o := by
      rcases Nat.eq_zero_or_pos o with h0 | h0
      · rw [h0, Nat.div_zero] at hq; omega
      · exact h0
    have hoz : o ≤ z :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_div_le (p - 1) o).trans hle) hq
    have hpow : res F a p ρ ^ o = 1 := by rw [ho]; exact pow_orderOf_eq_one _
    have hβ : ρ (u ^ o - (c : 𝓞 F) ^ o) = 0 := by
      rw [map_sub, map_pow, map_pow, map_natCast, sub_eq_zero]
      rw [hres, mul_pow, inv_pow] at hpow
      exact (mul_inv_eq_one₀ (pow_ne_zero o hcz)).1 hpow
    have hdvd := CO_dvd_norm F p ρ _ hβ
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
  -- at most d pairs above each prime of T, none above the others
  have hterm : ∀ p ∈ N.primesBelow,
      Nat.card {ρ : 𝓞 F →+* ZMod p // c < p ∧ p - 1 ≤ z * idx F a p ρ} ≤
        if p ∈ T then d else 0 := by
    intro p hpN
    have hp := Nat.prime_of_mem_primesBelow hpN
    split_ifs with hpT
    · have := hfin F p hp
      rw [hd]
      exact (Finite.card_subtype_le _).trans (hcard F p hp)
    · have : IsEmpty {ρ : 𝓞 F →+* ZMod p // c < p ∧ p - 1 ≤ z * idx F a p ρ} :=
        ⟨fun x => hpT (hmem p hp x.1 x.2.1 x.2.2)⟩
      exact (Nat.card_of_isEmpty).le
  have hcount : pairCount F a (fun p i => c < p ∧ p - 1 ≤ z * i) N ≤ T.card * d := by
    unfold pairCount
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have h1 : (pairCount F a (fun p i => c < p ∧ p - 1 ≤ z * i) N : ℝ) ≤
      ((z * ((c + 1) * z * d) * d : ℕ) : ℝ) := by
    exact_mod_cast hcount.trans (Nat.mul_le_mul_right _ hTcard)
  rw [Real.rpow_two]
  push_cast at h1 ⊢
  have h2 : (0 : ℝ) ≤ ((c : ℝ) + 1) * d * d := by positivity
  nlinarith

end CMArtin

#print axioms CMArtin.pairOrderBound
