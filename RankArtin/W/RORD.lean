/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Gupta–Murty: at most `O(z^{1 + 1/r})` primes `p` have `|Γ_p| ≤ z`, for `r` distinct primes.
-/
import Mathlib
import RankArtin.Interfaces
import RankArtin.W.GIDX
import ArtinPrimitiveRoots.W.ORD

open Finset

namespace RankArtin

open scoped Classical

/-- `∏_{ℓ ∈ S} ℓ ^ u ℓ`. -/
def RORD_P (S : Finset ℕ) (u : S → ℕ) : ℕ := ∏ ℓ : S, (ℓ : ℕ) ^ u ℓ

lemma RORD_P_le (S : Finset ℕ) (u : S → ℕ) (D : ℕ) (hu : ∀ ℓ, u ℓ ≤ D) (hL : 1 ≤ S.sup id) :
    RORD_P S u ≤ (S.sup id) ^ (D * S.card) := by
  unfold RORD_P
  calc ∏ ℓ : S, (ℓ : ℕ) ^ u ℓ ≤ ∏ _ℓ : S, (S.sup id) ^ D := by
        refine Finset.prod_le_prod fun ℓ _ => ?_
        have h1 : (ℓ : ℕ) ≤ S.sup id := Finset.le_sup (f := id) ℓ.2
        exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hL (hu ℓ))
    _ = (S.sup id) ^ (D * S.card) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]

lemma RORD_not_dvd (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (v : S → ℕ) (ℓ₀ : S) (h0 : v ℓ₀ = 0) :
    ¬ (ℓ₀ : ℕ) ∣ RORD_P S v := by
  intro h
  unfold RORD_P at h
  obtain ⟨ℓ, -, hℓ⟩ := (hS ℓ₀ ℓ₀.2).prime.exists_mem_finset_dvd h
  have h1 : (ℓ₀ : ℕ) ∣ ℓ := (hS ℓ₀ ℓ₀.2).dvd_of_dvd_pow hℓ
  have h2 : (ℓ₀ : ℕ) = ℓ := (Nat.prime_dvd_prime_iff_eq (hS ℓ₀ ℓ₀.2) (hS ℓ ℓ.2)).1 h1
  have h3 : ℓ₀ = ℓ := Subtype.ext h2
  subst h3
  rw [h0, pow_zero] at hℓ
  exact (hS ℓ₀ ℓ₀.2).one_lt.ne' (Nat.dvd_one.1 hℓ)

/-- Unique factorisation: exponent vectors with disjoint supports give different products. -/
lemma RORD_P_ne (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (u v : S → ℕ)
    (hd : ∀ ℓ, u ℓ = 0 ∨ v ℓ = 0) (hne : u ≠ v) : RORD_P S u ≠ RORD_P S v := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.1 hne
  intro heq
  have key : ∀ a b : S → ℕ, a ℓ₀ ≠ 0 → b ℓ₀ = 0 → RORD_P S a ≠ RORD_P S b := by
    intro a b ha hb hab
    apply RORD_not_dvd S hS b ℓ₀ hb
    rw [← hab]
    exact dvd_trans (dvd_pow_self _ ha)
      (Finset.dvd_prod_of_mem (fun ℓ : S => (ℓ : ℕ) ^ a ℓ) (Finset.mem_univ ℓ₀))
  rcases hd ℓ₀ with h | h
  · exact key v u (fun h' => hℓ₀ (h.trans h'.symm)) h heq.symm
  · exact key u v (fun h' => hℓ₀ (h'.trans h.symm)) h heq

/-- `|∏_{d ℓ > D} ℓ^{d ℓ - D} - ∏_{d ℓ < D} ℓ^{D - d ℓ}|`. -/
def RORD_M (S : Finset ℕ) (D : ℕ) (d : S → Fin (2 * D + 1)) : ℕ :=
  Int.natAbs ((RORD_P S (fun ℓ => (d ℓ : ℕ) - D) : ℤ) - (RORD_P S (fun ℓ => D - (d ℓ : ℕ)) : ℤ))

lemma RORD_M_card (S : Finset ℕ) (D : ℕ) (d : S → Fin (2 * D + 1)) (hL : 1 ≤ S.sup id) :
    (RORD_M S D d).primeFactors.card ≤ S.sup id * (D * S.card) := by
  rcases Nat.eq_zero_or_pos (RORD_M S D d) with h | h
  · rw [h]; simp
  · have h1 : RORD_M S D d ≤ (S.sup id) ^ (D * S.card) := by
      have hA := RORD_P_le S (fun ℓ => (d ℓ : ℕ) - D) D (fun ℓ => by have := (d ℓ).2; omega) hL
      have hB := RORD_P_le S (fun ℓ => D - (d ℓ : ℕ)) D (fun ℓ => by omega) hL
      unfold RORD_M
      omega
    have h2 : (S.sup id) ^ (D * S.card) ≤ 2 ^ (S.sup id * (D * S.card)) := by
      calc (S.sup id) ^ (D * S.card) ≤ (2 ^ S.sup id) ^ (D * S.card) :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (S.sup id * (D * S.card)) := (pow_mul _ _ _).symm
    have h3 := (Artin.ORD_two_pow_card_primeFactors_le h.ne').trans (h1.trans h2)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3

/-- Pigeonhole: if `|Γ_p| < (D+1)^r` then `p` divides some `M(d) ≠ 0`. -/
lemma RORD_mem (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (D p : ℕ) (hp : p.Prime)
    (hnd : ∀ ℓ ∈ S, ¬ p ∣ ℓ) (hord : gord S p < (D + 1) ^ S.card) :
    ∃ d : S → Fin (2 * D + 1), p ∈ (RORD_M S D d).primeFactors := by
  have := Fact.mk hp
  have hmem : ∀ e : S → Fin (D + 1), ∏ ℓ : S, ((ℓ : ℕ) : ZMod p) ^ (e ℓ : ℕ) ∈ gen S p := fun e =>
    Submonoid.prod_mem _ fun ℓ _ =>
      Submonoid.pow_mem _ (show ((ℓ : ℕ) : ZMod p) ∈ gen S p from
        Submonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.2 ℓ.2))) _
  let f : (S → Fin (D + 1)) → gen S p := fun e => ⟨_, hmem e⟩
  have hcard : Fintype.card (gen S p) < Fintype.card (S → Fin (D + 1)) := by
    have h1 : Fintype.card (S → Fin (D + 1)) = (D + 1) ^ S.card := by simp
    rw [h1, ← Nat.card_eq_fintype_card]
    exact hord
  obtain ⟨e, e', hne, hfe⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hprod : ∏ ℓ : S, ((ℓ : ℕ) : ZMod p) ^ (e ℓ : ℕ) = ∏ ℓ : S, ((ℓ : ℕ) : ZMod p) ^ (e' ℓ : ℕ) :=
    congrArg Subtype.val hfe
  have hdlt : ∀ ℓ : S, (e ℓ : ℕ) + D - (e' ℓ : ℕ) < 2 * D + 1 := fun ℓ => by
    have := (e ℓ).2; have := (e' ℓ).2; omega
  refine ⟨fun ℓ => ⟨(e ℓ : ℕ) + D - (e' ℓ : ℕ), hdlt ℓ⟩, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : S → ℕ, u = fun ℓ => (e ℓ : ℕ) + D - (e' ℓ : ℕ) - D := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : S → ℕ, v = fun ℓ => D - ((e ℓ : ℕ) + D - (e' ℓ : ℕ)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : S → ℕ, c = fun ℓ => min (e ℓ : ℕ) (e' ℓ : ℕ) := ⟨_, rfl⟩
  have hue : ∀ ℓ, (e ℓ : ℕ) = u ℓ + c ℓ := fun ℓ => by
    have := (e ℓ).2; have := (e' ℓ).2; simp only [hu, hc]; omega
  have hve : ∀ ℓ, (e' ℓ : ℕ) = v ℓ + c ℓ := fun ℓ => by
    have := (e ℓ).2; have := (e' ℓ).2; simp only [hv, hc]; omega
  have hC : (∏ ℓ : S, ((ℓ : ℕ) : ZMod p) ^ c ℓ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ℓ _ => pow_ne_zero _ (by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd ℓ ℓ.2)
  have hAB : ((RORD_P S u : ℕ) : ZMod p) = ((RORD_P S v : ℕ) : ZMod p) := by
    apply mul_right_cancel₀ hC
    unfold RORD_P
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [← pow_add, ← hue, ← hve]
    exact hprod
  have hdvd : (p : ℤ) ∣ (RORD_P S u : ℤ) - (RORD_P S v : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hAB, sub_self]
  have hneP : RORD_P S u ≠ RORD_P S v := by
    refine RORD_P_ne S hS u v (fun ℓ => by simp only [hu, hv]; omega) ?_
    intro huv
    apply hne
    funext ℓ
    have h0 := congrFun huv ℓ
    have h1 := hue ℓ
    have h2 := hve ℓ
    exact Fin.ext (by omega)
  have hne' : (RORD_P S u : ℤ) - (RORD_P S v : ℤ) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast hneP)
  rw [Nat.mem_primeFactors]
  subst hu hv
  exact ⟨hp, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hne'⟩

theorem rankOrderBound : RankOrderBound := by
  intro S hne hS
  have hr0 : S.card ≠ 0 := (Finset.card_pos.2 hne).ne'
  have hL1 : 1 ≤ S.sup id := by
    obtain ⟨ℓ, hℓ⟩ := hne
    exact (hS ℓ hℓ).one_le.trans (Finset.le_sup (f := id) hℓ)
  refine ⟨3 ^ S.card * (S.sup id : ℕ) * S.card, fun z N => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = S.card := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = S.sup id := ⟨_, rfl⟩
  rw [← hr, ← hL]
  rw [← hr] at hr0
  rw [← hL] at hL1
  -- the choice of `D`
  have hex : ∃ D, z < (D + 1) ^ r := ⟨z, (Nat.lt_succ_self z).trans_le (Nat.le_self_pow hr0 _)⟩
  obtain ⟨D, hD1, hD2⟩ : ∃ D, z < (D + 1) ^ r ∧ D ^ r ≤ z := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, zero_pow hr0]; exact Nat.zero_le _
    · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h] at hmin
      exact not_lt.1 hmin
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.univ : Finset (S → Fin (2 * D + 1))).biUnion
      (fun d => (RORD_M S D d).primeFactors) := ⟨_, rfl⟩
  have hTcard : T.card ≤ (2 * D + 1) ^ r * (L * (D * r)) := by
    rw [hT]
    refine card_biUnion_le.trans ?_
    calc ∑ d : S → Fin (2 * D + 1), (RORD_M S D d).primeFactors.card
        ≤ ∑ _d : S → Fin (2 * D + 1), L * (D * r) :=
          Finset.sum_le_sum fun d _ => by rw [hL, hr]; exact RORD_M_card S D d (hL ▸ hL1)
      _ = (2 * D + 1) ^ r * (L * (D * r)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hr]; simp
  have hsub : #{p ∈ N.primesBelow | L < p ∧ p - 1 ≤ z * gindex S p} ≤ T.card := by
    refine card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp
    obtain ⟨hpN, hLp, hle⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpN
    have hnd : ∀ ℓ ∈ S, ¬ p ∣ ℓ := fun ℓ hℓ h => by
      have h1 := Nat.le_of_dvd (hS ℓ hℓ).pos h
      have h2 : ℓ ≤ S.sup id := Finset.le_sup (f := id) hℓ
      omega
    obtain ⟨hmul, -, -⟩ := gIndexLemmas S p hpp hnd
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
    have hipos : 0 < gindex S p := by
      rcases Nat.eq_zero_or_pos (gindex S p) with h | h
      · rw [h, mul_zero] at hmul; omega
      · exact h
    have hoz : gord S p ≤ z := by
      have h1 : gord S p * gindex S p ≤ z * gindex S p := hmul.le.trans hle
      exact Nat.le_of_mul_le_mul_right h1 hipos
    obtain ⟨d, hd⟩ := RORD_mem S hS D p hpp hnd (hr ▸ (hoz.trans_lt hD1))
    rw [hT, Finset.mem_biUnion]
    exact ⟨d, Finset.mem_univ _, hd⟩
  have hzr : (0 : ℝ) ≤ (z : ℝ) ^ (1 + 1 / (r : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg z) _
  have hc : (0 : ℝ) ≤ 3 ^ r * (L : ℝ) * r := by positivity
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have h0 : #{p ∈ N.primesBelow | L < p ∧ p - 1 ≤ z * gindex S p} = 0 := by
      subst hD0
      simp only [mul_zero, zero_mul] at hTcard
      omega
    rw [h0, Nat.cast_zero]
    exact mul_nonneg hc (by linarith)
  · have hz1 : 1 ≤ z := (Nat.one_le_pow _ _ hDpos).trans hD2
    have h3 : (2 * D + 1) ^ r ≤ 3 ^ r * z := by
      calc (2 * D + 1) ^ r ≤ (3 * D) ^ r := Nat.pow_le_pow_left (by omega) _
        _ = 3 ^ r * D ^ r := mul_pow _ _ _
        _ ≤ 3 ^ r * z := Nat.mul_le_mul_left _ hD2
    have hDreal : (D : ℝ) ≤ (z : ℝ) ^ (1 / (r : ℝ)) := by
      have h := Real.rpow_le_rpow (by positivity) (show ((D : ℝ)) ^ r ≤ (z : ℝ) by exact_mod_cast hD2)
        (show (0 : ℝ) ≤ (r : ℝ)⁻¹ by positivity)
      rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg D) hr0, ← one_div] at h
    have hsplit : (z : ℝ) ^ (1 + 1 / (r : ℝ)) = z * (z : ℝ) ^ (1 / (r : ℝ)) := by
      rw [Real.rpow_add (by exact_mod_cast hz1), Real.rpow_one]
    have hnat : (#{p ∈ N.primesBelow | L < p ∧ p - 1 ≤ z * gindex S p} : ℝ) ≤
        (((2 * D + 1) ^ r * (L * (D * r)) : ℕ) : ℝ) := by exact_mod_cast hsub.trans hTcard
    have h3' : (((2 * D + 1) ^ r : ℕ) : ℝ) ≤ 3 ^ r * z := by exact_mod_cast h3
    have hw : (0 : ℝ) ≤ (z : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg z) _
    rw [hsplit]
    push_cast at hnat h3'
    calc (#{p ∈ N.primesBelow | L < p ∧ p - 1 ≤ z * gindex S p} : ℝ)
        ≤ (2 * (D : ℝ) + 1) ^ r * ((L : ℝ) * ((D : ℝ) * r)) := hnat
      _ ≤ (3 ^ r * (z : ℝ)) * ((L : ℝ) * ((z : ℝ) ^ (1 / (r : ℝ)) * r)) := by gcongr
      _ = 3 ^ r * (L : ℝ) * r * ((z : ℝ) * (z : ℝ) ^ (1 / (r : ℝ))) := by ring
      _ ≤ 3 ^ r * (L : ℝ) * r * ((z : ℝ) * (z : ℝ) ^ (1 / (r : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc

end RankArtin

#print axioms RankArtin.rankOrderBound
