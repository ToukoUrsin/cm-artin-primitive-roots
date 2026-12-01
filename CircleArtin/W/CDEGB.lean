/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CDEG, part B: the root calculus in an algebraically closed field `Ω` of characteristic zero,
and the degree of `s = -(η + η⁻¹)/2` for a primitive `4q`-th root of unity `η`.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CDEGA

open Polynomial

namespace CircleArtin

section omega

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- (1) A root `x` of `D_q(X, 25) - 6·5^(q-1)` is `5 (w + w⁻¹)` with `w^q = (3 + 4ι)/5`. -/
theorem CDEG_exists_w [IsAlgClosed Ω] {ι x : Ω} (hι : ι ^ 2 = -1) {q : ℕ} (hq : q ≠ 0)
    (hx : (dickson 1 (25 : Ω) q).eval x = 6 * 5 ^ (q - 1)) :
    ∃ w : Ω, w ≠ 0 ∧ 5 * (w + w⁻¹) = x ∧ w ^ q = (3 + 4 * ι) / 5 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x / 5) ^ 2 - 4) (n := 2) two_pos
  obtain ⟨w, hwdef⟩ : ∃ w : Ω, w = (x / 5 + r) / 2 := ⟨_, rfl⟩
  have hw : w ^ 2 - (x / 5) * w + 1 = 0 := by rw [hwdef]; linear_combination (1 / 4) * hr
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hinv : w⁻¹ = x / 5 - w := inv_eq_of_mul_eq_one_right (by linear_combination -hw)
  have hsum : 5 * (w + w⁻¹) = x := by rw [hinv]; ring
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hD := CDEG_dickson_one_eval (25 : Ω) (5 * w) (5 * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; norm_num) (m + 1)
  obtain ⟨v, hv⟩ : ∃ v : Ω, v = w ^ (m + 1) := ⟨_, rfl⟩
  rw [show 5 * w + 5 * w⁻¹ = x by rw [← hsum]; ring, hx, mul_pow, mul_pow, inv_pow, ← hv,
    Nat.add_sub_cancel] at hD
  have hv0 : v ≠ 0 := by rw [hv]; exact pow_ne_zero _ hw0
  have h5 : (5 : Ω) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq' : 5 * v ^ 2 - 6 * v + 5 = 0 := by
    have h1 : 5 * (v + v⁻¹) = 6 := by
      apply mul_left_cancel₀ h5
      linear_combination -hD
    have h2 : v⁻¹ = 6 / 5 - v := by linear_combination (1 / 5) * h1
    have h3 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0
    rw [h2] at h3
    linear_combination -5 * h3
  have hfac : (5 * v - 3 - 4 * ι) * (5 * v - 3 + 4 * ι) = 0 := by
    linear_combination 5 * hq' - 16 * hι
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨w, hw0, hsum, by rw [← hv]; linear_combination (1 / 5) * h⟩
  · refine ⟨w⁻¹, inv_ne_zero hw0, by rw [inv_inv, add_comm]; exact hsum, ?_⟩
    rw [inv_pow, ← hv]
    apply inv_eq_of_mul_eq_one_right
    have hv' : v = (3 - 4 * ι) / 5 := by linear_combination (1 / 5) * h
    rw [hv']; linear_combination (-16 / 25) * hι

/-- (2) `d = 5ι (w - w⁻¹)` satisfies `d · E_(q-1)(x, 25) = -8·5^(q-1)`. -/
theorem CDEG_d {ι w : Ω} (hι : ι ^ 2 = -1) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : w ^ q = (3 + 4 * ι) / 5) :
    (dickson 2 (25 : Ω) (q - 1)).eval (5 * (w + w⁻¹)) * (5 * ι * (w - w⁻¹)) =
      -(8 * 5 ^ (q - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := CDEG_dickson_two_eval (25 : Ω) (5 * w) (5 * w⁻¹)
    (by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0]; norm_num) m
  have hinv : w⁻¹ ^ (m + 1) = (3 - 4 * ι) / 5 := by
    rw [inv_pow, hwq]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-16 / 25) * hι)
  rw [show 5 * w + 5 * w⁻¹ = 5 * (w + w⁻¹) by ring, mul_pow, mul_pow, hwq, hinv] at h
  linear_combination ι * h + 8 * 5 ^ m * hι

theorem CDEG_d_eq {ι w : Ω} (hι : ι ^ 2 = -1) (hw0 : w ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (hwq : w ^ q = (3 + 4 * ι) / 5) :
    -(8 * 5 ^ (q - 1)) / (dickson 2 (25 : Ω) (q - 1)).eval (5 * (w + w⁻¹)) =
      5 * ι * (w - w⁻¹) := by
  have h := CDEG_d hι hw0 hq hwq
  have hE : (dickson 2 (25 : Ω) (q - 1)).eval (5 * (w + w⁻¹)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have h8 : (8 : Ω) * 5 ^ (q - 1) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    exact h8 (neg_eq_zero.mp h.symm)
  rw [div_eq_iff hE, ← h]; ring

/-- (7) `η = ι w' w⁻¹` satisfies `η + η⁻¹ = -2 s`, `s = (x' d - d' x)/100`. -/
theorem CDEG_eta {ι w w' : Ω} (hι : ι ^ 2 = -1) :
    ι * (w' * w⁻¹) + (ι * (w' * w⁻¹))⁻¹ =
      -2 * ((5 * (w' + w'⁻¹) * (5 * ι * (w - w⁻¹)) - 5 * ι * (w' - w'⁻¹) * (5 * (w + w⁻¹))) /
        100) := by
  have hιinv : ι⁻¹ = -ι := inv_eq_of_mul_eq_one_right (by linear_combination -hι)
  rw [mul_inv, mul_inv, inv_inv, hιinv]
  ring

theorem CDEG_primitive {ι ζ : Ω} (hι : ι ^ 2 = -1) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hζ : ζ ^ q = 1) (hζ1 : ζ ≠ 1) : IsPrimitiveRoot (ι * ζ) (4 * q) := by
  have := Fact.mk hq
  have h4 : orderOf ι = 2 ^ (1 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [pow_one, hι]; norm_num
    · rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hι]; norm_num
  have hqo : orderOf ζ = q := orderOf_eq_prime hζ hζ1
  have hco : (orderOf ι).Coprime (orderOf ζ) := by
    rw [h4, hqo]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  have h := IsPrimitiveRoot.orderOf (ι * ζ)
  rw [(Commute.all ι ζ).orderOf_mul_eq_mul_orderOf_of_coprime hco, h4, hqo] at h
  exact h

theorem CDEG_minpoly_eta [alg : Algebra ℚ Ω] {η : Ω} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : IsPrimitiveRoot η (4 * q)) : (minpoly ℚ η).natDegree = 2 * (q - 1) := by
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hco : Nat.Coprime 4 q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  have h4 : Nat.totient 4 = 2 := by decide
  rw [← cyclotomic_eq_minpoly_rat h (by have := hq.pos; omega), natDegree_cyclotomic,
    Nat.totient_mul hco, Nat.totient_prime hq, h4]

open IntermediateField in
/-- If `η + η⁻¹ = -2 S` then `[ℚ(η) : ℚ(S)] ∈ {1, 2}`. -/
theorem CDEG_tower [Algebra ℚ Ω] {η S : Ω} (hη : IsIntegral ℚ η) (hη0 : η ≠ 0)
    (hS : η + η⁻¹ = -2 * S) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ (minpoly ℚ S).natDegree * d = (minpoly ℚ η).natDegree := by
  have hηmem : η ∈ ℚ⟮η⟯ := mem_adjoin_simple_self ℚ η
  have hS' : S = -(η + η⁻¹) * (2 : Ω)⁻¹ := by rw [hS]; ring
  have hSmem : S ∈ ℚ⟮η⟯ := by
    rw [hS']
    exact mul_mem (neg_mem (add_mem hηmem (inv_mem hηmem))) (inv_mem (ofNat_mem _ 2))
  have h2int : IsIntegral ℚ (2 : Ω) := by
    have h := isIntegral_algebraMap (R := ℚ) (A := Ω) (x := 2)
    rwa [map_ofNat] at h
  have hSint : IsIntegral ℚ S := by
    rw [hS']
    exact ((hη.add hη.inv).neg).mul h2int.inv
  have hle : ℚ⟮S⟯ ≤ ℚ⟮η⟯ := by
    rw [adjoin_simple_le_iff]; exact hSmem
  have hηK : IsIntegral ℚ⟮S⟯ η := hη.tower_top
  have h1 : Module.finrank ℚ ℚ⟮S⟯ = (minpoly ℚ S).natDegree := adjoin.finrank hSint
  have h3 : Module.finrank ℚ ℚ⟮η⟯ = (minpoly ℚ η).natDegree := adjoin.finrank hη
  have h4 : Module.finrank ℚ ℚ⟮S⟯ * relfinrank ℚ⟮S⟯ ℚ⟮η⟯ = Module.finrank ℚ ℚ⟮η⟯ :=
    finrank_bot_mul_relfinrank hle
  have h2 : relfinrank ℚ⟮S⟯ ℚ⟮η⟯ = (minpoly ℚ⟮S⟯ η).natDegree := by
    rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle, adjoin.finrank hηK]
  have hdeg : (minpoly ℚ⟮S⟯ η).natDegree ≤ 2 := by
    obtain ⟨c, hc⟩ : ∃ c : ℚ⟮S⟯, algebraMap ℚ⟮S⟯ Ω c = 2 * S :=
      ⟨2 * ⟨S, mem_adjoin_simple_self ℚ S⟩, rfl⟩
    have hp2 : (C 1 * X ^ 2 + C c * X + C 1 : ℚ⟮S⟯[X]).natDegree = 2 :=
      natDegree_quadratic one_ne_zero
    have hp0 : (C 1 * X ^ 2 + C c * X + C 1 : ℚ⟮S⟯[X]) ≠ 0 := by
      intro h; rw [h] at hp2; simp at hp2
    have hroot : aeval η (C 1 * X ^ 2 + C c * X + C 1 : ℚ⟮S⟯[X]) = 0 := by
      simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, map_one, hc]
      have hinv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0
      linear_combination η * hS - hinv
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ⟮S⟯ η hroot) hp0).trans hp2.le
  have hpos : 0 < (minpoly ℚ⟮S⟯ η).natDegree := minpoly.natDegree_pos hηK
  refine ⟨(minpoly ℚ⟮S⟯ η).natDegree, by omega, ?_⟩
  rw [← h1, ← h2, h4, h3]

/-- The degree of `s = (x' d - d' x)/100` over `ℚ` is divisible by `q - 1`. -/
theorem CDEG_omega_main [IsAlgClosed Ω] [Algebra ℚ Ω] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {x x' : Ω} (hx : (dickson 1 (25 : Ω) q).eval x = 6 * 5 ^ (q - 1))
    (hx' : (dickson 1 (25 : Ω) q).eval x' = 6 * 5 ^ (q - 1)) (hne : x' ≠ x) :
    (q - 1) ∣ (minpoly ℚ ((x' * (-(8 * 5 ^ (q - 1)) / (dickson 2 (25 : Ω) (q - 1)).eval x) -
      -(8 * 5 ^ (q - 1)) / (dickson 2 (25 : Ω) (q - 1)).eval x' * x) / 100)).natDegree := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) two_pos
  obtain ⟨w, hw0, rfl, hwq⟩ := CDEG_exists_w hι hq.ne_zero hx
  obtain ⟨w', hw0', rfl, hwq'⟩ := CDEG_exists_w hι hq.ne_zero hx'
  rw [CDEG_d_eq hι hw0 hq.ne_zero hwq, CDEG_d_eq hι hw0' hq.ne_zero hwq']
  have hζq : (w' * w⁻¹) ^ q = 1 := by
    rw [mul_pow, inv_pow, hwq, hwq', mul_inv_cancel₀]
    rw [← hwq]; exact pow_ne_zero _ hw0
  have hζ1 : w' * w⁻¹ ≠ 1 := by
    intro h
    rw [mul_inv_eq_one₀ hw0] at h
    exact hne (by rw [h])
  have hprim := CDEG_primitive hι hq hq2 hζq hζ1
  have h4q : 0 < 4 * q := by have := hq.pos; omega
  have hη0 : ι * (w' * w⁻¹) ≠ 0 := hprim.ne_zero h4q.ne'
  have hint : IsIntegral ℚ (ι * (w' * w⁻¹)) := (hprim.isIntegral h4q).tower_top
  obtain ⟨d, hd, hmul⟩ := CDEG_tower hint hη0 (CDEG_eta (w := w) (w' := w') hι)
  rw [CDEG_minpoly_eta hq hq2 hprim] at hmul
  rcases hd with rfl | rfl
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩

end omega

end CircleArtin
