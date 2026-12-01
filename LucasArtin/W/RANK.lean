/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LTRANS (NEW, 1 December 2026): `LucasArtin.torusSetRank : TorusSetRank P Q`.

For a prime `p ∤ bad P Q`: `p ∣ U_n ↔ rot P Q p ^ n = 1`.  Proof in an algebraic closure `L` of
`𝔽_p` with `s² = D`: `α = (P + s)/2`, `β = (P - s)/2` have `α + β = P`, `α β = Q`, so
`αⁿ - βⁿ = s U_n` (`lucasU_spec`), and `rot P Q p ^ n = 1 ↔ (α/β)ⁿ = 1`
(`ROOTS_rot_pow_eq_one_iff_div`, part LROOTS) `↔ αⁿ = βⁿ ↔ s U_n = 0 ↔ U_n = 0` in `L`.
Hence the rank of appearance of `p` is `orderOf (rot P Q p)`, which divides
`tcard P Q p ∈ {p - 1, p + 1}`; for `p > 3` neither of `p - 1`, `p + 1` divides the other.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.ROOTSA

namespace LucasArtin

/-- `p ∣ U_n ↔ rot P Q p ^ n = 1` for the primes `p ∤ bad P Q`. -/
theorem LTRANS_dvd_lucasU_iff (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} (hp : p.Prime)
    (hpb : ¬ p ∣ bad P Q) (n : ℕ) :
    (p : ℤ) ∣ lucasU P Q n ↔ rot P Q p ^ n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) two_pos
  obtain ⟨h2, -, hQ, hD⟩ :=
    cast_ne_zero_of_not_dvd_bad (L := AlgebraicClosure (ZMod p)) P Q hpb
  rw [ROOTS_rot_pow_eq_one_iff_div P Q h hpb s hs n,
    ← CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
  have hDc : ((disc P Q : ℤ) : AlgebraicClosure (ZMod p)) =
      ((P : ℤ) : AlgebraicClosure (ZMod p)) ^ 2 - 4 * ((Q : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [disc_def, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hD
    rw [← hs]
    ring
  have e2 : (2 : AlgebraicClosure (ZMod p)) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  obtain ⟨a, ha⟩ : ∃ a : AlgebraicClosure (ZMod p),
      a = (((P : ℤ) : AlgebraicClosure (ZMod p)) + s) * 2⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : AlgebraicClosure (ZMod p),
      b = (((P : ℤ) : AlgebraicClosure (ZMod p)) - s) * 2⁻¹ := ⟨_, rfl⟩
  have hab : a + b = ((P : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [ha, hb]
    linear_combination ((P : ℤ) : AlgebraicClosure (ZMod p)) * e2
  have hmul : a * b = ((Q : ℤ) : AlgebraicClosure (ZMod p)) := by
    rw [ha, hb]
    linear_combination (-(2⁻¹ : AlgebraicClosure (ZMod p)) ^ 2) * hs -
      (2⁻¹ : AlgebraicClosure (ZMod p)) ^ 2 * hDc +
      ((Q : ℤ) : AlgebraicClosure (ZMod p)) * (2 * 2⁻¹ + 1) * e2
  have hsub : a - b = s := by
    rw [ha, hb]
    linear_combination s * e2
  have hb0 : b ≠ 0 := by
    intro h0
    apply hQ
    rw [← hmul, h0, mul_zero]
  have hPs : ((P : ℤ) : AlgebraicClosure (ZMod p)) - s ≠ 0 := by
    intro h0
    apply hb0
    rw [hb, h0, zero_mul]
  have hquot : (((P : ℤ) : AlgebraicClosure (ZMod p)) + s) *
      (((P : ℤ) : AlgebraicClosure (ZMod p)) - s)⁻¹ = a / b := by
    rw [ha, hb]
    field_simp
  have hspec := lucasU_spec P Q a b hab hmul n
  rw [hsub] at hspec
  rw [hquot, div_pow, div_eq_one_iff_eq (pow_ne_zero n hb0)]
  constructor
  · intro h0
    rw [h0, mul_zero] at hspec
    exact sub_eq_zero.mp hspec
  · intro h0
    rw [h0, sub_self] at hspec
    exact (mul_eq_zero.mp hspec.symm).resolve_left hs0

/-- The least positive exponent `n` with `x ^ n = 1` is the order of `x`. -/
theorem LTRANS_isLeast_iff {G : Type*} [Monoid G] (x : G) (ho : 0 < orderOf x) (m : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ x ^ n = 1} m ↔ m = orderOf x := by
  constructor
  · rintro ⟨⟨hm0, hm1⟩, hlb⟩
    have h1 : orderOf x ≤ m := Nat.le_of_dvd hm0 (orderOf_dvd_of_pow_eq_one hm1)
    have h2 : m ≤ orderOf x := hlb ⟨ho, pow_orderOf_eq_one x⟩
    omega
  · rintro rfl
    exact ⟨⟨ho, pow_orderOf_eq_one x⟩,
      fun n hn => Nat.le_of_dvd hn.1 (orderOf_dvd_of_pow_eq_one hn.2)⟩

/-- The rank of appearance of `p ∤ bad P Q` in the Lucas sequence is `orderOf (rot P Q p)`. -/
theorem LTRANS_rank_eq (P Q : ℤ) (h : NonDeg P Q) {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ bad P Q)
    (m : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} m ↔ m = orderOf (rot P Q p) := by
  have hpow := ROOTS_rot_pow_tcard P Q h p hp hpb
  have hset : {n : ℕ | 0 < n ∧ (p : ℤ) ∣ lucasU P Q n} =
      {n : ℕ | 0 < n ∧ rot P Q p ^ n = 1} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [LTRANS_dvd_lucasU_iff P Q h hp hpb n]
  have h2 := hp.two_le
  have htc : tcard P Q p = p - 1 ∨ tcard P Q p = p + 1 := by
    unfold tcard
    split_ifs <;> simp
  have htpos : 0 < tcard P Q p := by rcases htc with e | e <;> omega
  have ho : 0 < orderOf (rot P Q p) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hpow) htpos
  rw [hset, LTRANS_isLeast_iff _ ho]

theorem torusSetRank (P Q : ℤ) (h : NonDeg P Q) : TorusSetRank P Q := by
  intro p hp hpb h3
  have hpow := ROOTS_rot_pow_tcard P Q h p hp hpb
  have htc : tcard P Q p = p - 1 ∨ tcard P Q p = p + 1 := by
    unfold tcard
    split_ifs <;> simp
  have hdvd : orderOf (rot P Q p) ∣ tcard P Q p := orderOf_dvd_of_pow_eq_one hpow
  rw [LTRANS_rank_eq P Q h hp hpb, LTRANS_rank_eq P Q h hp hpb]
  show (p.Prime ∧ orderOf (rot P Q p) = tcard P Q p) ↔ _
  constructor
  · rintro ⟨-, he⟩
    rcases htc with e | e
    · left
      rw [he, e]
    · right
      rw [he, e]
  · intro H
    refine ⟨hp, ?_⟩
    rcases H with H | H <;> rcases htc with e | e
    · rw [e, ← H]
    · exfalso
      rw [e, ← H, show p + 1 = (p - 1) + 2 from by omega,
        Nat.dvd_add_right (dvd_refl _)] at hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · exfalso
      rw [e, ← H] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [e, ← H]

end LucasArtin

#print axioms LucasArtin.torusSetRank
