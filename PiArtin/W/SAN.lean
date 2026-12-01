/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part PSPLIT (port of `circleSet_iff` of CircleArtin/W/SAN.lean with parameters, 30 November
2026): `p ∈ CircleSet m n` iff `p` is prime and every point `(x, y)` of the circle `x² + y² = 1`
over `F_p` is a multiple of `P = (A/ℓ, B/ℓ)`, i.e. the rotation matrix `!![x, -y; y, x]` is a power
of `rot m n p`.  For all primes `p`:

* `ℓ = 0` in `ZMod p`: `rot m n p = 0`, both sides are false;
* `ℓ ≠ 0`, `B = 0` in `ZMod p` (this contains `p = 2`): `rot m n p = ±1`, both sides are false;
* `ℓ ≠ 0`, `B ≠ 0` in `ZMod p`: `p` is odd, the argument of `SAN_main` with `CircleCardSpec`.
-/
import Mathlib
import PiArtin.Interfaces
import PiArtin.W.ORDA
import CircleArtin.W.SAN
import CircleArtin.W.CFIELDC

namespace PiArtin

open CircleArtin

/-! ### The main case: `p` odd, `ℓ ≠ 0` in `ZMod p` -/

theorem PSPLIT_san_main (m n : ℤ) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hl : (ell m n : ZMod p) ≠ 0) :
    orderOf (rot m n p) = circleCard p ↔
      ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ, rot m n p ^ j = !![x, -y; y, x] := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard := circleCardSpec p hp h2
  have hpow : rot m n p ^ circleCard p = 1 := PSPLIT_rot_pow_circleCard hp h2 hl
  have hccpos := PSPLIT_circleCard_pos hp
  have hfin : IsOfFinOrder (rot m n p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hccpos, hpow⟩
  have hopos := hfin.orderOf_pos
  have hcs : ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) ^ 2 +
      ((imB m n : ZMod p) * (ell m n : ZMod p)⁻¹) ^ 2 = 1 := by
    rw [pow_two, pow_two]
    exact PSPLIT_cs hp hl
  have hmem : ∀ j : ℕ, ∃ x y : ZMod p, x ^ 2 + y ^ 2 = 1 ∧ rot m n p ^ j = !![x, -y; y, x] :=
    fun j => SAN_pow_mem _ _ hcs j
  constructor
  · intro ho x y hxy
    choose fx fy hf1 hf2 using hmem
    let f : Fin (orderOf (rot m n p)) → {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 1} :=
      fun j => ⟨(fx j, fy j), hf1 j⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have e1 : fx a = fx b := congrArg (fun v => v.1.1) hab
      have e2 : fy a = fy b := congrArg (fun v => v.1.2) hab
      have e3 : rot m n p ^ (a : ℕ) = rot m n p ^ (b : ℕ) := by rw [hf2, hf2, e1, e2]
      exact Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 e3)
    have hbij := hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_fin, ho])
    obtain ⟨j, hj⟩ := hbij.2 ⟨(x, y), hxy⟩
    have e1 : fx j = x := congrArg (fun v => v.1.1) hj
    have e2 : fy j = y := congrArg (fun v => v.1.2) hj
    exact ⟨j, by rw [hf2, e1, e2]⟩
  · intro H
    refine le_antisymm (Nat.le_of_dvd hccpos (orderOf_dvd_of_pow_eq_one hpow)) ?_
    choose g hg using H
    let G : {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 1} → Fin (orderOf (rot m n p)) :=
      fun v => ⟨g v.1.1 v.1.2 v.2 % orderOf (rot m n p), Nat.mod_lt _ hopos⟩
    have hinj : Function.Injective G := by
      intro v w hvw
      have e : g v.1.1 v.1.2 v.2 % orderOf (rot m n p) =
          g w.1.1 w.1.2 w.2 % orderOf (rot m n p) := congrArg Fin.val hvw
      have e3 : rot m n p ^ g v.1.1 v.1.2 v.2 = rot m n p ^ g w.1.1 w.1.2 w.2 := by
        rw [← pow_mod_orderOf, e, pow_mod_orderOf]
      rw [hg, hg] at e3
      obtain ⟨e1, e2⟩ := SAN_inj e3
      exact Subtype.ext (Prod.ext e1 e2)
    have hle := Nat.card_le_card_of_injective G hinj
    rwa [hcard, Nat.card_fin] at hle

/-! ### The bad primes -/

/-- `circleCard p ≥ 3` for every prime `p`. -/
theorem PSPLIT_three_le_circleCard {p : ℕ} (hp : p.Prime) : 3 ≤ circleCard p := by
  have := hp.two_le
  unfold circleCard
  split_ifs <;> omega

/-- `ℓ = 0` in `ZMod p`: `rot m n p = 0`. -/
theorem PSPLIT_san_ell (m n : ℤ) {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) = 0) :
    ¬ orderOf (rot m n p) = circleCard p ∧
    ¬ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ, rot m n p ^ j = !![x, -y; y, x] := by
  have : Fact p.Prime := ⟨hp⟩
  have hrot : rot m n p = 0 := by
    rw [rot, hl, inv_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · rw [hrot, orderOf_zero]
    exact (PSPLIT_circleCard_pos hp).ne
  · intro H
    obtain ⟨j, hj⟩ := H 0 1 (by ring)
    rw [hrot] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [pow_zero] at hj
      have h00 := congrFun (congrFun hj 0) 0
      simp at h00
    · rw [zero_pow hpos.ne'] at hj
      have h10 := congrFun (congrFun hj 1) 0
      simp at h10

/-- `ℓ ≠ 0` and `B = 0` in `ZMod p`: `rot m n p` is the scalar matrix `A/ℓ = ±1`. -/
theorem PSPLIT_san_B (m n : ℤ) {p : ℕ} (hp : p.Prime) (hl : (ell m n : ZMod p) ≠ 0)
    (hB : (imB m n : ZMod p) = 0) :
    ¬ orderOf (rot m n p) = circleCard p ∧
    ¬ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ j : ℕ, rot m n p ^ j = !![x, -y; y, x] := by
  have : Fact p.Prime := ⟨hp⟩
  have hrot : rot m n p = ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [rot, hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e : (ell m n : ZMod p) * (ell m n : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hl
  have hc : ((reA m n : ZMod p) * (ell m n : ZMod p)⁻¹) ^ 2 = 1 := by
    linear_combination ((ell m n : ZMod p)⁻¹) ^ 2 * PSPLIT_cast_sq_add_sq m n p +
      ((ell m n : ZMod p) * (ell m n : ZMod p)⁻¹ + 1) * e -
      ((ell m n : ZMod p)⁻¹) ^ 2 * (imB m n : ZMod p) * hB
  constructor
  · intro ho
    have h2 : rot m n p ^ 2 = 1 := by
      rw [hrot, smul_pow, one_pow, hc, one_smul]
    have hle := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
    have h3 := PSPLIT_three_le_circleCard hp
    omega
  · intro H
    obtain ⟨j, hj⟩ := H 0 1 (by ring)
    rw [hrot, smul_pow, one_pow] at hj
    have h10 := congrFun (congrFun hj 1) 0
    simp at h10

/-! ### The piece -/

/-- `p ∈ CircleSet m n` iff `p` is prime and every point of the circle over `F_p` is a multiple of
`P = (A/ℓ, B/ℓ)`. -/
theorem circleSetIff (m n : ℤ) (_h : Good m n) : CircleSetIff m n := by
  intro p
  show (p.Prime ∧ orderOf (rot m n p) = circleCard p) ↔ _
  refine and_congr_right fun hp => ?_
  by_cases hl : (ell m n : ZMod p) = 0
  · exact iff_of_false (PSPLIT_san_ell m n hp hl).1 (PSPLIT_san_ell m n hp hl).2
  by_cases hB : (imB m n : ZMod p) = 0
  · exact iff_of_false (PSPLIT_san_B m n hp hl hB).1 (PSPLIT_san_B m n hp hl hB).2
  have h2 : p ≠ 2 := by
    rintro rfl
    apply hB
    unfold imB
    push_cast
    rw [show (2 : ZMod 2) = 0 from by decide]
    ring
  exact PSPLIT_san_main m n hp h2 hl

end PiArtin

#print axioms PiArtin.circleSetIff
