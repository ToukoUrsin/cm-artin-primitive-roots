/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part SAN: sanity statements tying the definitions of CircleArtin/Interfaces.lean to their
meaning.

(1) circleSet_iff: p ∈ CircleSet iff p is prime and every point (x, y) of the circle
    x² + y² = 1 over F_p is a multiple of P = (3/5, 4/5), i.e. the rotation matrix
    !![x, -y; y, x] is a power of rot p.  (Uses CircleCardSpec as a hypothesis.)
(2) three_mem_circleSet, eleven_not_mem_circleSet.
(3) circleField_one: [M_1 : ℚ] = 1.
-/
import Mathlib
import CircleArtin.Interfaces
import CircleArtin.W.CROOTS

open Polynomial

namespace CircleArtin

/-! ### Rotation matrices -/

/-- The group law of the circle: the product of two rotation matrices. -/
theorem SAN_mul {F : Type*} [CommRing F] (a b c d : F) :
    (!![a, -b; b, a] : Matrix (Fin 2) (Fin 2) F) * !![c, -d; d, c] =
      !![a * c - b * d, -(a * d + b * c); a * d + b * c, a * c - b * d] := by
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A rotation matrix determines its point. -/
theorem SAN_inj {F : Type*} [CommRing F] {a b c d : F}
    (h : (!![a, -b; b, a] : Matrix (Fin 2) (Fin 2) F) = !![c, -d; d, c]) : a = c ∧ b = d := by
  refine ⟨?_, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 1) 0

/-- The powers of a rotation matrix are rotation matrices. -/
theorem SAN_pow_mem {F : Type*} [CommRing F] (c s : F) (h : c ^ 2 + s ^ 2 = 1) (m : ℕ) :
    ∃ x y : F, x ^ 2 + y ^ 2 = 1 ∧
      (!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) F) ^ m = !![x, -y; y, x] := by
  induction m with
  | zero =>
    refine ⟨1, 0, by ring, ?_⟩
    rw [pow_zero, Matrix.one_fin_two, neg_zero]
  | succ m ih =>
    obtain ⟨x, y, hxy, hm⟩ := ih
    refine ⟨x * c - y * s, x * s + y * c, ?_, ?_⟩
    · linear_combination (c ^ 2 + s ^ 2) * hxy + h
    · rw [pow_succ, hm, SAN_mul]

theorem SAN_circleCard_pos {p : ℕ} (hp : p.Prime) : 0 < circleCard p := by
  have := hp.two_le
  unfold circleCard
  split_ifs <;> omega

/-! ### The main case: p ≠ 2, 5 -/

theorem SAN_main (h : CircleCardSpec) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    orderOf (rot p) = circleCard p ↔
      ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 → ∃ m : ℕ, rot p ^ m = !![x, -y; y, x] := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard := h p hp h2
  have hpow := CROOTS_rot_pow_circleCard p hp h2 h5
  have hccpos := SAN_circleCard_pos hp
  have hfin : IsOfFinOrder (rot p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hccpos, hpow⟩
  have hopos := hfin.orderOf_pos
  have h50 : (5 : ZMod p) ≠ 0 := by
    have h' : ((5 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 hd)
    exact_mod_cast h'
  have hcs : (3 * (5 : ZMod p)⁻¹) ^ 2 + (4 * (5 : ZMod p)⁻¹) ^ 2 = 1 := by
    field_simp
    norm_num
  have hmem : ∀ m : ℕ, ∃ x y : ZMod p, x ^ 2 + y ^ 2 = 1 ∧ rot p ^ m = !![x, -y; y, x] :=
    fun m => SAN_pow_mem _ _ hcs m
  constructor
  · intro ho x y hxy
    choose fx fy hf1 hf2 using hmem
    let f : Fin (orderOf (rot p)) → {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 1} :=
      fun m => ⟨(fx m, fy m), hf1 m⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have e1 : fx a = fx b := congrArg (fun v => v.1.1) hab
      have e2 : fy a = fy b := congrArg (fun v => v.1.2) hab
      have e3 : rot p ^ (a : ℕ) = rot p ^ (b : ℕ) := by rw [hf2, hf2, e1, e2]
      exact Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 e3)
    have hbij := hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_fin, ho])
    obtain ⟨m, hm⟩ := hbij.2 ⟨(x, y), hxy⟩
    have e1 : fx m = x := congrArg (fun v => v.1.1) hm
    have e2 : fy m = y := congrArg (fun v => v.1.2) hm
    exact ⟨m, by rw [hf2, e1, e2]⟩
  · intro H
    refine le_antisymm (Nat.le_of_dvd hccpos (orderOf_dvd_of_pow_eq_one hpow)) ?_
    choose g hg using H
    let G : {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 1} → Fin (orderOf (rot p)) :=
      fun v => ⟨g v.1.1 v.1.2 v.2 % orderOf (rot p), Nat.mod_lt _ hopos⟩
    have hinj : Function.Injective G := by
      intro v w hvw
      have e : g v.1.1 v.1.2 v.2 % orderOf (rot p) = g w.1.1 w.1.2 w.2 % orderOf (rot p) :=
        congrArg Fin.val hvw
      have e3 : rot p ^ g v.1.1 v.1.2 v.2 = rot p ^ g w.1.1 w.1.2 w.2 := by
        rw [← pow_mod_orderOf, e, pow_mod_orderOf]
      rw [hg, hg] at e3
      obtain ⟨e1, e2⟩ := SAN_inj e3
      exact Subtype.ext (Prod.ext e1 e2)
    have hle := Nat.card_le_card_of_injective G hinj
    rwa [hcard, Nat.card_fin] at hle

/-! ### The cases p = 2 and p = 5 -/

theorem SAN_fact_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem SAN_fact_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

attribute [local instance] SAN_fact_five SAN_fact_eleven

theorem SAN_rot_two : rot 2 = 1 := by
  have e5 : (5 : ZMod 2)⁻¹ = 1 := by
    rw [show (5 : ZMod 2) = 1 from by decide, inv_one]
  rw [rot, e5, Matrix.one_fin_two, show (3 : ZMod 2) * 1 = 1 from by decide,
    show (4 : ZMod 2) * 1 = 0 from by decide, neg_zero]

theorem SAN_rot_five : rot 5 = 0 := by
  have e5 : (5 : ZMod 5)⁻¹ = 0 := by
    rw [show (5 : ZMod 5) = 0 from by decide, inv_zero]
  rw [rot, e5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem SAN_two : ¬ orderOf (rot 2) = circleCard 2 ∧
    ¬ ∀ x y : ZMod 2, x ^ 2 + y ^ 2 = 1 → ∃ m : ℕ, rot 2 ^ m = !![x, -y; y, x] := by
  constructor
  · rw [SAN_rot_two, orderOf_one]
    decide
  · intro H
    obtain ⟨m, hm⟩ := H 0 1 (by decide)
    rw [SAN_rot_two, one_pow] at hm
    have h00 := congrFun (congrFun hm 0) 0
    simp at h00

theorem SAN_five : ¬ orderOf (rot 5) = circleCard 5 ∧
    ¬ ∀ x y : ZMod 5, x ^ 2 + y ^ 2 = 1 → ∃ m : ℕ, rot 5 ^ m = !![x, -y; y, x] := by
  constructor
  · rw [SAN_rot_five, orderOf_zero]
    decide
  · intro H
    obtain ⟨m, hm⟩ := H 0 1 (by decide)
    rw [SAN_rot_five] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [pow_zero] at hm
      have h00 := congrFun (congrFun hm 0) 0
      simp at h00
    · rw [zero_pow hpos.ne'] at hm
      have h10 := congrFun (congrFun hm 1) 0
      simp at h10

/-! ### Piece (1) -/

/-- p ∈ CircleSet iff p is prime and every point of the circle over F_p is a multiple of
P = (3/5, 4/5). -/
theorem circleSet_iff (h : CircleCardSpec) (p : ℕ) :
    p ∈ CircleSet ↔ p.Prime ∧ ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 1 →
      ∃ m : ℕ, rot p ^ m = !![x, -y; y, x] := by
  show (p.Prime ∧ orderOf (rot p) = circleCard p) ↔ _
  refine and_congr_right fun hp => ?_
  by_cases h2 : p = 2
  · subst h2
    exact iff_of_false SAN_two.1 SAN_two.2
  by_cases h5 : p = 5
  · subst h5
    exact iff_of_false SAN_five.1 SAN_five.2
  exact SAN_main h hp h2 h5

/-! ### Piece (2): examples -/

theorem SAN_rot_three : rot 3 = !![0, -2; 2, 0] := by
  have e5 : (5 : ZMod 3)⁻¹ = 2 :=
    inv_eq_of_mul_eq_one_right (by decide : (5 : ZMod 3) * 2 = 1)
  rw [rot, e5, show (3 : ZMod 3) * 2 = 0 from by decide, show (4 : ZMod 3) * 2 = 2 from by decide]

/-- rot 3 has order 4 = circleCard 3. -/
theorem three_mem_circleSet : 3 ∈ CircleSet := by
  refine ⟨Nat.prime_three, ?_⟩
  have hsq : rot 3 ^ 2 = !![2, -0; 0, 2] := by
    rw [SAN_rot_three, pow_two, SAN_mul]
    decide
  have h4 : rot 3 ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, pow_two, SAN_mul, Matrix.one_fin_two]
    decide
  have hnot : ¬ rot 3 ^ 2 ^ 1 = 1 := by
    rw [pow_one, hsq]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00
    simp
    decide
  have ho : orderOf (rot 3) = 2 ^ (1 + 1) := orderOf_eq_prime_pow hnot h4
  rw [ho]
  decide

theorem SAN_rot_eleven : rot 11 = !![5, -3; 3, 5] := by
  have e5 : (5 : ZMod 11)⁻¹ = 9 :=
    inv_eq_of_mul_eq_one_right (by decide : (5 : ZMod 11) * 9 = 1)
  rw [rot, e5, show (3 : ZMod 11) * 9 = 5 from by decide,
    show (4 : ZMod 11) * 9 = 3 from by decide]

/-- rot 11 has order 3 < 12 = circleCard 11. -/
theorem eleven_not_mem_circleSet : 11 ∉ CircleSet := by
  rintro ⟨-, ho⟩
  have h3 : rot 11 ^ 3 = 1 := by
    rw [pow_three', SAN_rot_eleven, SAN_mul, SAN_mul, Matrix.one_fin_two]
    decide
  have hle := orderOf_le_of_pow_eq_one (by norm_num) h3
  rw [ho] at hle
  revert hle
  decide

/-! ### Piece (3) -/

theorem SAN_divPoly_one : divPoly 1 = X - C 6 := by
  simp [divPoly, divPolyZ, dickson_one]
  exact (map_ofNat C 6).symm

/-- M_1 = ℚ: divPoly 1 = X - 6 splits over ℚ. -/
theorem circleField_one : Module.finrank ℚ (CircleField 1) = 1 := by
  have hs : (divPoly 1).Splits := by
    rw [SAN_divPoly_one]
    exact Splits.X_sub_C 6
  have ht := (IsSplittingField.splits_iff (CircleField 1) (divPoly 1)).mp hs
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.mp ht.symm

end CircleArtin

#print axioms CircleArtin.circleSet_iff
#print axioms CircleArtin.three_mem_circleSet
#print axioms CircleArtin.eleven_not_mem_circleSet
#print axioms CircleArtin.circleField_one
