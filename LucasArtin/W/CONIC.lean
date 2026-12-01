/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
Part LTRANS (1 December 2026): `LucasArtin.torusCardSpec` and `LucasArtin.torusSetConic`.
Port of CircleArtin/W/CFIELDC.lean (`circleCardSpec`, rational parametrization from the point
`(-1, 0)`) and of `PSPLIT_san_main` (PiArtin/W/SAN.lean) to the conic `x² - D y² = 1`:
`x² + y² ↦ x² - d y²`, `t ↦ ((1 + d t²)/(1 - d t²), 2t/(1 - d t²))`, `t² = -1 ↦ d t² = 1`,
`p % 4 = 1 ↦ IsSquare d`.  Only the primes `p ∤ bad P Q` occur, so there are no bad cases.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.Basic
import LucasArtin.W.ROOTSA
import LucasArtin.W.SQ

open Finset

namespace LucasArtin

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The rational parametrization `t ↦ ((1 + d t²)/(1 - d t²), 2t/(1 - d t²))` of the conic
`x² - d y² = 1`. -/
def LTRANS_param (d t : F) : F × F :=
  ((1 + d * t ^ 2) / (1 - d * t ^ 2), 2 * t / (1 - d * t ^ 2))

theorem LTRANS_conic_eq (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0) :
    (univ.filter fun v : F × F => v.1 ^ 2 - d * v.2 ^ 2 = 1) =
      insert ((-1 : F), (0 : F))
        ((univ.filter fun t : F => d * t ^ 2 ≠ 1).image (LTRANS_param d)) := by
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Prod.mk.injEq, LTRANS_param]
  constructor
  · intro h
    by_cases hx : x = -1
    · left
      subst hx
      refine ⟨rfl, ?_⟩
      have h0 : d * y ^ 2 = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hd
      · exact (pow_eq_zero_iff two_ne_zero).mp h1
    · right
      have hx1 : 1 + x ≠ 0 := fun h' => hx (by linear_combination h')
      have ht : 1 - d * (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
        field_simp
        linear_combination h
      have ht2 : 1 + d * (y / (1 + x)) ^ 2 = 2 * x / (1 + x) := by
        rw [show 1 + d * (y / (1 + x)) ^ 2 = 2 - (1 - d * (y / (1 + x)) ^ 2) by ring, ht]
        field_simp
        ring
      refine ⟨y / (1 + x), ?_, ?_, ?_⟩
      · intro h'
        rw [h'] at ht
        have h0 : (2 : F) / (1 + x) = 0 := by rw [← ht]; ring
        exact div_ne_zero h2 hx1 h0
      · rw [ht, ht2]
        field_simp
      · rw [ht]
        field_simp
  · rintro (⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩)
    · ring
    · have hne : 1 - d * t ^ 2 ≠ 0 := fun h' => ht (by linear_combination -h')
      field_simp
      ring

theorem LTRANS_not_mem (d : F) (h2 : (2 : F) ≠ 0) :
    ((-1 : F), (0 : F)) ∉ (univ.filter fun t : F => d * t ^ 2 ≠ 1).image (LTRANS_param d) := by
  intro h
  obtain ⟨t, ht, h⟩ := mem_image.mp h
  rw [mem_filter] at ht
  have hne : 1 - d * t ^ 2 ≠ 0 := fun h' => ht.2 (by linear_combination -h')
  have h1 : (1 + d * t ^ 2) / (1 - d * t ^ 2) = -1 := congrArg Prod.fst h
  rw [div_eq_iff hne] at h1
  exact h2 (by linear_combination h1)

theorem LTRANS_param_injOn (d : F) (h2 : (2 : F) ≠ 0) :
    Set.InjOn (LTRANS_param d) ↑(univ.filter fun t : F => d * t ^ 2 ≠ 1) := by
  have key : ∀ t : F, d * t ^ 2 ≠ 1 →
      (LTRANS_param d t).2 / (1 + (LTRANS_param d t).1) = t := by
    intro t ht
    have hne : 1 - d * t ^ 2 ≠ 0 := fun h' => ht (by linear_combination -h')
    have h1 : 1 + (1 + d * t ^ 2) / (1 - d * t ^ 2) = 2 / (1 - d * t ^ 2) := by
      field_simp
      ring
    simp only [LTRANS_param]
    rw [h1, div_div_div_cancel_right₀ hne, mul_div_cancel_left₀ _ h2]
  intro t ht t' ht' h
  have ht0 : d * t ^ 2 ≠ 1 := by simpa using ht
  have ht0' : d * t' ^ 2 ≠ 1 := by simpa using ht'
  calc t = (LTRANS_param d t).2 / (1 + (LTRANS_param d t).1) := (key t ht0).symm
    _ = (LTRANS_param d t').2 / (1 + (LTRANS_param d t').1) := by rw [h]
    _ = t' := key t' ht0'

/-- `#{x² - d y² = 1} + #{d t² = 1} = #F + 1`. -/
theorem LTRANS_card_conic (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0) :
    (univ.filter fun v : F × F => v.1 ^ 2 - d * v.2 ^ 2 = 1).card +
      (univ.filter fun t : F => d * t ^ 2 = 1).card = Fintype.card F + 1 := by
  rw [LTRANS_conic_eq d hd h2, card_insert_of_notMem (LTRANS_not_mem d h2),
    card_image_of_injOn (LTRANS_param_injOn d h2)]
  have := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun t : F => d * t ^ 2 = 1)
  rw [card_univ] at this
  have e : (univ.filter fun t : F => d * t ^ 2 ≠ 1) =
      univ.filter fun t : F => ¬ d * t ^ 2 = 1 := by
    ext t
    simp
  rw [e]
  omega

theorem LTRANS_card_sqrt_sq (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0) (hsq : IsSquare d) :
    (univ.filter fun t : F => d * t ^ 2 = 1).card = 2 := by
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd
    rw [hr, mul_zero]
  have e : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
  have hne : r⁻¹ ≠ -r⁻¹ := by
    intro h
    have h0 : (2 : F) * r⁻¹ = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h' | h'
    exacts [h2 h', inv_ne_zero hr0 h']
  have hset : (univ.filter fun t : F => d * t ^ 2 = 1) = {r⁻¹, -r⁻¹} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · intro h
      rw [hr] at h
      linear_combination (r⁻¹) ^ 2 * h - t ^ 2 * (r * r⁻¹ + 1) * e
    · intro h
      rw [hr, h]
      linear_combination (r * r⁻¹ + 1) * e
  rw [hset, card_pair hne]

theorem LTRANS_card_sqrt_nsq (d : F) (hsq : ¬ IsSquare d) :
    (univ.filter fun t : F => d * t ^ 2 = 1).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t _ ht
  apply hsq
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  refine ⟨t⁻¹, ?_⟩
  linear_combination (t⁻¹) ^ 2 * ht - d * (t * t⁻¹ + 1) * e

end

theorem torusCardSpec (P Q : ℤ) (_h : NonDeg P Q) : TorusCardSpec P Q := by
  intro p hp hpb
  have := Fact.mk hp
  obtain ⟨h2, -, -, hD⟩ := cast_ne_zero_of_not_dvd_bad (L := ZMod p) P Q hpb
  have hcard : Nat.card {v : ZMod p × ZMod p //
      v.1 ^ 2 - (disc P Q : ZMod p) * v.2 ^ 2 = 1} =
      (univ.filter fun v : ZMod p × ZMod p =>
        v.1 ^ 2 - (disc P Q : ZMod p) * v.2 ^ 2 = 1).card :=
    Nat.subtype_card _ (by simp)
  have hc := LTRANS_card_conic (F := ZMod p) _ hD h2
  rw [ZMod.card] at hc
  have hpos := hp.two_le
  rw [hcard]
  rcases LTRANS_tcard_cases P Q p with ⟨hsq, hcc⟩ | ⟨hsq, hcc⟩
  · rw [LTRANS_card_sqrt_sq _ hD h2 hsq] at hc
    omega
  · rw [LTRANS_card_sqrt_nsq _ hsq] at hc
    omega

/-! ### The powers of `rot P Q p` are the points of the conic -/

/-- The matrix of a point determines the point. -/
theorem LTRANS_mat_inj {F : Type*} [CommRing F] {d a b c e : F}
    (h : (!![a, d * b; b, a] : Matrix (Fin 2) (Fin 2) F) = !![c, d * e; e, c]) :
    a = c ∧ b = e := by
  refine ⟨?_, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 1) 0

/-- The powers of the matrix of a point of the conic are matrices of points of the conic. -/
theorem LTRANS_pow_mem {F : Type*} [CommRing F] (d c e : F) (h : c ^ 2 - d * e ^ 2 = 1) (m : ℕ) :
    ∃ x y : F, x ^ 2 - d * y ^ 2 = 1 ∧
      (!![c, d * e; e, c] : Matrix (Fin 2) (Fin 2) F) ^ m = !![x, d * y; y, x] := by
  induction m with
  | zero =>
    refine ⟨1, 0, by ring, ?_⟩
    rw [pow_zero, Matrix.one_fin_two, mul_zero]
  | succ m ih =>
    obtain ⟨x, y, hxy, hm⟩ := ih
    refine ⟨x * c + d * y * e, x * e + y * c, ?_, ?_⟩
    · linear_combination (c ^ 2 - d * e ^ 2) * hxy + h
    · rw [pow_succ, hm, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring

theorem torusSetConic (P Q : ℤ) (h : NonDeg P Q) : TorusSetConic P Q := by
  intro p hp hpb
  have : Fact p.Prime := ⟨hp⟩
  show (p.Prime ∧ orderOf (rot P Q p) = tcard P Q p) ↔ _
  rw [and_iff_right hp]
  have hcard := torusCardSpec P Q h p hp hpb
  have hpow : rot P Q p ^ tcard P Q p = 1 := ROOTS_rot_pow_tcard P Q h p hp hpb
  have hccpos : 0 < tcard P Q p := by
    have := hp.two_le
    rcases LTRANS_tcard_cases P Q p with ⟨-, hcc⟩ | ⟨-, hcc⟩ <;> omega
  have hfin : IsOfFinOrder (rot P Q p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hccpos, hpow⟩
  have hopos := hfin.orderOf_pos
  obtain ⟨h2, -, hQ, -⟩ := cast_ne_zero_of_not_dvd_bad (L := ZMod p) P Q hpb
  have hrot : rot P Q p = !![(vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹,
      ((disc P Q : ℤ) : ZMod p) * ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹);
      (P : ZMod p) * (2 * (Q : ZMod p))⁻¹, (vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹] := by
    have e : (P : ZMod p) * ((disc P Q : ℤ) : ZMod p) * (2 * (Q : ZMod p))⁻¹ =
        ((disc P Q : ℤ) : ZMod p) * ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) := by ring
    rw [rot, e]
  have hVD : ((vv P Q : ℤ) : ZMod p) ^ 2 - ((P : ℤ) : ZMod p) ^ 2 * ((disc P Q : ℤ) : ZMod p) =
      4 * ((Q : ℤ) : ZMod p) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sub, vv_sq_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
  have e : (2 * (Q : ZMod p)) * (2 * (Q : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2 hQ)
  have hcs : ((vv P Q : ZMod p) * (2 * (Q : ZMod p))⁻¹) ^ 2 -
      ((disc P Q : ℤ) : ZMod p) * ((P : ZMod p) * (2 * (Q : ZMod p))⁻¹) ^ 2 = 1 := by
    linear_combination ((2 * (Q : ZMod p))⁻¹) ^ 2 * hVD +
      ((2 * (Q : ZMod p)) * (2 * (Q : ZMod p))⁻¹ + 1) * e
  have hmem : ∀ j : ℕ, ∃ x y : ZMod p, x ^ 2 - ((disc P Q : ℤ) : ZMod p) * y ^ 2 = 1 ∧
      rot P Q p ^ j = !![x, ((disc P Q : ℤ) : ZMod p) * y; y, x] := fun j => by
    rw [hrot]
    exact LTRANS_pow_mem _ _ _ hcs j
  constructor
  · intro ho x y hxy
    choose fx fy hf1 hf2 using hmem
    let f : Fin (orderOf (rot P Q p)) →
        {v : ZMod p × ZMod p // v.1 ^ 2 - (disc P Q : ZMod p) * v.2 ^ 2 = 1} :=
      fun j => ⟨(fx j, fy j), hf1 j⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have e1 : fx a = fx b := congrArg (fun v => v.1.1) hab
      have e2 : fy a = fy b := congrArg (fun v => v.1.2) hab
      have e3 : rot P Q p ^ (a : ℕ) = rot P Q p ^ (b : ℕ) := by rw [hf2, hf2, e1, e2]
      exact Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 e3)
    have hbij := hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_fin, ho])
    obtain ⟨j, hj⟩ := hbij.2 ⟨(x, y), hxy⟩
    have e1 : fx j = x := congrArg (fun v => v.1.1) hj
    have e2 : fy j = y := congrArg (fun v => v.1.2) hj
    exact ⟨j, by rw [hf2, e1, e2]⟩
  · intro H
    refine le_antisymm (Nat.le_of_dvd hccpos (orderOf_dvd_of_pow_eq_one hpow)) ?_
    choose g hg using H
    let G : {v : ZMod p × ZMod p // v.1 ^ 2 - (disc P Q : ZMod p) * v.2 ^ 2 = 1} →
        Fin (orderOf (rot P Q p)) :=
      fun v => ⟨g v.1.1 v.1.2 v.2 % orderOf (rot P Q p), Nat.mod_lt _ hopos⟩
    have hinj : Function.Injective G := by
      intro v w hvw
      have e : g v.1.1 v.1.2 v.2 % orderOf (rot P Q p) =
          g w.1.1 w.1.2 w.2 % orderOf (rot P Q p) := congrArg Fin.val hvw
      have e3 : rot P Q p ^ g v.1.1 v.1.2 v.2 = rot P Q p ^ g w.1.1 w.1.2 w.2 := by
        rw [← pow_mod_orderOf, e, pow_mod_orderOf]
      rw [hg, hg] at e3
      obtain ⟨e1, e2⟩ := LTRANS_mat_inj e3
      exact Subtype.ext (Prod.ext e1 e2)
    have hle := Nat.card_le_card_of_injective G hinj
    rwa [hcard, Nat.card_fin] at hle

end LucasArtin

#print axioms LucasArtin.torusCardSpec
#print axioms LucasArtin.torusSetConic
