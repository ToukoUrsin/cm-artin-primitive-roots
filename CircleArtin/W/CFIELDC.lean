/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
/-
CFIELDC: the circle `x² + y² = 1` over `𝔽_p`, `p` odd, has `p - 1` points if `p ≡ 1 mod 4` and
`p + 1` points if `p ≡ 3 mod 4` (rational parametrization from the point `(-1, 0)`).
-/
import Mathlib
import CircleArtin.Interfaces

open Finset

namespace CircleArtin

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The rational parametrization `t ↦ ((1 - t²)/(1 + t²), 2t/(1 + t²))` of the circle. -/
def CFIELD_param (t : F) : F × F := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

theorem CFIELD_circle_eq (h2 : (2 : F) ≠ 0) :
    (univ.filter fun v : F × F => v.1 ^ 2 + v.2 ^ 2 = 1) =
      insert ((-1 : F), (0 : F)) ((univ.filter fun t : F => t ^ 2 ≠ -1).image CFIELD_param) := by
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Prod.mk.injEq, CFIELD_param]
  constructor
  · intro h
    by_cases hx : x = -1
    · left
      subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ 2 = 0 := by linear_combination h
      exact (pow_eq_zero_iff two_ne_zero).mp this
    · right
      have hx1 : 1 + x ≠ 0 := fun h' => hx (by linear_combination h')
      have ht : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
        field_simp
        linear_combination h
      have ht2 : 1 - (y / (1 + x)) ^ 2 = 2 * x / (1 + x) := by
        rw [show 1 - (y / (1 + x)) ^ 2 = 2 - (1 + (y / (1 + x)) ^ 2) by ring, ht]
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
    · have hne : 1 + t ^ 2 ≠ 0 := fun h' => ht (by linear_combination h')
      field_simp
      ring

theorem CFIELD_not_mem (h2 : (2 : F) ≠ 0) :
    ((-1 : F), (0 : F)) ∉ (univ.filter fun t : F => t ^ 2 ≠ -1).image CFIELD_param := by
  intro h
  obtain ⟨t, ht, h⟩ := mem_image.mp h
  rw [mem_filter] at ht
  have hne : 1 + t ^ 2 ≠ 0 := fun h' => ht.2 (by linear_combination h')
  have h1 : (1 - t ^ 2) / (1 + t ^ 2) = -1 := congrArg Prod.fst h
  rw [div_eq_iff hne] at h1
  exact h2 (by linear_combination h1)

theorem CFIELD_param_injOn (h2 : (2 : F) ≠ 0) :
    Set.InjOn (CFIELD_param (F := F)) ↑(univ.filter fun t : F => t ^ 2 ≠ -1) := by
  have key : ∀ t : F, t ^ 2 ≠ -1 →
      (CFIELD_param t).2 / (1 + (CFIELD_param t).1) = t := by
    intro t ht
    have hne : 1 + t ^ 2 ≠ 0 := fun h' => ht (by linear_combination h')
    have h1 : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
      field_simp
      ring
    simp only [CFIELD_param]
    rw [h1]
    field_simp
  intro t ht t' ht' h
  have ht0 : t ^ 2 ≠ -1 := by simpa using ht
  have ht0' : t' ^ 2 ≠ -1 := by simpa using ht'
  calc t = (CFIELD_param t).2 / (1 + (CFIELD_param t).1) := (key t ht0).symm
    _ = (CFIELD_param t').2 / (1 + (CFIELD_param t').1) := by rw [h]
    _ = t' := key t' ht0'

/-- `#{x² + y² = 1} + #{t² = -1} = #F + 1`. -/
theorem CFIELD_card_circle (h2 : (2 : F) ≠ 0) :
    (univ.filter fun v : F × F => v.1 ^ 2 + v.2 ^ 2 = 1).card +
      (univ.filter fun t : F => t ^ 2 = -1).card = Fintype.card F + 1 := by
  rw [CFIELD_circle_eq h2, card_insert_of_notMem (CFIELD_not_mem h2),
    card_image_of_injOn (CFIELD_param_injOn h2)]
  have := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun t : F => t ^ 2 = -1)
  rw [card_univ] at this
  have e : (univ.filter fun t : F => t ^ 2 ≠ -1) = univ.filter fun t : F => ¬ t ^ 2 = -1 := by
    ext t
    simp
  rw [e]
  omega

end

theorem CFIELD_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')

theorem CFIELD_card_sqrt_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter fun t : ZMod p => t ^ 2 = -1).card = if p % 4 = 1 then 2 else 0 := by
  have h2 := CFIELD_two_ne_zero p hp2
  split_ifs with h4
  · obtain ⟨t₀, ht₀⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have ht0 : t₀ ≠ 0 := by
      rintro rfl
      simp at ht₀
    have hne : t₀ ≠ -t₀ := by
      intro h
      have : (2 : ZMod p) * t₀ = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      exacts [h2 h', ht0 h']
    have : (univ.filter fun t : ZMod p => t ^ 2 = -1) = {t₀, -t₀} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [ht₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [this, card_pair hne]
  · have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _ ht
    have hsq : IsSquare (-1 : ZMod p) := ⟨t, by rw [← ht, sq]⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega

theorem circleCardSpec : CircleCardSpec := by
  intro p hp hp2
  have := Fact.mk hp
  have hcard : Nat.card {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = 1} =
      (univ.filter fun v : ZMod p × ZMod p => v.1 ^ 2 + v.2 ^ 2 = 1).card :=
    Nat.subtype_card _ (by simp)
  have h := CFIELD_card_circle (F := ZMod p) (CFIELD_two_ne_zero p hp2)
  rw [CFIELD_card_sqrt_neg_one p hp2, ZMod.card] at h
  have hpos := hp.two_le
  rw [hcard]
  unfold circleCard
  split_ifs at h ⊢ <;> omega

end CircleArtin

#print axioms CircleArtin.circleCardSpec
