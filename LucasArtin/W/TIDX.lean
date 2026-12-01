/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
Changed 1 December 2026 (part LSPLIT): port of cIndexLemmas of PiArtin/W/ORD.lean (itself adapted
from ArtinPrimitiveRoots/W/IDX.lean) to the parameters (P, Q): circleCard ↦ tcard P Q, cindex ↦ tindex.
-/
import Mathlib
import LucasArtin.Interfaces
import LucasArtin.W.ORDA
import ArtinPrimitiveRoots.W.IDX

namespace LucasArtin

theorem tIndexLemmas (P Q : ℤ) (_h : NonDeg P Q) : TIndexLemmas P Q := by
  intro p hp hpb
  have hpow : rot P Q p ^ tcard P Q p = 1 := LSPLIT_rot_pow_tcard hp hpb
  have hn := LSPLIT_tcard_pos P Q hp
  have hdvd : orderOf (rot P Q p) ∣ tcard P Q p := orderOf_dvd_of_pow_eq_one hpow
  have hopos : 0 < orderOf (rot P Q p) := Nat.pos_of_dvd_of_pos hdvd hn
  have hmul : orderOf (rot P Q p) * tindex P Q p = tcard P Q p := Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_, ?_⟩
  · constructor
    · intro h1
      rw [h1, mul_one] at hmul
      exact hmul
    · intro h1
      rw [h1] at hmul
      exact Nat.eq_of_mul_eq_mul_left hn (hmul.trans (mul_one _).symm)
  · intro k
    rw [Artin.dvd_iff_aux k (orderOf (rot P Q p)) (tindex P Q p) hopos, hmul,
      orderOf_dvd_iff_pow_eq_one]

end LucasArtin

#print axioms LucasArtin.tIndexLemmas
