/-
This file is derived from the file
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
lefttosolve2/open-math-agents (https://github.com/lefttosolve2/open-math-agents), commit
f9b050eddd58ec2f77247bd1d093f3dc21da250b (29 November 2026, GitHub account parker-spec),
Apache License 2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The header of that file carries the following notices, kept here unchanged:

  # Dedekind zeta bounds for the Artin tail

  Adapted under Apache-2.0 from AxiomMath/DedekindZetaZeroFree at
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 and LeanPool/lean-pool at
  68aa6ee63d20ad76bcc15f595adfc72949991f06. Port from the ERH H1 reference.
  Includes Kummer degree positivity and tail components adapted under Apache-2.0
  from @senamakel (parts.i.R1.H2/H3/H4), @aliuyar1234, @pyaf (parts.ii.R1), PrimeNumberTheoremAnd, and artin-grh.
  Copyright (c) 2026 The FLT Project. All rights reserved.
  Authors: The FLT Project
  Copyright (c) 2026 Imperial College London. All rights reserved.

Part used: namespace `OMA.H0`, second part.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
Generalised from RH to a zero-free half-plane Re s > σ, 30 November 2026 (lemmas `qliQ`, `qlhQ`,
`qheQ`, `qpoQ`, `qhfQ`, `qluQ`, `qkgQ` are the lemmas `qli`, `qlh`, `qhe`, `qpo`, `qhf`, `qlu`, `qkg` of the
source file with the hypothesis `hRH` replaced by `hnz`); the other lemmas are used by import.
-/
import ArtinPrimitiveRoots.Port.H0b

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace OMA.H0Q
open OMA.H0
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]
lemma qliQ {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {δ:ℝ} (hδ:0 < δ) (t:ℝ):∀ w∈ball (2+(t:ℂ)*I) (2-σ-δ/2), Real.log ‖q5 K w/q5 K (2+(t:ℂ)*I)‖<=qj4 K t:=by
 let c:ℂ:=2+(t:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have hcim:c.im=t:=by simp [c]
 intro w hw
 have hh:‖w-c‖ < 2-σ-δ/2:=by simpa only [c,<- dist_eq_norm] using mem_ball.mp hw
 have hre:=abs_re_le_norm (w-c)
 rw [sub_re,hc] at hre
 have hw1:σ < w.re:=by linarith [(abs_le.mp hre).1]
 have hw2:w.re<=7/2:=by linarith [(abs_le.mp hre).2]
 have hwb:=qmn K (s:=w) (by linarith) hw2
 have hwpos:=norm_pos_iff.mpr (hnz w hw1)
 have hcpos:=norm_pos_iff.mpr (hnz c (by rw [hc];linarith))
 have hn:‖w+2‖<=|t|+6:=by
  have h1:=norm_add_le (w-c) (c+2)
  rw [show w-c+(c+2)=w+2 by ring] at h1
  have h2:=norm_le_abs_re_add_abs_im (c+2)
  simp only [add_re,re_ofNat,hc,add_im,im_ofNat,add_zero,hcim] at h2
  norm_num at h2
  linarith
 have hD:(0:ℝ) < (discr K).natAbs:=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hlog:=Real.log_le_log hwpos (hwb.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)))
 have ht:0 < |t|+6:=by positivity
 rw [Real.log_mul (mul_pos (Real.exp_pos _) hD).ne' (pow_pos ht _).ne',
  Real.log_mul (Real.exp_pos _).ne' hD.ne',Real.log_exp,Real.log_pow] at hlog
 have hc1:1<=‖c-1‖:=by
  have h:=abs_re_le_norm (c-1)
  norm_num [sub_re,hc] at h
  exact h
 have hcZ:=qgr K (s:=c) (by rw [hc];norm_num)
 have hlow:-(vf*Module.finrank ℚ K)<=Real.log ‖q5 K c‖:=by
  rw [qhw K (by intro he;simp [he] at hc),
   (qd0 K).2 c (by rw [hc];norm_num),norm_mul,
   Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (L0.qfp K (by rw [hc];norm_num)))]
  linarith [(abs_le.mp hcZ).1,Real.log_nonneg hc1]
 change Real.log ‖q5 K w/q5 K c‖<=_
 rw [norm_div,Real.log_div hwpos.ne' hcpos.ne']
 simp only [Nat.cast_add,Nat.cast_one] at hlog
 dsimp [qj4]
 linarith
lemma qlhQ (K:Type) [Field K] [NumberField K] {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (s:ℂ) (hl:σ+δ<=s.re) (hr:s.re<=2):‖logDeriv (q5 K) s‖<=48*qj4 K s.im/δ^2:=by
 let c:ℂ:=2+(s.im:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have ht:c.im=s.im:=by simp [c]
 have hR:0 < 2-σ-δ/2:=by linarith
 have hz:dist s c<=(2-σ-δ/2)-2*(δ/4):=by
  rw [dist_eq_norm,show s-c=((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [hc,ht],norm_real,Real.norm_eq_abs,
   abs_of_nonpos (by linarith)]
  linarith
 have hn (w:ℂ) (hw:w∈ball c (2-σ-δ/2)):q5 K w≠0:=by
  apply hnz
  have hh:=abs_re_le_norm (w-c)
  rw [sub_re,hc,<- dist_eq_norm] at hh
  linarith [mem_ball.mp hw,(abs_le.mp hh).1]
 have hm:=qliQ K hσ hσ1 hnz hδ s.im
 have h0:=hm c (mem_ball_self hR)
 change Real.log ‖q5 K c/q5 K c‖<=_ at h0
 rw [div_self (hn c (mem_ball_self hR)),norm_one,Real.log_one] at h0
 apply (qkm (by linarith:0 < δ/4) hR hz (qba K).differentiableOn hn hm).trans
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg δ)) h0,
  mul_nonneg (mul_nonneg (by linarith:(0:ℝ)<=2*σ-1) (sq_nonneg δ)) h0]
end OMA.H0Q
end
