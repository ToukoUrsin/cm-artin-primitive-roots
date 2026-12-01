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

Part used: namespace `OMA.H0`, third part (the uniform Chebyshev-type bound `qkg`).
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
Generalised from RH to a zero-free half-plane Re s > σ, 30 November 2026 (lemmas `qliQ`, `qlhQ`,
`qheQ`, `qpoQ`, `qhfQ`, `qluQ`, `qkgQ` are the lemmas `qli`, `qlh`, `qhe`, `qpo`, `qhf`, `qlu`, `qkg` of the
source file with the hypothesis `hRH` replaced by `hnz`); the other lemmas are used by import.
-/
import ArtinPrimitiveRoots.Port.H0c
import RankArtin.Port.H0bQ

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace OMA.H0Q
open OMA.H0
open Complex NumberField Set Filter MeasureTheory
open scoped Topology
lemma qheQ (K:Type) [Field K] [NumberField K] {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {δ y:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (hy:0 < y) (s:ℂ) (hl:σ+δ<=s.re) (hr:s.re<=2):‖qb7 K y s‖<=(y^s.re*v4 K δ)*(1+s.im^2)⁻¹:=by
 let B:=(2*|vf|+12)*(Real.log (discr K).natAbs+Module.finrank ℚ K)
 have hD:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hB:0<=B:=by dsimp [B];positivity
 have hlb:=(qlhQ K hσ hσ1 hnz hδ hδ' s hl hr).trans
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (qne K s.im) (by norm_num:(0:ℝ)<=48)) (sq_nonneg δ))
 have ht:=qn8 s (by linarith)
 have hpos:0 < 1+|s.im|:=by positivity
 rw [qb7,norm_mul,norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
 calc
   _<=(48*(B*(1+|s.im|))/δ^2)*(y^s.re*(54/(1+|s.im|)^3)):=by
     exact mul_le_mul hlb (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hy.le _)) (by positivity) (by positivity)
   _=y^s.re*v4 K δ/(1+|s.im|)^2:=by
     dsimp [B,v4];field_simp;ring
   _<=_:=by
     rw [<- div_eq_mul_inv]
     apply div_le_div_of_nonneg_left (by dsimp [v4];positivity) (by positivity)
     nlinarith [sq_abs s.im,abs_nonneg s.im]
end OMA.H0Q
end
noncomputable section
namespace OMA.H0Q
open OMA.H0
open Complex Set Filter MeasureTheory NumberField
open scoped Real Topology
lemma qpoQ (K:Type) [Field K] [NumberField K] {σ:ℝ} (hσ:1/2<=σ) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {y:ℝ} (hy:0 < y) {s:ℂ} (hs:σ < s.re):DifferentiableAt ℂ (qb7 K y) s:=by
 have hd:=qba K
 have hl:=(hd.deriv s).div (hd s) (hnz s hs)
 unfold qb7 vp logDeriv
 apply hl.neg.mul
 apply DifferentiableAt.mul
 . apply DifferentiableAt.const_cpow differentiableAt_id
   exact Or.inl (ofReal_ne_zero.mpr hy.ne')
 . apply DifferentiableAt.div (by fun_prop) (by fun_prop)
   apply mul_ne_zero (mul_ne_zero _ _) _
   all_goals apply ne_zero_of_re_pos
   . linarith
   . simp only [add_re,one_re];linarith
   . simp only [add_re,re_ofNat];linarith
lemma qhfQ (K:Type) [Field K] [NumberField K]
   {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   (N:ℝ)/3-1-(N:ℝ)^(σ+δ)*v4 K δ<=qah (L0.qh K) N /\
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(σ+δ)*v4 K δ:=by
 let y:ℝ:=N
 have hy:1<=y:=by dsimp [y];exact_mod_cast hN
 have hy':0 < y:=by linarith
 let κ:=σ+δ
 let z (u t:ℝ):ℂ:=(u:ℂ)+(t:ℂ)*I
 have hre (u t:ℝ):(z u t).re=u:=by simp [z]
 have him (u t:ℝ):(z u t).im=t:=by simp [z]
 let F:=qb7 K y
 have hert:0<=v4 K δ:=by
   have hd:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [v4];positivity
 have hdiff (s:ℂ) (h:κ<=s.re):DifferentiableAt ℂ F s :=
   qpoQ K hσ hnz hy' (by dsimp [κ] at h;linarith)
 have hbd (u t:ℝ) (hu:u∈Icc κ 2) :
     ‖F (z u t)‖<=y^u*v4 K δ*(1+t^2)⁻¹:=by
   simpa only [hre,him] using qheQ K hσ hσ1 hnz hδ hδ' hy' (z u t)
     (by rw [hre];exact hu.1) (by rw [hre];exact hu.2)
 have hκ:κ<=2:=by dsimp [κ];linarith
 have hint (u:ℝ) (hu:u∈Icc κ 2):Integrable (fun t=>F (z u t)):=by
   apply (integrable_inv_one_add_sq.const_mul (y^u*v4 K δ)).mono' _ (.of_forall fun t=>hbd u t hu)
   apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (hdiff _ (by rw [hre];exact hu.1)).continuousAt.comp (by dsimp [z];fun_prop)
 have hshift:(∫ t,F (z 2 t))=∫ t,F (z κ t):=by
   apply qmq (C:=y^(2:ℝ)*v4 K δ) hκ (fun s hl _=>hdiff s hl)
   intro s hl hr
   apply (qheQ K hσ hσ1 hnz hδ hδ' hy' s hl hr).trans
   gcongr
 let P (t:ℝ):=(y:ℂ)^(z 2 t)*(vp (z 2 t)/(z 2 t-1))
 have hP:Integrable P:=by
   apply (rieszKernel_integrable.norm.const_mul (y^2)).mono'
   . apply AEStronglyMeasurable.mul
     . apply Continuous.aestronglyMeasurable
       exact (show Continuous (z 2) by dsimp [z];fun_prop).const_cpow (.inl (ofReal_ne_zero.mpr hy'.ne'))
     . simp only [div_eq_mul_inv]
       exact rieszKernel_integrable.1.mul (show Measurable (fun t=>(z 2 t-1)⁻¹) by dsimp [z];fun_prop).aestronglyMeasurable
   . filter_upwards with t
     have hn:=abs_re_le_norm (z 2 t-1)
     norm_num [hre] at hn
     change ‖(y:ℂ)^z 2 t*(vp (z 2 t)/(z 2 t-1))‖<=y^2*‖vp (z 2 t)‖
     rw [norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos hy',hre,Real.rpow_two]
     exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hn) (sq_nonneg _)
 let A:=(1/(2*Real.pi):ℝ)
 have hPval:A • (∫ t,P t)=qab y⁻¹:=by
   have h:=qmt (inv_pos.mpr hy')
   simpa only [mellinInv,ofReal_inv,inv_cpow_ofReal_nonneg hy'.le,cpow_neg,inv_inv,ofReal_ofNat,smul_eq_mul,P,z,A] using h
 have hid (t:ℝ):LSeries (fun n=>(L0.qh K n:ℂ)) (z 2 t) *
     ((y:ℂ)^z 2 t*vp (z 2 t))=P t+F (z 2 t):=by
   let s:=z 2 t
   have hs:1 < s.re:=by change 1 < (z 2 t).re;rw [hre];norm_num
   have he:qes K =ᶠ[𝓝 s] dedekindZeta K :=
     Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {w:ℂ | (1:ℝ) < w.re} by change (1:ℝ) < s.re; exact hs)) (fun w hw=>(qd0 K).2 w (by change (1:ℝ) < w.re at hw; exact hw))
   rw [L0.qmv K hs,<- (logDeriv_congr_nhds he).eq_of_nhds,
     ql0 K (by intro h;change s=1 at h;simp [h] at hs)
       (hnz s (by linarith))]
   dsimp [P,F,qb7];ring
 have he:=qlv (L0.qh K) (ql3 K) hN
 change _=A • ∫ t,LSeries _ (z 2 t)*((y:ℂ)^z 2 t*vp (z 2 t)) at he
 simp_rw [hid] at he
 rw [integral_add hP (hint 2 ⟨hκ,le_rfl⟩),smul_add,hPval,hshift] at he
 have hm:=congrArg Complex.re he
 rw [add_re,ofReal_re] at hm
 have hv:0 < y⁻¹:=inv_pos.mpr hy'
 have hv':y⁻¹<=1:=inv_le_one_of_one_le₀ hy
 have hi:y⁻¹∈Ioc 0 1:=⟨hv,hv'⟩
 have heq:qab y⁻¹=((((1-y⁻¹)^3*y/3:ℝ)):ℂ):=by
   simp [qab,hi,div_eq_mul_inv,inv_inv];ring
 have hp:(qab y⁻¹).re<=y/3:=by
   rw [heq,ofReal_re]
   have hpow:(1-y⁻¹)^3<=1:=pow_le_one₀ (by linarith) (by linarith)
   linarith [mul_le_mul_of_nonneg_right hpow hy'.le]
 have hp_lo:y/3-1<=(qab y⁻¹).re:=by
   rw [heq,ofReal_re]
   have h1:(1-y⁻¹)^3*y/3-(y/3-1)=y⁻¹*(1-y⁻¹/3):=by
     field_simp [hy'.ne'];ring
   have h2:0<=y⁻¹*(1-y⁻¹/3):=mul_nonneg hv.le (by linarith)
   linarith
 have hb:‖∫ t,F (z κ t)‖<=y^κ*v4 K δ*Real.pi:=by
   apply (norm_integral_le_integral_norm _).trans
   rw [<- integral_univ_inv_one_add_sq,<- integral_const_mul]
   exact integral_mono (hint κ ⟨le_rfl,hκ⟩).norm (integrable_inv_one_add_sq.const_mul _)
     (fun t=>hbd κ t ⟨le_rfl,hκ⟩)
 have hh:=abs_re_le_norm (A • (∫ t,F (z κ t)))
 rw [norm_smul,Real.norm_of_nonneg (by dsimp [A];positivity)] at hh
 have hA:0<=A:=by dsimp [A];positivity
 have hh':=hh.trans (mul_le_mul_of_nonneg_left hb hA)
 have e:A*(y^κ*v4 K δ*Real.pi)=y^κ*v4 K δ/2:=by
   dsimp [A];field_simp
 have habs:|(A • ∫ t,F (z κ t)).re|<=y^κ*v4 K δ:=by
   have hnn:0<=y^κ*v4 K δ:=by positivity
   linarith
 rw [abs_le] at habs
 change y/3-1-y^κ*v4 K δ<=_/\_<=y/3+y^κ*v4 K δ
 constructor <;> linarith
lemma qluQ (K:Type) [Field K] [NumberField K]
   {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1) (hnz:∀ s:ℂ,σ<s.re->q5 K s≠0) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(σ+δ)*v4 K δ :=
 (qhfQ K hσ hσ1 hnz hδ hδ' hN).2
end OMA.H0Q
end
noncomputable section
namespace OMA.H0Q
open OMA.H0
open NumberField Finset
lemma qkgQ {σ:ℝ} (hσ:1/2<=σ) (hσ1:σ<1):∃ C:ℝ,0 < C /\ ∀ (K:Type) [Field K] [NumberField K],(∀ s:ℂ,σ<s.re->q5 K s≠0) → ∀ x:ℕ,4<=Real.log x → ∑ n∈Icc 1 x,L0.qh K n<=(8/3:ℝ)*x + C*(x:ℝ)^σ*(Real.log x)^2 * (Real.log (discr K).natAbs+Module.finrank ℚ K):=by
 let B:=2592*(2*|vf|+12)
 refine ⟨32*Real.exp 1*B,by dsimp [B];positivity,?_⟩
 intro K _ _ hnz x hx
 have hx0:0 < x:=by
  by_contra! h
  have he:x=0:=by omega
  norm_num [he] at hx
 have hx':(0:ℝ)<x:=by exact_mod_cast hx0
 let y:ℝ:=2*x
 have hy:0 < y:=by dsimp [y];positivity
 have hylog:Real.log y=Real.log 2+Real.log x:=Real.log_mul (by norm_num) hx'.ne'
 have hlog:4<=Real.log y:=by linarith [Real.log_nonneg (by norm_num:(1:ℝ)<=2)]
 have hlog':0 < Real.log y:=by linarith
 let δ:=1/Real.log y
 have hδ:0 < δ:=by dsimp [δ];positivity
 have hδ':δ<=1/4:=by dsimp [δ];rw [div_le_div_iff₀ hlog' (by norm_num)];linarith
 have ha:=qluQ K hσ hσ1 hnz hδ hδ' (N:=2*x) (by omega)
 have hb:=qn6 _ (L0.v5 K) hx0
 push_cast at ha
 change _<=y/3+y^(σ+δ)*v4 K δ at ha
 have hexp:y^δ=Real.exp 1:=by
  rw [Real.rpow_def_of_pos hy]
  dsimp [δ];rw [mul_one_div_cancel hlog'.ne']
 have hpow:y^(σ+δ)=y^σ*Real.exp 1:=by
  rw [Real.rpow_add hy,hexp]
 have hd:0<=Real.log (discr K).natAbs+Module.finrank ℚ K:=by
  have:=Real.log_nonneg (show 1<=((discr K).natAbs:ℝ) by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
  positivity
 have hE:v4 K δ=B*(Real.log (discr K).natAbs+Module.finrank ℚ K)*(Real.log y)^2:=by
  dsimp [v4,B,δ];simp only [div_eq_mul_inv,one_mul,<- inv_pow,inv_inv]
 have h2:(2:ℝ)^σ<=2:=by
  calc (2:ℝ)^σ<=(2:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1.le
   _=2:=Real.rpow_one 2
 have hyroot:y^σ<=2*(x:ℝ)^σ:=by
  rw [show y=2*(x:ℝ) from rfl,Real.mul_rpow (by norm_num:0<=(2:ℝ)) hx'.le]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx'.le σ)
 have hlogsq:(Real.log y)^2<=(2*Real.log x)^2:=by
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num:0 < (2:ℝ))]
 rw [hpow,hE] at ha
 have hB:0<=B:=by dsimp [B];positivity
 have hxs:0<=(x:ℝ)^σ:=Real.rpow_nonneg hx'.le σ
 have hprod:=mul_le_mul (mul_le_mul_of_nonneg_right hyroot (Real.exp_pos 1).le)
  (mul_le_mul_of_nonneg_left hlogsq (mul_nonneg hB hd))
  (by positivity) (by positivity)
 dsimp [y] at ha hprod
 linarith only [hb,ha,hprod]
end OMA.H0Q
end
