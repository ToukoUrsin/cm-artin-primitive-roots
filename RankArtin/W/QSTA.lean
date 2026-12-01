/-
QSTA: `RankArtin.quasiAsympFromSmoothed : QuasiAsympFromSmoothed`.

`QSTA_pit` is the Tauberian differencing argument of `OMA.A0.qkb` (ArtinPrimitiveRoots/Port/A0.lean),
with the RH input `OMA.H0.qhf` (exponent 3/4) replaced by a hypothesis with any exponent `κ < 1`.
That lemma is derived from the file
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
lefttosolve2/open-math-agents (https://github.com/lefttosolve2/open-math-agents), commit
f9b050eddd58ec2f77247bd1d093f3dc21da250b, Apache License 2.0, Copyright 2026 Guillaume Baud and the
Left to Solve contributors; see the header of ArtinPrimitiveRoots/Port/A0.lean for the full notices.
Changes Copyright 2026 Touko Ursin, released under the Apache License, Version 2.0.
-/
import RankArtin.Interfaces
import ArtinPrimitiveRoots.Port.A0
import ArtinPrimitiveRoots.W.STA1A

set_option maxHeartbeats 1600000

noncomputable section
namespace RankArtin
open Filter Finset Real NumberField
open scoped Classical Topology NumberField

lemma QSTA_alg (η N a b c E:ℝ) (hη:η≠0) (hN:N≠0) (hb:b≠0) (hab:a*b=N):
    2*((2*N)^2+(2*N)^2*(c*a)*E)/((η*N/2)^2*N)=(32/η^2)/N+(32*c*E/η^2)/b:=by
 subst hab
 have ha:a≠0:=left_ne_zero_of_mul hN
 field_simp
 ring

/-- The prime ideal theorem `∑_{n ≤ N} qh K n / N → 1` from a power-saving bound for the smoothed
sum `qah (qh K) N = ∑_{n ≤ N} qh K n (1 - n/N)^2`. -/
theorem QSTA_pit (K:Type) [Field K] [NumberField K] (κ E:ℝ) (hκ:κ<1) (hE:0<=E)
    (hbd:∀ N:ℕ,1<=N->|OMA.H0.qah (L0.qh K) N-(N:ℝ)/3|<=1+(N:ℝ)^κ*E):Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,L0.qh K n)/N) atTop (𝓝 1):=by
 let f:=L0.qh K
 let θ:ℝ:=max κ (1/2)
 have hθ0:(0:ℝ)<=θ:=le_trans (by norm_num) (le_max_right κ (1/2))
 have hθ1:θ<1:=max_lt hκ (by norm_num)
 have hκθ:κ<=θ:=le_max_left κ (1/2)
 let Err (M:ℕ):ℝ:=(M:ℝ)^2+(M:ℝ)^2*(M:ℝ)^θ*E
 have hErr_mono {a b:ℕ} (hab:a<=b):Err a<=Err b:=by
   have h:(a:ℝ)<=b:=Nat.cast_le.mpr hab
   dsimp [Err]
   have hr:(a:ℝ)^θ<=(b:ℝ)^θ:=Real.rpow_le_rpow (Nat.cast_nonneg a) h hθ0
   have ha0:(0:ℝ)<=a:=Nat.cast_nonneg a
   have hra:0<=(a:ℝ)^θ:=Real.rpow_nonneg ha0 θ
   gcongr
 have hT_abs {M:ℕ} (hM:1<=M):|OMA.A0.qd2 f M-(M:ℝ)^3/3|<=Err M:=by
   have hM1:(1:ℝ)<=M:=by exact_mod_cast hM
   have hpow:(M:ℝ)^κ<=(M:ℝ)^θ:=Real.rpow_le_rpow_of_exponent_le hM1 hκθ
   have hb:|OMA.H0.qah f M-(M:ℝ)/3|<=1+(M:ℝ)^θ*E :=
     (hbd M hM).trans (by nlinarith only [hpow,hE])
   have hM0:0<=(M:ℝ)^2:=sq_nonneg _
   rw [OMA.A0.qpu f hM]
   have heq:(M:ℝ)^2*OMA.H0.qah f M-(M:ℝ)^3/3=(M:ℝ)^2*(OMA.H0.qah f M-(M:ℝ)/3):=by ring
   rw [heq,abs_mul,abs_of_nonneg hM0]
   dsimp [Err]
   nlinarith only [mul_le_mul_of_nonneg_left hb hM0]
 have hcube (a b:ℝ):(a+2*b)^3/3-2*(a+b)^3/3+a^3/3 =
     2*b^2*(a+b):=by ring
 rw [Metric.tendsto_nhds]
 intro ε hε
 let η:ℝ:=min (ε/4) (1/4)
 have hη_pos:0 < η:=lt_min (by positivity) (by norm_num)
 have hη_le_eps:η<=ε/4:=min_le_left _ _
 have hη_le_qtr:η<=1/4:=min_le_right _ _
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have h_inv:Tendsto (fun N:ℕ=>(32/η^2)/(N:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop hNat
 have h_rpow:Tendsto (fun N:ℕ=>(32*(2:ℝ)^θ*E/η^2)/(N:ℝ)^(1-θ))
     atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith only [hθ1]:(0:ℝ) < 1-θ)).comp hNat)
 have h_sum_lim:=h_inv.add h_rpow
 rw [add_zero] at h_sum_lim
 filter_upwards [eventually_ge_atTop (⌈4/η⌉₊+4),
   h_sum_lim.eventually_lt_const (show 0 < ε/4 by positivity)] with N hN hsmall
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hηN:4<=η*N:=by
   have h1:4/η<=(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/η⌉₊<=N by omega))
   rw [mul_comm]
   exact (div_le_iff₀ hη_pos).mp h1
 let H:ℕ:=⌊η*N⌋₊
 have hH_le:(H:ℝ)<=η*N:=Nat.floor_le (by positivity)
 have hH_ge:η*N/2<=H:=by
   have:=Nat.lt_floor_add_one (η*N)
   linarith only [this,hηN]
 have hH_pos:0 < (H:ℝ):=by linarith only [hH_ge,hηN]
 have hH_nat_pos:1<=H:=by
   by_contra! h0
   have:H=0:=by omega
   simp [this] at hH_pos
 have h2H_lt:2*H < N:=by
   have:(2*H:ℝ) < N:=by nlinarith only [hH_le,hη_le_qtr,hNpos]
   exact_mod_cast this
 have hN2H_le:N+2*H<=2*N:=by omega
 have hErr_2N:2*Err (2*N)/((H:ℝ)^2*N) < ε/4:=by
   have hH2:(η*N/2)^2<=(H:ℝ)^2:=by nlinarith only [hH_ge,hH_pos,hηN]
   have hErr_nn:0<=Err (2*N):=by dsimp [Err];positivity
   have h1:2*Err (2*N)/((H:ℝ)^2*N) <=
       2*Err (2*N)/((η*N/2)^2*N):=by
     gcongr
   have h2:2*Err (2*N)/((η*N/2)^2*N) =
       (32/η^2)/(N:ℝ)+(32*(2:ℝ)^θ*E/η^2)/(N:ℝ)^(1-θ):=by
     dsimp [Err]
     push_cast
     rw [Real.mul_rpow (by norm_num:(0:ℝ)<=2) hNpos.le]
     have hN14:(N:ℝ)^θ*(N:ℝ)^(1-θ)=(N:ℝ):=by
       rw [<- Real.rpow_add hNpos,add_sub_cancel,Real.rpow_one]
     have hN14_pos:(0:ℝ) < (N:ℝ)^(1-θ):=Real.rpow_pos_of_pos hNpos _
     exact QSTA_alg η N ((N:ℝ)^θ) ((N:ℝ)^(1-θ)) ((2:ℝ)^θ) E hη_pos.ne' hNpos.ne' hN14_pos.ne' hN14
   linarith only [h1,h2,hsmall]
 have hUp:(∑ n∈Icc 1 N,f n)/N < 1+ε:=by
   have hsand:=(OMA.A0.qit f (L0.v5 K) N H).1
   have hA:=(abs_le.mp (hT_abs (M:=N+2*H) (by omega))).2
   have hB:=(abs_le.mp (hT_abs (M:=N+H) (by omega))).1
   have hC:=(abs_le.mp (hT_abs (M:=N) (by omega))).2
   have hE1:Err N<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err (N+2*H)<=Err (2*N):=hErr_mono hN2H_le
   have hmain:(((N+2*H:ℕ):ℝ)^3/3-2*((N+H:ℕ):ℝ)^3/3+(N:ℝ)^3/3) =
       2*(H:ℝ)^2*((N:ℝ)+H):=by push_cast;exact hcube N H
   have hcomb:2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n) <=
       2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hdiv:(∑ n∈Icc 1 N,f n)/N<=((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     have hstep:(∑ n∈Icc 1 N,f n)/N <=
         (2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N):=by
       rw [div_le_div_iff₀ hNpos hden]
       linarith only [hmul]
     have hsimp:(2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N) =
         ((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
       field_simp [hH_pos.ne',hNpos.ne'];ring
     linarith only [hstep,hsimp]
   have hNH:((N:ℝ)+H)/N<=1+η:=by
     rw [div_le_iff₀ hNpos];linarith only [hH_le]
   linarith only [hdiv,hNH,hErr_2N,hη_le_eps,hε]
 have hLo:1 - ε < (∑ n∈Icc 1 N,f n)/N:=by
   let N':ℕ:=N-2*H
   have hN'_add:N'+2*H=N:=by omega
   have hsand:=(OMA.A0.qit f (L0.v5 K) N' H).2
   rw [hN'_add] at hsand
   have hA:=(abs_le.mp (hT_abs (M:=N) (by omega))).1
   have hB:=(abs_le.mp (hT_abs (M:=N'+H) (by omega))).2
   have hC:=(abs_le.mp (hT_abs (M:=N') (by omega))).1
   have hE1:Err N'<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N'+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err N<=Err (2*N):=hErr_mono (by omega)
   have hmain:((N:ℝ)^3/3-2*((N'+H:ℕ):ℝ)^3/3+(N':ℝ)^3/3) =
       2*(H:ℝ)^2*((N':ℝ)+H):=by
     have hNeq:(N:ℝ)=(N':ℝ)+2*H:=by exact_mod_cast hN'_add.symm
     rw [hNeq];push_cast;exact hcube N' H
   have hcomb:2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N) <=
       2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hstep:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) <=
       (∑ n∈Icc 1 N,f n)/N:=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     rw [div_le_div_iff₀ hden hNpos]
     linarith only [hmul]
   have hsimp:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) =
       ((N':ℝ)+H)/N-2*Err (2*N)/((H:ℝ)^2*N):=by
     field_simp [hH_pos.ne',hNpos.ne'];ring
   have hNH:1 - η<=((N':ℝ)+H)/N:=by
     rw [le_div_iff₀ hNpos]
     have hNeq:(N':ℝ)+2*H=N:=by exact_mod_cast hN'_add
     linarith only [hNeq,hH_le]
   linarith only [hstep,hsimp,hNH,hErr_2N,hη_le_eps,hε]
 rw [Real.dist_eq,abs_lt]
 constructor <;> linarith only [hUp,hLo]

theorem quasiAsympFromSmoothed : QuasiAsympFromSmoothed := by
  intro σ hS K _ _ _ hZ
  obtain ⟨κ, E, hκ, hE, hbd⟩ := hS K hZ
  exact Artin.STA1_main K (QSTA_pit K κ E hκ hE hbd)

end RankArtin
end

#print axioms RankArtin.quasiAsympFromSmoothed
