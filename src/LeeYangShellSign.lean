import LeeYangShellModel
import LeeYangShellOscillatory
open Set MeasureTheory
namespace LeeYangShellSign
noncomputable section
open LeeYangShellWeightsExact LeeYangShellModel
theorem source_L_bound (m:ℝ)(hm:1000000≤m):
    10*m≤(10:ℝ)^(12*m^2):=by
  have hx:Real.exp (2:ℝ)<10:=by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have hlog:2<Real.log 10:=(Real.lt_log_iff_exp_lt (by norm_num)).mpr hx
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)]
  have he:=Real.add_one_le_exp (Real.log 10*(12*m^2))
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog.le) (show 0≤12*m^2 by positivity)]
theorem source_Wp_zero (k:ℕ)(W Wp G:ℝ→ℝ)(hk:1≤k)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hWd:∀z,HasDerivAt W (Wp z) z)
    (hG:Differentiable ℝ G):Wp 0=0:=by
  have hcoef:HasDerivAt (fun z:ℝ=>z^(k+1)) 0 0:=by
    convert (hasDerivAt_id (0:ℝ)).pow (k+1) using 1
    all_goals first | rfl | (funext z; rfl) | (simp [id,zero_pow (show k≠0 by omega)])
  have hg: DifferentiableAt ℝ (fun z=>G (z^2)) (0:ℝ):=(hG _).comp _ ((differentiableAt_id).pow 2)
  have hder:=hcoef.mul hg.hasDerivAt
  have heq:HasDerivAt W 0 0:=by
    have heq : W=(fun z=>z^(k+1))*(fun z=>G (z^2)):=funext hW
    rw [heq]
    simpa using hder
  exact ((hWd 0).deriv.symm.trans heq.deriv)
theorem source_integral (m L x:ℝ)(k:ℕ)(W Wp Wpp G:ℝ→ℝ)
    (hm:1000000≤m)(hLeq:L=10^(12*m^2))(hk:(k:ℝ)=L^2)(hk1:1≤k)
    (hx:0<x)(hWx:W x≠0)(hstat:Wp x=0)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hG:Differentiable ℝ G)
    (hWd:∀z,HasDerivAt W (Wp z) z)(hWpd:∀z,HasDerivAt Wp (Wpp z) z)
    (hWpp:Continuous Wpp)
    (hODE:∀z>0,Wpp z= -(1-L^2*(L^2+1)/z^2)*W z):
    |∫u in 0..m,f L u*h L x W u|<1:=by
  have hLm:10*m≤L:=by rw [hLeq]; exact source_L_bound m hm
  have hL:10≤L:=by linarith
  have hLp:0<L:=by linarith
  have hmL:m≤L/10:=by linarith
  have hWc:Continuous W:=continuous_iff_continuousAt.mpr fun z=>(hWd z).continuousAt
  have hWpc:Continuous Wp:=continuous_iff_continuousAt.mpr fun z=>(hWpd z).continuousAt
  have hhc:Continuous (h L x W):=continuous_iff_continuousAt.mpr fun u=>(source_hDeriv L x W Wp hWd u).continuousAt
  have hhpc:Continuous (hp L x W Wp):=continuous_iff_continuousAt.mpr fun u=>(source_hpDeriv L x W Wp Wpp hWpd u).continuousAt
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
  have hhppc:Continuous (hpp L x W Wpp):=by unfold hpp; fun_prop
  have hr0:r L 0=1:=by simp [r]
  have hrL:r L L=0:=by simp [r,hLp.ne']
  have hh0:h L x W 0=1:=by simp [h,hr0,hWx]
  have hhp0:hp L x W Wp 0=0:=by simp [hp,hr0,hstat]
  have hD0:D L 0=0:=by simp [D,hr0]
  have hWL:W 0=0:=by rw [hW]; simp
  have hhL:h L x W L=0:=by simp [h,hrL,hWL]
  have hpL:hp L x W Wp L=0:=by simp [hp,hrL,source_Wp_zero k W Wp G hk1 hW hWd hG]
  let a0:=a L (L^2) x
  have he:=LeeYangShellEnergy.source_energy L a0 (h L x W) (hp L x W Wp) (D L) (DD L)
    hLp hhc hhpc (source_energy_cont L x k W Wp G hLp hk1 hWx hWpc hG.continuous hW)
    hh0 hhp0 hD0 hhL hpL (fun u _=>source_hDeriv L x W Wp hWd u)
    (fun u hu=>by rw [←source_ode L x W Wpp hLp hx u hu.2 hODE]; exact source_hpDeriv L x W Wp Wpp hWpd u)
    (fun u hu=>source_dDeriv L u hLp hu.2)
    (fun u hu=>source_DD_lower L u hLp hu.1.le hu.2)
  have ha:0<a0:=lt_of_lt_of_le he.1 he.2.1
  have hh:=LeeYangShellOscillatory.source_weighted L m a0 (h L x W) (hp L x W Wp) (hpp L x W Wpp)
    hL (by linarith) hmL ha hhc hhpc hhppc
    (fun u _=>source_hpDeriv L x W Wp Wpp hWpd u)
    (fun u hu=>source_ode L x W Wpp hLp hx u hu.2 hODE) he.2.1 he.2.2
  apply lt_of_le_of_lt hh
  rw [hLeq]
  exact LeeYangShellNumeric.source_end m hm
#print axioms source_L_bound
#print axioms source_Wp_zero
#print axioms source_integral
end
end LeeYangShellSign
