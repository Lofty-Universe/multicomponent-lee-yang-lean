import LeeYangShellSign
open Set MeasureTheory
namespace LeeYangShellRatio
noncomputable section
open LeeYangShellWeightsExact LeeYangShellModel
def p (L u:ℝ):ℝ:=r L u*Real.exp (-((L^2-1)/2-L)*(1-(r L u)^2))
def F (L m:ℝ)(G:ℝ→ℝ)(z:ℝ):ℝ:=
    (G z+(∫u in 0..m,p L u*G ((r L u)^2*z)))/(1+∫u in 0..m,p L u)
theorem source_p_eq (L u:ℝ)(k:ℕ)(hk:(k:ℝ)=L^2)(hL:0<L)(hu:u<L):
    f L u*(r L u)^(k+1)=p L u:=by
  have hr:0<r L u:=by unfold r; exact sub_pos.mpr ((div_lt_one hL).mpr hu)
  unfold f logf p
  rw [sub_eq_add_neg,Real.exp_add,neg_mul,Real.exp_neg,←hk,Real.exp_nat_mul,Real.exp_log hr,pow_succ]
  field_simp [pow_ne_zero k hr.ne']
  <;> ring
theorem source_ratio (L m x:ℝ)(k:ℕ)(W G:ℝ→ℝ)(hk:(k:ℝ)=L^2)
    (hL:0<L)(hm:0≤m)(hmL:m<L)(hx:0<x)(hWx:W x≠0)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hc:Continuous G):
    F L m G (x^2)/G (x^2)=
      (1+∫u in 0..m,f L u*h L x W u)/(1+∫u in 0..m,p L u):=by
  have hg:G (x^2)≠0:=by intro hbad; apply hWx; rw [hW,hbad,mul_zero]
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
  have hpcont:Continuous (p L):=by unfold p; fun_prop
  have hppos:0≤∫u in 0..m,p L u:=intervalIntegral.integral_nonneg hm (fun u hu=>by
    unfold p
    have hru:0<r L u:=by unfold r; exact sub_pos.mpr ((div_lt_one hL).mpr (hu.2.trans_lt hmL))
    positivity)
  have hpden:1+(∫u in 0..m,p L u)≠0:=by positivity
  have hpoint (u:ℝ)(hu:u∈Icc 0 m):
      f L u*h L x W u=(p L u*G ((r L u)^2*x^2))/G (x^2):=by
    rw [source_factor L x k W G hWx hW u,hW x]
    have hxe:x^(k+1)≠0:=pow_ne_zero _ hx.ne'
    rw [mul_pow]
    have hpe:=source_p_eq L u k hk hL (hu.2.trans_lt hmL)
    calc
      _= (f L u*(r L u)^(k+1))*G ((r L u)^2*x^2)/G (x^2):=by
        field_simp [hg,hxe]
      _=_:=by rw [hpe]
  have hi:(∫u in 0..m,f L u*h L x W u)=
      (∫u in 0..m,p L u*G ((r L u)^2*x^2))/G (x^2):=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_Ioo_of_le hm
    exact fun u hu=>hpoint u (Ioo_subset_Icc_self hu)
  rw [hi,F]
  field_simp [hg,hpden]
  <;> ring
theorem source_sign (m L x:ℝ)(k:ℕ)(W Wp Wpp G:ℝ→ℝ)
    (hm:1000000≤m)(hLeq:L=10^(12*m^2))(hk:(k:ℝ)=L^2)(hk1:1≤k)
    (hx:0<x)(hWx:W x≠0)(hstat:Wp x=0)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hG:Differentiable ℝ G)
    (hWd:∀z,HasDerivAt W (Wp z) z)(hWpd:∀z,HasDerivAt Wp (Wpp z) z)
    (hWpp:Continuous Wpp)
    (hODE:∀z>0,Wpp z= -(1-L^2*(L^2+1)/z^2)*W z):
    0<F L m G (x^2)/G (x^2):=by
  have hLm:10*m≤L:=by rw [hLeq]; exact LeeYangShellSign.source_L_bound m hm
  have hL:0<L:=by linarith
  have hm0:0≤m:=by linarith
  have hmL:m<L:=by linarith
  rw [source_ratio L m x k W G hk hL hm0 hmL hx hWx hW hG.continuous]
  have hInt := LeeYangShellSign.source_integral m L x k W Wp Wpp G hm hLeq hk hk1 hx hWx hstat hW hG hWd hWpd hWpp hODE
  have hn:0<1+(∫u in 0..m,f L u*h L x W u):=by linarith [(abs_lt.mp hInt).1]
  have hp0:0≤∫u in 0..m,p L u:=intervalIntegral.integral_nonneg hm0 (fun u hu=>by
    unfold p
    have hru:0<r L u:=by unfold r; exact sub_pos.mpr ((div_lt_one hL).mpr (hu.2.trans_lt hmL))
    positivity)
  exact div_pos hn (by linarith)
#print axioms source_p_eq
#print axioms source_ratio
#print axioms source_sign
end
end LeeYangShellRatio
