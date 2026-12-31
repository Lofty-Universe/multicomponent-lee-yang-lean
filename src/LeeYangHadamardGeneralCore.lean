import LeeYangHadamardRoots
import LeeYangHadamardProduct
import LeeYangHadamardGrowth
import LeeYangHadamardExponential
import LeeYangHadamardQuotient
open Set Filter
open scoped Topology
namespace LeeYangHadamardGeneral
open LeeYangHadamardCount LeeYangHadamardSummable LeeYangHadamardRoots LeeYangHadamardProduct LeeYangHadamardGrowth LeeYangHadamardExponential LeeYangHadamardQuotient LeeYangHadamardLog
noncomputable section
theorem source_general_of_order (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)
    (g:Bool)(α q Q K B:ℝ)(hα:0<α)(hq:α<q)(hQ:q<Q)(hQD:Q<(degree g:ℝ))(hg:g=true→1≤q)
    (hK:0<K)(hB:0<B)(hGrowth:∀z,‖f z‖≤K*Real.exp (B*‖z‖^α))
    (hRootOrder:∀ (hgS:Summable (fun i:I f=>‖a i‖^(degree g))),∀z,analyticOrderAt (P g (a (f:=f))) z=analyticOrderAt f z):
    ∃d:ℂ,(g=false→d=0)∧∀z,f z=f 0*Complex.exp (d*z)*P g (a (f:=f)) z:=by
  obtain ⟨C,hC,hCount⟩:=source_growth_count f hf h0 α K B hα hK hB hGrowth
  have H1:=source_weighted f hf h0 α q C hα hq hC hCount
  have H2:=source_weighted f hf h0 α (degree g:ℝ) C hα (hq.trans (hQ.trans hQD)) hC hCount
  have hqS:=source_summable f hf h0 q H1
  have hdS0:=source_summable f hf h0 (degree g:ℝ) H2
  have hdS:Summable (fun i:I f=>‖a i‖^(degree g)):=by simpa only [Real.rpow_natCast] using hdS0
  let P0:=P g (a (f:=f))
  have hP0:P0 0=1:=by unfold P0 P;simp [source_factor_one]
  have hP:Differentiable ℂ P0:=source_entire g _ hdS
  have hOrder:∀z,analyticOrderAt f z=analyticOrderAt P0 z:=fun z=>(hRootOrder hdS z).symm
  obtain ⟨G,hG,hGnz,hG0,hEq⟩:=source_quotient f P0 hf hP hP0 h0 hOrder
  obtain ⟨M,hM,hMbound⟩:=source_grow g (a (f:=f)) q Q α K B hα hq hQ (hQ.le.trans hQD.le) hg hK hB hqS hdS f G hG hEq hGrowth
  let H:ℂ→ℂ:=fun z=>G z/f 0
  have hH:Differentiable ℂ H:=hG.div_const _
  have hHnz:∀z,H z≠0:=fun z=>div_ne_zero (hGnz z) h0
  have hH0:H 0=1:=by unfold H;rw [hG0,div_self h0]
  obtain ⟨L,hL,hL0,hLexp⟩:=source_log H hH hHnz hH0
  let M':ℝ:=M+|Real.log ‖f 0‖|+1
  have hM':0<M':=by unfold M';positivity
  have hQ0:0<Q:=hα.trans (hq.trans hQ)
  have hLbound:∀z,(L z).re≤M'*(1+‖z‖)^Q:=by
    intro z
    rw [source_log_re H L hLexp z]
    have hG0z:0<‖G z‖:=norm_pos_iff.mpr (hGnz z)
    have hF0:0<‖f 0‖:=norm_pos_iff.mpr h0
    unfold H M'
    rw [norm_div,Real.log_div hG0z.ne' hF0.ne']
    have hlog:=Real.log_le_log hG0z (hMbound z)
    rw [Real.log_exp] at hlog
    have hp:1≤(1+‖z‖)^Q:=Real.one_le_rpow (by linarith [norm_nonneg z]) hQ0.le
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (Real.log ‖f 0‖)),neg_abs_le (Real.log ‖f 0‖)]
  cases hg':g
  · have hQ1:Q<1:=by simpa [degree,hg'] using hQD
    have hc:=source_constant L hL hL0 Q M' hQ0.le hQ1 hM' hLbound
    refine ⟨0,fun _=>rfl,?_⟩
    intro z
    have hExp:=hLexp z
    rw [hc z,Complex.exp_zero] at hExp
    have hGz:G z=f 0:=by unfold H at hExp;exact (div_eq_one_iff_eq h0).mp hExp.symm
    rw [hEq,hGz,zero_mul,Complex.exp_zero,mul_one]
    unfold P0
    rw [hg']
  · have hQ2:Q<2:=by simpa [degree,hg'] using hQD
    obtain ⟨d,hd⟩:=source_affine L hL hL0 Q M' hQ0.le hQ2 hM' hLbound
    refine ⟨d,by simp [hg'],?_⟩
    intro z
    have hExp:=hLexp z
    rw [hd z] at hExp
    have hGz:G z=f 0*Complex.exp (d*z):=by unfold H at hExp; have H: G z=Complex.exp (d*z)*f 0:=(div_eq_iff h0).mp hExp.symm; simpa only [mul_comm] using H
    rw [hEq,hGz]
    unfold P0
    rw [hg']
#print axioms source_general_of_order
end
end LeeYangHadamardGeneral