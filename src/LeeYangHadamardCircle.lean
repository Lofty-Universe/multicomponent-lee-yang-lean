import LeeYangHadamardFactorLower
import LeeYangHadamardRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangHadamardCircle
open LeeYangHadamardProduct LeeYangHadamardFactorLower LeeYangHadamardRadius
noncomputable section
variable {ι:Type*}
theorem source_circle (g:Bool)(a:ι→ℂ)(q:ℝ)(hq:0<q)(hqD:q≤(degree g:ℝ))(hg:g=true→1≤q)
    (ha:Summable (fun i=>‖a i‖^q))(haD:Summable (fun i=>‖a i‖^(degree g)))(T:ℝ)(hT:1≤T):
    ∃R:ℝ,T≤R∧R≤2*T∧∀z:ℂ,‖z‖=R→
      ‖P g a z‖≥Real.exp (-(2+(2:ℝ)^q*(Real.log (12*(1+(∑'i,‖a i‖^q)*(4*T)^q))+1))*R^q*(∑'i,‖a i‖^q)):=by
  classical
  let A:=∑'i,‖a i‖^q
  have hA:0≤A:=tsum_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)
  let δ0:ℝ:=((4*T)⁻¹)^q
  have hd0:0<δ0:=by unfold δ0;positivity
  have hco:∀ᶠi in cofinite,‖a i‖^q<δ0:=ha.tendsto_cofinite_zero.eventually_lt_const hd0
  have hF:{i|δ0≤‖a i‖^q}.Finite:=by
    have H:=Filter.eventually_cofinite.mp hco
    simpa only [not_lt] using H
  let s:=hF.toFinset
  have hs:∀i,i∈s↔δ0≤‖a i‖^q:=fun i=>hF.mem_toFinset
  have hN:(s.card:ℝ)≤A*(4*T)^q:=by
    have H1:(s.card:ℝ)*δ0≤∑ i∈s,‖a i‖^q:=by rw [←nsmul_eq_mul,←Finset.sum_const];exact Finset.sum_le_sum fun i hi=>(hs i).mp hi
    have H2:(∑ i∈s,‖a i‖^q)≤A:=ha.sum_le_tsum _ (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)
    have H:=H1.trans H2
    unfold δ0 at H
    rw [Real.inv_rpow (by positivity)] at H
    exact (mul_inv_le_iff₀ (show 0<(4*T)^q by positivity)).mp H
  obtain ⟨R,hR,hR',hsep⟩:=source_radius s (fun i=>‖a i‖⁻¹) T (by linarith)
  have hRpos:0<R:=by linarith
  let L:=Real.log (12*((s.card:ℝ)+1))
  have hL:0≤L:=Real.log_nonneg (by linarith [show 0≤(s.card:ℝ) by positivity])
  have hLog:L≤Real.log (12*(1+A*(4*T)^q)):=Real.log_le_log (by positivity) (by linarith)
  let D:=2+(2:ℝ)^q*(L+1)
  have hD:0<D:=by unfold D;positivity
  refine ⟨R,hR,hR',?_⟩
  intro z hz
  have Hlog:∀i,-D*‖a i*z‖^q≤Real.log ‖factor g (a i*z)‖:=by
    intro i
    by_cases hw:‖a i*z‖≤1/2
    · have he:‖a i*z‖^(degree g)≤‖a i*z‖^q:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (by linarith) hq.le hqD
      have h1:2≤D:=by unfold D;linarith [show 0≤(2:ℝ)^q*(L+1) by positivity]
      have H:=source_small_log g _ hw
      nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(2:ℝ) by norm_num),mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (a i*z)) q)]
    · have hA0:0<‖a i‖:=by
        by_contra! h
        have h0:‖a i‖=0:=le_antisymm h (norm_nonneg _)
        have H:=not_le.mp hw
        rw [norm_mul,h0,zero_mul] at H
        linarith
      have hAi:(4*T)⁻¹≤‖a i‖:=by
        rw [←one_div]
        apply (div_le_iff₀ (by positivity)).mpr
        have H:=not_le.mp hw
        rw [norm_mul,hz] at H
        nlinarith [mul_le_mul_of_nonneg_left hR' hA0.le]
      have hi:i∈s:=(hs i).mpr (Real.rpow_le_rpow (by positivity) hAi hq.le)
      have hnz:a i≠0:=norm_pos_iff.mp hA0
      have H1:T/(3*((s.card:ℝ)+1))≤|R-‖a i‖⁻¹|:=hsep i hi
      have H2:|R-‖a i‖⁻¹|≤‖z-(a i)⁻¹‖:=by simpa [hz,norm_inv] using abs_norm_sub_norm_le z ((a i)⁻¹)
      have H3:‖1-a i*z‖=‖a i‖*‖z-(a i)⁻¹‖:=by
        rw [←norm_mul]
        have he:a i*(z-(a i)⁻¹)=-(1-a i*z):=by rw [mul_sub,mul_inv_cancel₀ hnz];ring
        rw [he,norm_neg]
      have hb:Real.exp (-L)≤‖1-a i*z‖:=by
        rw [Real.exp_neg,Real.exp_log (show 0<12*((s.card:ℝ)+1) by positivity),H3]
        calc
          _=(4*T)⁻¹*(T/(3*((s.card:ℝ)+1))):=by field_simp <;> ring
          _≤_:=mul_le_mul hAi (H1.trans H2) (by positivity) hA0.le
      have H:=source_large_log g _ q L hq hg hL (not_le.mp hw).le hb
      exact (mul_le_mul_of_nonneg_right (show -D≤-(2^q*(L+1)) by unfold D;linarith) (Real.rpow_nonneg (norm_nonneg _) _)).trans H
  have hNo:∀i,factor g (a i*z)≠0:=by
    intro i
    by_contra h
    have hw:a i*z=1:=(source_factor_zero g _).mp h
    have hAi:0<‖a i‖:=by
      have hAi:a i≠0:=by intro H;rw [H,zero_mul] at hw;norm_num at hw
      exact norm_pos_iff.mpr hAi
    have hSmall:(4*T)⁻¹≤‖a i‖:=by
      have H:=congrArg norm hw
      rw [norm_mul,hz,norm_one] at H
      rw [←one_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hR' hAi.le]
    have hi:i∈s:=(hs i).mpr (Real.rpow_le_rpow (by positivity) hSmall hq.le)
    have H2:‖a i‖*R=1:=by simpa [norm_mul,hz] using congrArg norm hw
    have he:R=‖a i‖⁻¹:=eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using H2)
    have H:=hsep i hi
    rw [he,sub_self,abs_zero] at H
    exact (not_le_of_gt (by positivity : 0<T/(3*((s.card:ℝ)+1)))) H
  have hsumm:=source_diff_summable g a haD z
  have hlogs:Summable (fun i=>Real.log ‖factor g (a i*z)‖):=by
    have H:=hsumm.summable_log_norm_one_add (f:=fun i=>factor g (a i*z)-1)
    simpa using H
  have hlow:-(D*R^q*A)≤∑'i,Real.log ‖factor g (a i*z)‖:=by
    have hh:Summable (fun i=>-D*‖a i*z‖^q):=by
      have he:(fun i=>-D*‖a i*z‖^q)=(fun i=>(-D*R^q)*‖a i‖^q):=by
        funext i
        rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),hz]
        ring
      rw [he];exact ha.mul_left _
    have H:=hh.tsum_le_tsum Hlog hlogs
    have he:(∑'i,-D*‖a i*z‖^q)=-(D*R^q*A):=by
      unfold A
      simp_rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),hz,show ∀i,-D*(‖a i‖^q*R^q)=(-D*R^q)*‖a i‖^q from fun i=>by ring,tsum_mul_left]
      ring
    rwa [he] at H
  have hm:Multipliable (fun i=>factor g (a i*z)):=by
    have H:=multipliable_one_add_of_summable (f:=fun i=>factor g (a i*z)-1) hsumm
    simpa using H
  have he:‖P g a z‖=Real.exp (∑'i,Real.log ‖factor g (a i*z)‖):=by
    unfold P
    rw [hm.norm_tprod,←Real.rexp_tsum_eq_tprod (fun i=>norm_pos_iff.mpr (hNo i)) hlogs]
  rw [he]
  apply Real.exp_le_exp.mpr
  apply le_trans _ hlow
  unfold D
  nlinarith [mul_le_mul_of_nonneg_left hLog (show 0≤(2:ℝ)^q*R^q*A by positivity)]
#print axioms source_circle
end
end LeeYangHadamardCircle