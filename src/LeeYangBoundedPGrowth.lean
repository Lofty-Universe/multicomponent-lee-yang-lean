import LeeYangBoundedPSeries
open MeasureTheory Set
namespace LeeYangBoundedPGrowth
open LeeYangShellFreeFunction LeeYangBoundedPSeries
noncomputable section
theorem source_root_norm(z:ℂ):‖root z‖=Real.sqrt ‖z‖:=by
 have h:‖root z‖^2=‖z‖:=by rw [←norm_pow,source_root]
 rw [←h,Real.sqrt_sq (norm_nonneg _)]
theorem source_cos_growth(z:ℂ):‖Complex.cos z‖≤Real.exp ‖z‖:=by
 have h1:‖Complex.exp (z*Complex.I)‖≤Real.exp ‖z‖:=by
   rw [Complex.norm_exp]
   apply Real.exp_le_exp.mpr
   have H:=Complex.re_le_norm (z*Complex.I)
   simpa [norm_mul,Complex.norm_I] using H
 have h2:‖Complex.exp (-z*Complex.I)‖≤Real.exp ‖z‖:=by
   rw [Complex.norm_exp]
   apply Real.exp_le_exp.mpr
   have H:=Complex.re_le_norm (-z*Complex.I)
   simpa [norm_mul,Complex.norm_I] using H
 calc
   ‖Complex.cos z‖=‖Complex.exp (z*Complex.I)+Complex.exp (-z*Complex.I)‖/2:=by
     have H:=congrArg norm (Complex.two_cos (x:=z))
     rw [norm_mul] at H
     norm_num at H
     rw [←neg_mul] at H
     linarith
   _ ≤ _:=by linarith [norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I))]
theorem source_growth (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(z:ℂ):
 ‖P μ z‖≤Real.exp (R*Real.sqrt ‖z‖):=by
 apply (norm_integral_le_integral_norm _).trans
 rw [←show (∫_:ℝ,Real.exp (R*Real.sqrt ‖z‖)∂μ)=Real.exp (R*Real.sqrt ‖z‖) by simp]
 apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const _)
 filter_upwards [hB] with x hx
 unfold H
 apply (source_cos_growth _).trans
 apply Real.exp_le_exp.mpr
 rw [norm_mul,source_root_norm,Complex.norm_real,Real.norm_eq_abs,mul_comm]
 exact mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)
theorem source_P_zero (μ:Measure ℝ)[IsProbabilityMeasure μ]:P μ 0=1:=by
 have h:root 0=0:=by have H:=source_root 0;exact eq_zero_of_pow_eq_zero H
 simp [P,H,h]
#print axioms source_growth
#print axioms source_P_zero
end
end LeeYangBoundedPGrowth
