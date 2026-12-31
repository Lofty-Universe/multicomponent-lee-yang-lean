import LeeYangBoundedPGrowth
open MeasureTheory Set
namespace LeeYangBoundedPMGF
open LeeYangShellFreeFunction LeeYangBoundedPSeries
noncomputable section
def mgf(μ:Measure ℝ)(t:ℂ):ℂ:=∫x:ℝ,Complex.exp (t*(x:ℂ))∂μ
theorem source_H_neg_square(t:ℂ)(x:ℝ):H (-t^2) x=Complex.cosh (t*(x:ℂ)):=by
 have he:root (-t^2)^2=(t*Complex.I)^2:=by rw [source_root,mul_pow,Complex.I_sq];ring
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
 · unfold H
   rw [h,mul_right_comm t,Complex.cos_mul_I]
 · unfold H
   rw [h,neg_mul,Complex.cos_neg,mul_right_comm t,Complex.cos_mul_I]
theorem source_exp_int(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ, |x|≤R)(t:ℂ):
 Integrable (fun x:ℝ=>Complex.exp (t*(x:ℂ))) μ:=by
 apply Integrable.of_bound (by fun_prop) (Real.exp (‖t‖*R))
 filter_upwards [hB] with x hx
 rw [Complex.norm_exp]
 apply Real.exp_le_exp.mpr
 calc
   _ ≤ ‖t*(x:ℂ)‖:=Complex.re_le_norm _
   _ = ‖t‖*|x|:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   _ ≤ _:=mul_le_mul_of_nonneg_left hx (norm_nonneg _)
theorem source_mgf (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(hS:μ.map (fun x=>-x)=μ)(t:ℂ):
 mgf μ t=P μ (-t^2):=by
 have hN:mgf μ (-t)=mgf μ t:=by
   unfold mgf
   nth_rw 2 [←hS]
   rw [integral_map (by fun_prop) (by fun_prop)]
   apply integral_congr_ae
   exact ae_of_all _ (fun x=>by push_cast;ring_nf)
 unfold P
 simp_rw [source_H_neg_square]
 have he:(fun x:ℝ=>Complex.cosh (t*(x:ℂ)))=(fun x:ℝ=>(Complex.exp (t*(x:ℂ))+Complex.exp ((-t)*(x:ℂ)))/2):=by
   funext x
   rw [neg_mul,←Complex.two_cosh]
   ring
 rw [he,integral_div,integral_add (source_exp_int μ R hR hB t) (source_exp_int μ R hR hB (-t))]
 change mgf μ t=(mgf μ t+mgf μ (-t))/2
 rw [hN]
 ring
#print axioms source_mgf
end
end LeeYangBoundedPMGF
