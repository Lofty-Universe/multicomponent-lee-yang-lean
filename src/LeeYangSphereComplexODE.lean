import LeeYangBoundedPGrowth
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
open MeasureTheory Set Filter Metric
open scoped Topology
namespace LeeYangSphereComplexODE
open LeeYangBoundedPGrowth
noncomputable section
set_option maxHeartbeats 1000000
def J (k:ℕ)(w:ℂ):ℂ:=∫x in (-1:ℝ)..1,Complex.cos (w*(x:ℂ))*((1-(x:ℂ)^2)^k)
def J1 (k:ℕ)(w:ℂ):ℂ:=∫x in (-1:ℝ)..1,-Complex.sin (w*(x:ℂ))*(x:ℂ)*((1-(x:ℂ)^2)^k)
def J2 (k:ℕ)(w:ℂ):ℂ:=∫x in (-1:ℝ)..1,-Complex.cos (w*(x:ℂ))*(x:ℂ)^2*((1-(x:ℂ)^2)^k)
theorem source_sin_growth(w:ℂ):‖Complex.sin w‖≤Real.exp ‖w‖:=by
 -- Direct exponential bound avoids shift in radius.
 have h1:‖Complex.exp (w*Complex.I)‖≤Real.exp ‖w‖:=by
   rw [Complex.norm_exp];apply Real.exp_le_exp.mpr;simpa [norm_mul,Complex.norm_I] using Complex.re_le_norm (w*Complex.I)
 have h2:‖Complex.exp (-w*Complex.I)‖≤Real.exp ‖w‖:=by
   rw [Complex.norm_exp];apply Real.exp_le_exp.mpr;simpa [norm_mul,Complex.norm_I] using Complex.re_le_norm (-w*Complex.I)
 have hEq:‖Complex.sin w‖=‖Complex.exp (w*Complex.I)-Complex.exp (-w*Complex.I)‖/2:=by
   unfold Complex.sin
   rw [norm_div,norm_mul,Complex.norm_I]
   norm_num
   rw [←norm_neg,neg_sub]
 rw [hEq]
 linarith [norm_sub_le (Complex.exp (w*Complex.I)) (Complex.exp (-w*Complex.I))]
theorem source_deriv (k:ℕ)(w:ℂ):HasDerivAt (J k) (J1 k w) w:=by
 unfold J J1
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=(-1:ℝ)) (b:=1)
   (F:=fun t:ℂ=>fun x:ℝ=>Complex.cos (t*(x:ℂ))*(1-(x:ℂ)^2)^k)
   (F':=fun t:ℂ=>fun x:ℝ=>-Complex.sin (t*(x:ℂ))*(x:ℂ)*(1-(x:ℂ)^2)^k)
   (x₀:=w) (s:=ball w 1) (bound:=fun x:ℝ=>Real.exp ((‖w‖+1) * |x|) * |x|  * ‖(1-(x:ℂ)^2)^k‖)
   (ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Eventually.of_forall (fun _=>by fun_prop)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · fun_prop
 · filter_upwards with x hx t ht
   have hN:‖t‖≤‖w‖+1:=by
     have ht':‖t-w‖<1:=by simpa [mem_ball,dist_eq_norm] using ht
     have H:=norm_add_le (t-w) w
     rw [sub_add_cancel] at H
     linarith
   rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
   apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (abs_nonneg x)) (norm_nonneg _)
   apply (source_sin_growth _).trans
   apply Real.exp_le_exp.mpr
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · filter_upwards with x hx t ht
   convert! (((Complex.hasDerivAt_cos (t*(x:ℂ))).comp t ((hasDerivAt_id t).mul_const (x:ℂ))).mul_const ((1-(x:ℂ)^2)^k)) using 1
   all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)
theorem source_deriv2 (k:ℕ)(w:ℂ):HasDerivAt (J1 k) (J2 k w) w:=by
 unfold J1 J2
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=(-1:ℝ)) (b:=1)
   (F:=fun t:ℂ=>fun x:ℝ=>-Complex.sin (t*(x:ℂ))*(x:ℂ)*(1-(x:ℂ)^2)^k)
   (F':=fun t:ℂ=>fun x:ℝ=>-Complex.cos (t*(x:ℂ))*(x:ℂ)^2*(1-(x:ℂ)^2)^k)
   (x₀:=w) (s:=ball w 1) (bound:=fun x:ℝ=>Real.exp ((‖w‖+1) * |x|) * |x|^2  * ‖(1-(x:ℂ)^2)^k‖)
   (ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Eventually.of_forall (fun _=>by fun_prop)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · fun_prop
 · filter_upwards with x hx t ht
   have hN:‖t‖≤‖w‖+1:=by
     have ht':‖t-w‖<1:=by simpa [mem_ball,dist_eq_norm] using ht
     have H:=norm_add_le (t-w) w
     rw [sub_add_cancel] at H
     linarith
   rw [norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs]
   apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg |x|)) (norm_nonneg _)
   apply (source_cos_growth _).trans
   apply Real.exp_le_exp.mpr
   rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
   exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · filter_upwards with x hx t ht
   convert! (((((Complex.hasDerivAt_sin (t*(x:ℂ))).comp t ((hasDerivAt_id t).mul_const (x:ℂ))).neg).mul_const (x:ℂ)).mul_const ((1-(x:ℂ)^2)^k)) using 1
   all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)

#print axioms source_deriv
#print axioms source_deriv2
end
end LeeYangSphereComplexODE
