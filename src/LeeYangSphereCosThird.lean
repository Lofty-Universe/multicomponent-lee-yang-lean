import LeeYangSphereCosODE
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
open MeasureTheory Set Filter
open scoped Topology
namespace LeeYangSphereCosThird
open LeeYangSphereCosODE
noncomputable section
def J3 (k:ℕ)(t:ℝ):ℝ:=∫x in (-1:ℝ)..1,Real.sin (t*x)*x^3*(1-x^2)^k
theorem source_deriv3 (k:ℕ)(t:ℝ):HasDerivAt (J2 k) (J3 k t) t:=by
 unfold J2 J3
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=(-1:ℝ)) (b:=1) (F:=fun t x:ℝ=>-Real.cos (t*x)*x^2*(1-x^2)^k) (F':=fun t x:ℝ=>Real.sin (t*x)*x^3*(1-x^2)^k) (x₀:=t) (s:=univ) (bound:=fun x:ℝ=>|x|^3 * |1-x^2|^k) (by simp) ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Filter.Eventually.of_forall (fun x=>by fun_prop)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · fun_prop
 · filter_upwards with x hx y hy
   rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow]
   have h:=Real.abs_sin_le_one (y*x)
   nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (pow_nonneg (abs_nonneg (1-x^2)) k),mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤|x|^3 * |1-x^2|^k)]
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · filter_upwards with x hx y hy
   convert! (((((Real.hasDerivAt_cos (y*x)).comp y ((hasDerivAt_id y).mul_const x)).neg).mul_const (x^2)).mul_const ((1-x^2)^k)) using 1
   all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)

#print axioms source_deriv3
end
end LeeYangSphereCosThird
