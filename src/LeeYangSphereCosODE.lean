import LeeYangSphereSliceMoments
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
open MeasureTheory Set Filter
open scoped Topology
namespace LeeYangSphereCosODE
noncomputable section
set_option maxHeartbeats 1000000
def J (k:ℕ)(t:ℝ):ℝ:=∫x in (-1:ℝ)..1,Real.cos (t*x)*(1-x^2)^k
def J1 (k:ℕ)(t:ℝ):ℝ:=∫x in (-1:ℝ)..1,-Real.sin (t*x)*x*(1-x^2)^k
def J2 (k:ℕ)(t:ℝ):ℝ:=∫x in (-1:ℝ)..1,-Real.cos (t*x)*x^2*(1-x^2)^k
theorem source_deriv (k:ℕ)(t:ℝ):HasDerivAt (J k) (J1 k t) t:=by
 unfold J J1
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=(-1:ℝ)) (b:=1) (F:=fun t x:ℝ=>Real.cos (t*x)*(1-x^2)^k) (F':=fun t x:ℝ=>-Real.sin (t*x)*x*(1-x^2)^k) (x₀:=t) (s:=univ) (bound:=fun x:ℝ=>|x| * |1-x^2|^k) (by simp) ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Filter.Eventually.of_forall (fun x=>by fun_prop)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · fun_prop
 · filter_upwards with x hx y hy
   rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_pow]
   have h:=Real.abs_sin_le_one (y*x)
   nlinarith [mul_nonneg (abs_nonneg x) (pow_nonneg (abs_nonneg (1-x^2)) k),mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤|x| * |1-x^2|^k)]
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · filter_upwards with x hx y hy
   convert! (((Real.hasDerivAt_cos (y*x)).comp y ((hasDerivAt_id y).mul_const x)).mul_const ((1-x^2)^k)) using 1
   all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)
theorem source_deriv2 (k:ℕ)(t:ℝ):HasDerivAt (J1 k) (J2 k t) t:=by
 unfold J1 J2
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=(-1:ℝ)) (b:=1) (F:=fun t x:ℝ=>-Real.sin (t*x)*x*(1-x^2)^k) (F':=fun t x:ℝ=>-Real.cos (t*x)*x^2*(1-x^2)^k) (x₀:=t) (s:=univ) (bound:=fun x:ℝ=>|x|^2 * |1-x^2|^k) (by simp) ?_ ?_ ?_ ?_ ?_ ?_).2
 · exact Filter.Eventually.of_forall (fun x=>by fun_prop)
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · fun_prop
 · filter_upwards with x hx y hy
   rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_pow,abs_pow]
   have h:=Real.abs_cos_le_one (y*x)
   nlinarith [mul_nonneg (sq_nonneg |x|) (pow_nonneg (abs_nonneg (1-x^2)) k),mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤|x|^2 * |1-x^2|^k)]
 · exact Continuous.intervalIntegrable (by fun_prop) _ _
 · filter_upwards with x hx y hy
   convert! (((((Real.hasDerivAt_sin (y*x)).comp y ((hasDerivAt_id y).mul_const x)).neg).mul_const x).mul_const ((1-x^2)^k)) using 1
   all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)
theorem source_eq (k:ℕ)(t:ℝ):t*(J k t+J2 k t)+2*((k:ℝ)+1)*J1 k t=0:=by
 let f:=fun x:ℝ=>Real.sin (t*x)*(1-x^2)^(k+1)
 let df:=fun x:ℝ=>t*Real.cos (t*x)*(1-x^2)^(k+1)-2*((k:ℝ)+1)*x*Real.sin (t*x)*(1-x^2)^k
 have hD:∀x,HasDerivAt f (df x) x:=by
   intro x
   have h0:HasDerivAt (fun x:ℝ=>1-x^2) (-2*x) x:=by
     convert! (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2) using 1
     all_goals first | rfl | (norm_num [id_eq] <;> ring <;> simp)
   convert! (((Real.hasDerivAt_sin (t*x)).comp x ((hasDerivAt_id x).const_mul t)).mul (h0.pow (k+1))) using 1
   all_goals first | rfl | (funext y; rfl) | (unfold df; simp [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ];ring)
 have hI:IntervalIntegrable df volume (-1) 1:=Continuous.intervalIntegrable (by unfold df;fun_prop) _ _
 have he:∫x in (-1:ℝ)..1,df x=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>hD x) hI]
   simp [f,zero_pow (show k+1≠0 by omega)]
 have hEq:df=(fun x=>t*(Real.cos (t*x)*(1-x^2)^k + -Real.cos (t*x)*x^2*(1-x^2)^k)+2*((k:ℝ)+1)*(-Real.sin (t*x)*x*(1-x^2)^k)):=by funext x;unfold df;rw [pow_succ];ring
 rw [hEq,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
     intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at he
 exact he
#print axioms source_eq
#print axioms source_deriv
#print axioms source_deriv2
end
end LeeYangSphereCosODE
