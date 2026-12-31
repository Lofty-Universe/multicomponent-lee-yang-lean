import LeeYangShellFreeFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.OfScalars
open MeasureTheory Set Filter
open scoped Topology Nat ENNReal
namespace LeeYangBoundedPSeries
open LeeYangShellFreeFunction
noncomputable section
set_option maxHeartbeats 1000000
def P (μ:Measure ℝ)(z:ℂ):ℂ:=∫x:ℝ,H z x∂μ
def coeff (μ:Measure ℝ)(n:ℕ):ℂ:=(-1)^n*(∫x:ℝ,(x:ℂ)^(2*n)∂μ)/(↑(2*n)!:ℂ)
def term (z:ℂ)(n:ℕ)(x:ℝ):ℂ:=(-1)^n*(x:ℂ)^(2*n)*z^n/(↑(2*n)!:ℂ)
theorem source_term (z:ℂ)(n:ℕ)(x:ℝ):‖term z n x‖=|x|^(2*n)*‖z‖^n/(↑(2*n)!:ℝ):=by
 unfold term
 simp [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
theorem source_term_bound (z:ℂ)(n:ℕ)(R x:ℝ)(hx:|x|≤R):‖term z n x‖≤(R^2*‖z‖)^n/(↑(2*n)!:ℝ):=by
 rw [source_term,mul_pow,←pow_mul]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (pow_nonneg (norm_nonneg _) _)
theorem source_bound_sum (a:ℝ)(ha:0≤a):Summable (fun n:ℕ=>a^n/(↑(2*n)!:ℝ)):=by
 apply (Real.summable_pow_div_factorial a).of_nonneg_of_le (fun n=>by positivity)
 intro n
 apply div_le_div_of_nonneg_left (by positivity) (by positivity)
 exact_mod_cast Nat.factorial_le (by omega:n≤2*n)
theorem source_hasSum(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(z:ℂ):
 HasSum (fun n=>coeff μ n*z^n) (P μ z):=by
 have H:=hasSum_integral_of_dominated_convergence (μ:=μ) (F:=fun n x=>term z n x) (f:=H z)
    (fun n _=>(R^2*‖z‖)^n/(↑(2*n)!:ℝ)) (fun n=>by unfold term;fun_prop) (fun n=>hB.mono (fun x hx=>source_term_bound z n R x hx))
    (ae_of_all _ (fun _=>source_bound_sum (R^2*‖z‖) (by positivity))) (integrable_const _) ?_
 · have he:(fun n=>∫x,term z n x∂μ)=(fun n=>coeff μ n*z^n):=by
     funext n
     unfold term coeff
     simp only [div_eq_mul_inv]
     rw [integral_mul_const,integral_mul_const,integral_const_mul]
     ring
   rw [he] at H
   exact H
 · exact ae_of_all _ (fun x=>by
     have Hc:=Complex.hasSum_cos (root z*(x:ℂ))
     convert! Hc using 1
     all_goals first | rfl | (funext n; unfold term; rw [mul_pow,pow_mul (root z) 2 n,source_root];ring))
theorem source_coeff_bound(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(n:ℕ):
 ‖coeff μ n‖≤R^(2*n)/(↑(2*n)!:ℝ):=by
 unfold coeff
 simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply (norm_integral_le_integral_norm _).trans
 rw [←show (∫_:ℝ,R^(2*n)∂μ)=R^(2*n) by simp]
 apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const _)
 filter_upwards [hB] with x hx
 rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
 exact pow_le_pow_left₀ (abs_nonneg x) hx _
theorem source_entire(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R):
 AnalyticOnNhd ℂ (P μ) univ:=by
 let p:=FormalMultilinearSeries.ofScalars ℂ (coeff μ)
 have hr:p.radius=∞:=by
   apply p.radius_eq_top_of_summable_norm
   intro r
   unfold p
   simp only [FormalMultilinearSeries.ofScalars_norm]
   apply (source_bound_sum (R^2*(r:ℝ)) (by positivity)).of_nonneg_of_le (fun n=>by positivity)
   intro n
   have hc:=source_coeff_bound μ R hR hB n
   calc
     _ ≤ R^(2*n)/(↑(2*n)!:ℝ)*(r:ℝ)^n:=mul_le_mul_of_nonneg_right hc (by positivity)
     _ = _:=by rw [mul_pow,←pow_mul];ring
 have he:p.sum=P μ:=by
   funext z
   unfold p
   rw [←FormalMultilinearSeries.ofScalarsSum,FormalMultilinearSeries.ofScalars_sum_eq]
   exact (source_hasSum μ R hR hB z).tsum_eq
 rw [←he]
 have h:=p.hasFPowerSeriesOnBall (by rw [hr];simp)
 simpa [hr] using h.analyticOnNhd
#print axioms source_hasSum
#print axioms source_coeff_bound
#print axioms source_entire
end
end LeeYangBoundedPSeries
