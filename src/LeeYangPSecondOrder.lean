import LeeYangBoundedPSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Filter Finset
open scoped Topology Nat
namespace LeeYangPSecondOrder
open LeeYangBoundedPSeries
noncomputable section
set_option maxHeartbeats 1000000
def a (μ:Measure ℝ):ℝ:=(∫x:ℝ,x^2∂μ)/2
def b (μ:Measure ℝ):ℝ:=(∫x:ℝ,x^4∂μ)/24
def C (μ:Measure ℝ):ℝ:=∑' n:ℕ,‖coeff μ (n+3)‖
theorem source_a_nonneg (μ:Measure ℝ):0≤a μ:=by unfold a;exact div_nonneg (integral_nonneg (fun x=>sq_nonneg x)) (by norm_num)
theorem source_b_nonneg (μ:Measure ℝ):0≤b μ:=by
 unfold b
 have H:(0:ℝ→ℝ)≤fun x=>x^4:=by intro x;change 0≤x^4;positivity
 exact div_nonneg (integral_nonneg H) (by norm_num)
theorem source_C_nonneg (μ:Measure ℝ):0≤C μ:=tsum_nonneg (fun _=>norm_nonneg _)
theorem source_coeff012 (μ:Measure ℝ)[IsProbabilityMeasure μ]:
 coeff μ 0=1∧coeff μ 1=-(a μ:ℂ)∧coeff μ 2=(b μ:ℂ):=by
 refine ⟨?_,?_,?_⟩
 · simp [coeff]
 · unfold coeff a
   norm_num [←Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_div] <;> ring
 · unfold coeff b
   norm_num [←Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_div]
theorem source_norm_summable (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐx∂μ,|x|≤R):
 Summable (fun n=>‖coeff μ n‖):=by
 apply (source_bound_sum (R^2) (by positivity)).of_nonneg_of_le (fun _=>norm_nonneg _)
 intro n
 rw [←pow_mul]
 exact source_coeff_bound μ R hR hB n
theorem source_remainder (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐx∂μ,|x|≤R)(u:ℝ)(hu:0≤u)(hu1:u≤1):
 |(P μ (-(u:ℂ))).re-(1+a μ*u+b μ*u^2)|≤C μ*u^3:=by
 have H:=source_hasSum μ R hR hB (-(u:ℂ))
 have hC:=source_norm_summable μ R hR hB
 have hC3:Summable (fun n=>‖coeff μ (n+3)‖):=(summable_nat_add_iff 3).2 hC
 have h0:=source_coeff012 μ
 have hp:P μ (-(u:ℂ))=1+(a μ:ℂ)*u+(b μ:ℂ)*u^2+∑' n:ℕ,coeff μ (n+3)*(-(u:ℂ))^(n+3):=by
   rw [←H.tsum_eq,←H.summable.sum_add_tsum_nat_add 3]
   simp only [sum_range_succ,sum_range_zero,zero_add,h0.1,h0.2.1,h0.2.2,pow_zero,pow_one,mul_one]
   ring
 have htail:‖∑' n:ℕ,coeff μ (n+3)*(-(u:ℂ))^(n+3)‖≤C μ*u^3:=by
   have hS:Summable (fun n:ℕ=>‖coeff μ (n+3)*(-(u:ℂ))^(n+3)‖):=
     (summable_nat_add_iff 3).2 H.summable.norm
   apply (norm_tsum_le_tsum_norm hS).trans
   unfold C
   rw [←tsum_mul_right]
   apply hS.tsum_mono (hC3.mul_right _)
   intro n
   simp only [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
   rw [pow_add]
   have hpow:u^n≤1:=pow_le_one₀ hu hu1
   calc
     _ ≤ ‖coeff μ (n+3)‖*(1*u^3):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hu _)) (norm_nonneg _)
     _ = _:=by ring
 have he:((P μ (-(u:ℂ))).re-(1+a μ*u+b μ*u^2))=(∑'n:ℕ,coeff μ (n+3)*(-(u:ℂ))^(n+3)).re:=by
   rw [hp]
   simp [Complex.add_re,Complex.mul_re,pow_two]
 have Habs:=Complex.abs_re_le_norm (∑'n:ℕ,coeff μ (n+3)*(-(u:ℂ))^(n+3))
 rw [he]
 exact Habs.trans htail
#print axioms source_remainder
end
end LeeYangPSecondOrder
