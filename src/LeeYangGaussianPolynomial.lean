import LeeYangGaussianMoments
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianPolynomial
open LeeYangGaussianMoments
noncomputable section
theorem source_integrable_pow (a c:ℂ)(n:ℕ):
    Integrable (fun x:ℝ=>a*(c*(x:ℂ))^n) (gaussianReal 0 1):=by
  have hh:=memLp_id_gaussianReal' (μ:=0) (v:=1) (n:ENNReal) (by simp)
  have hm:Integrable (fun x:ℝ=>|x|^n) (gaussianReal 0 1):=by simpa [Real.norm_eq_abs] using hh.integrable_norm_pow'
  have hpow:Integrable (fun x:ℝ=>x^n) (gaussianReal 0 1):=hm.mono' (by fun_prop) (ae_of_all _ fun x=>by simp [Real.norm_eq_abs,abs_pow])
  have hc:=hpow.ofReal.const_mul (a*c^n)
  apply hc.congr
  filter_upwards with x
  push_cast
  rw [mul_pow]
  exact mul_assoc _ _ _
theorem source_integral_pow (a c:ℂ)(n:ℕ):
    (∫x:ℝ,a*(c*(x:ℂ))^n ∂gaussianReal 0 1)=a*c^n*(moment n:ℂ):=by
  simp_rw [mul_pow,←mul_assoc,←Complex.ofReal_pow]
  rw [integral_const_mul,integral_complex_ofReal]
  rfl
theorem source_pairs {A:Type}[AddCommMonoid A](f:ℕ→A)(q:ℕ):
    (∑i∈range (2*q),f i)=∑j∈range q,(f (2*j)+f (2*j+1)):=by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [show 2*(q+1)=2*q+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]
theorem source_integral (p:Polynomial ℂ)(c:ℂ)(q:ℕ)(h:p.natDegree<2*(q+1)):
    (∫x:ℝ,p.eval (c*(x:ℂ)) ∂gaussianReal 0 1)=
      ∑j∈range (q+1),(c^2/2)^j/(j.factorial:ℂ)*((Polynomial.derivative^[2*j]) p).eval 0:=by
  simp_rw [Polynomial.eval_eq_sum_range' h]
  rw [integral_finsetSum _ (fun i _=>source_integrable_pow _ _ _)]
  simp_rw [source_integral_pow]
  rw [source_pairs]
  apply Finset.sum_congr rfl
  intro j hj
  rw [source_odd,Complex.ofReal_zero,mul_zero,add_zero,source_even,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  push_cast
  rw [div_pow,←pow_mul]
  push_cast
  field_simp <;> ring
#print axioms source_integrable_pow
#print axioms source_integral_pow
#print axioms source_integral
end
end LeeYangGaussianPolynomial
