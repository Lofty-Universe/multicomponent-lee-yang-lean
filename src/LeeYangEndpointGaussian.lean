import LeeYangGaussianMGF
import LeeYangWeightTransform
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace LeeYangEndpointGaussian
open LeeYangGaussianMGF LeeYangWeightGrowth
noncomputable section
theorem source_gauss_sq_iff (s:ℝ):
    Integrable (fun x:ℝ=>Real.exp (s*x^2)) (gaussianReal 0 1) ↔ s<1/2 := by
  rw [gaussianReal_of_var_ne_zero 0 (show (1:NNReal)≠0 by norm_num)]
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun x=>by unfold gaussianPDF; simp))]
  have he:(fun x:ℝ=>Real.exp (s*x^2)*(gaussianPDF 0 1 x).toReal)=
      fun x=>(Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2-s)*x^2) := by
    funext x
    unfold gaussianPDF gaussianPDFReal
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  rw [he]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)),integrable_exp_neg_mul_sq_iff]
  constructor <;> intro H <;> linarith

theorem source_gauss_pi_sq {n:ℕ}(s:ℝ)(hs:s<1/2):
    Integrable (fun g:Fin n→ℝ=>Real.exp (s*sqNorm g)) standard := by
  unfold standard sqNorm
  simp_rw [mul_sum,Real.exp_sum]
  exact Integrable.fintype_prod (fun i:Fin n=> (source_gauss_sq_iff s).mpr hs)

theorem source_pos_integrable_iff {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ)
    (hf:Measurable f)(hp:∀x,0≤f x):Integrable f μ ↔ (∫⁻x,ENNReal.ofReal (f x) ∂μ)<∞ := by
  rw [Integrable,hasFiniteIntegral_iff_norm]
  simp [hf.aestronglyMeasurable,Real.norm_eq_abs,abs_of_nonneg,hp]

theorem source_scalar_mgf (s:ℝ):
    (∫⁻g:ℝ,ENNReal.ofReal (Real.exp (s*g)) ∂gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (s^2/2)) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s) (ae_of_all _ (fun _=>by positivity))]
  congr 1
  change mgf id (gaussianReal 0 1) s = _
  rw [mgf_gaussianReal (μ:=0) (v:=1) (by simp)]
  norm_num

theorem source_pi_mgf {n:ℕ}(x:Fin n→ℝ)(t:ℝ):
    (∫⁻g:Fin n→ℝ,ENNReal.ofReal (Real.exp (∑i,(t*x i)*g i)) ∂standard) =
      ENNReal.ofReal (Real.exp (t^2/2*sqNorm x)) := by
  have hi:Integrable (fun g:Fin n→ℝ=>Real.exp (∑i,(t*x i)*g i)) standard := by
    unfold standard
    simp_rw [Real.exp_sum]
    exact Integrable.fintype_prod (fun i:Fin n=>integrable_exp_mul_gaussianReal (t*x i))
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _=>by positivity))]
  congr 1
  have he : (∫ g:Fin n→ℝ,Real.exp (∑i,(t*x i)*g i) ∂standard) = mgf (fun g:Fin n→ℝ=>∑i,(t*x i)*g i) standard 1 := by unfold mgf; simp
  rw [he]
  rw [source_mgf]
  congr 1
  simp [sqNorm,mul_pow,←mul_sum]
  ring

theorem source_axis_swap {n:ℕ}(μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](a:Fin n)(β:ℝ)(hβ:0≤β):
    (∫⁻g:ℝ,∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (Real.sqrt (2*β)*g*x a)) ∂μ ∂gaussianReal 0 1) =
      ∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (β*(x a)^2)) ∂μ := by
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry (fun (g:ℝ)(x:Fin n→ℝ)=>ENNReal.ofReal (Real.exp (Real.sqrt (2*β)*g*x a)))) _ by fun_prop)]
  apply lintegral_congr
  intro x
  simp_rw [show ∀g:ℝ,Real.sqrt (2*β)*g*x a=(Real.sqrt (2*β)*x a)*g from fun g=>by ring]
  rw [source_scalar_mgf]
  congr 2
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem source_pi_swap {n:ℕ}(μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](β:ℝ)(hβ:0≤β):
    (∫⁻g:Fin n→ℝ,∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (∑i,Real.sqrt (2*β)*g i*x i)) ∂μ ∂standard) =
      ∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂μ := by
  letI := source_prob (I:=Fin n)
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry (fun (g x:Fin n→ℝ)=>ENNReal.ofReal (Real.exp (∑i,Real.sqrt (2*β)*g i*x i)))) _ by fun_prop)]
  apply lintegral_congr
  intro x
  simp_rw [show ∀g:Fin n→ℝ, ∀i:Fin n,Real.sqrt (2*β)*g i*x i=(Real.sqrt (2*β)*x i)*g i from fun g i=>by ring]
  rw [source_pi_mgf]
  congr 2
  rw [Real.sq_sqrt (by positivity)]
  ring
#print axioms source_gauss_sq_iff
#print axioms source_gauss_pi_sq
#print axioms source_axis_swap
#print axioms source_pi_swap
end
end LeeYangEndpointGaussian
