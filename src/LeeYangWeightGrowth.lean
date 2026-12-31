import LeeYangGaussianWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Finset
namespace LeeYangWeightGrowth
noncomputable section
variable {n : ℕ}
def sqNorm (x : Fin n→ℝ) : ℝ := ∑ a,(x a)^2
def axis (a0 : Fin n) (c : ℝ) (t : ℂ) (x : Fin n→ℝ) : ℂ := Complex.exp (t*(x a0:ℂ)-(c*sqNorm x:ℝ))
def transform (μ : Measure (Fin n→ℝ)) (a0 : Fin n) (c : ℝ) (t : ℂ) : ℂ := ∫x,axis a0 c t x ∂μ
theorem source_scalar_bound (δ r s : ℝ) (hδ : 0<δ) :
    r*s ≤ δ*s^2+r^2/(4*δ) := by
  have hs := sq_nonneg (2*δ*s-r)
  apply le_of_sub_nonneg
  field_simp [hδ.ne']
  nlinarith
theorem source_axis_norm (a0 : Fin n) (c δ : ℝ) (hc : 0≤c) (hδ : 0<δ) (t : ℂ) (x : Fin n→ℝ) :
    ‖axis a0 c t x‖ ≤ Real.exp (‖t‖^2/(4*δ))*Real.exp (δ*sqNorm x) := by
  unfold axis
  rw [Complex.norm_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hn : 0≤sqNorm x := sum_nonneg (fun a _=>sq_nonneg _)
  have hx : (x a0)^2 ≤ sqNorm x := single_le_sum (fun a _=>sq_nonneg _) (mem_univ a0)
  have ht : t.re*x a0≤‖t‖ * |x a0| := by
    calc
      _≤|t.re*x a0| := le_abs_self _
      _=|t.re| * |x a0| := abs_mul _ _
      _≤_ := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm t) (abs_nonneg _)
  have hY := source_scalar_bound δ ‖t‖ |x a0| hδ
  rw [sq_abs] at hY
  nlinarith [mul_nonneg hc hn,mul_le_mul_of_nonneg_left hx hδ.le]
theorem source_axis_integrable (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hc : 0≤c) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (t : ℂ) :
    Integrable (axis a0 c t) μ :=
  (hMom.const_mul (Real.exp (‖t‖^2/(4*δ)))).mono'
    (show Continuous (axis a0 c t) by unfold axis sqNorm;fun_prop).aestronglyMeasurable
    (ae_of_all _ (source_axis_norm a0 c δ hc hδ t))
theorem source_growth (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hc : 0≤c) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (t : ℂ) :
    ‖transform μ a0 c t‖ ≤ Real.exp (‖t‖^2/(4*δ))*(∫x,Real.exp (δ*sqNorm x) ∂μ) := by
  unfold transform
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono (source_axis_integrable μ δ c hc hδ hMom a0 t).norm (hMom.const_mul _) (source_axis_norm a0 c δ hc hδ t)
#print axioms source_axis_integrable
#print axioms source_growth
end
end LeeYangWeightGrowth
