import LeeYangWeightGrowth
import LeeYangBridge
open MeasureTheory Finset
namespace LeeYangWeightTransform
open LeeYangWeightGrowth LeeYangBridge
noncomputable section
variable {n : ℕ}
def full (c : ℝ) (h : Fin n→ℂ) (x : Fin n→ℝ) : ℂ := Complex.exp ((∑ a,h a*(x a:ℂ))-(c*sqNorm x:ℝ))
def phi (μ : Measure (Fin n→ℝ)) (c : ℝ) (h : Fin n→ℂ) : ℂ := ∫x, full c h x ∂μ
def hSize (h : Fin n→ℂ) : ℝ := ∑ a,(h a).re^2
theorem source_full_norm (c δ : ℝ) (hc : 0≤c) (hδ : 0<δ) (h : Fin n→ℂ) (x : Fin n→ℝ) :
    ‖full c h x‖≤Real.exp (hSize h/(4*δ))*Real.exp (δ*sqNorm x) := by
  unfold full
  rw [Complex.norm_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hn : 0≤sqNorm x := sum_nonneg (fun a _=>sq_nonneg _)
  have hh : 0≤hSize h := sum_nonneg (fun a _=>sq_nonneg _)
  have hlin := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin n)) (fun a=>(h a).re) x
  change (∑ a,(h a).re*x a) ≤ Real.sqrt (hSize h)*Real.sqrt (sqNorm x) at hlin
  have hy := source_scalar_bound δ (Real.sqrt (hSize h)) (Real.sqrt (sqNorm x)) hδ
  rw [Real.sq_sqrt hn,Real.sq_sqrt hh] at hy
  linarith [mul_nonneg hc hn]
theorem source_full_integrable (μ : Measure (Fin n→ℝ)) (c δ : ℝ) (hc : 0≤c) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (h : Fin n→ℂ) :
    Integrable (full c h) μ :=
  (hMom.const_mul (Real.exp (hSize h/(4*δ)))).mono'
    (show Continuous (full c h) by unfold full sqNorm;fun_prop).aestronglyMeasurable (ae_of_all _ (source_full_norm c δ hc hδ h))
theorem source_axis_eq (μ : Measure (Fin n→ℝ)) (a0 : Fin n) (c : ℝ) (t : ℂ) :
    phi μ c (fun a=>if a=a0 then t else 0) = transform μ a0 c t := by
  unfold phi transform
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    unfold full axis
    congr 1
    rw [sum_eq_single a0]
    · simp
    · intro a ha hne; simp [hne]
    · simp)
#print axioms source_full_norm
#print axioms source_full_integrable
#print axioms source_axis_eq
end
end LeeYangWeightTransform
