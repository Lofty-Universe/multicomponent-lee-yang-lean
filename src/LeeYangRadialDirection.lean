import LeeYangWeightTransform
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace LeeYangRadialDirection
open LeeYangWeightGrowth LeeYangWeightTransform
noncomputable section
variable {n : ℕ}
abbrev E (n:ℕ) := EuclideanSpace ℝ (Fin n)
def radial (μ : Measure (Fin n→ℝ)) : Prop :=
  ∀ L : E n ≃ₗᵢ[ℝ] E n, MeasurePreserving (fun x : Fin n→ℝ=>WithLp.ofLp (L (WithLp.toLp 2 x))) μ μ
def size (w : Fin n→ℝ) : ℝ := ‖(WithLp.toLp 2 w : E n)‖
theorem source_sqNorm (x : Fin n→ℝ) : sqNorm x = ‖(WithLp.toLp 2 x : E n)‖^2 := by
  unfold sqNorm
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
theorem source_even (μ : Measure (Fin n→ℝ)) (hRad : radial μ) : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ := by
  have h := hRad (LinearIsometryEquiv.neg ℝ : E n ≃ₗᵢ[ℝ] E n)
  exact h
theorem source_real_axis (μ : Measure (Fin n→ℝ)) (hRad : radial μ) (a0 : Fin n) (c : ℝ) (w : Fin n→ℝ) :
    phi μ c (fun a=>(w a:ℂ)) = transform μ a0 c (size w:ℂ) := by
  let v : E n := EuclideanSpace.single a0 (size w)
  let z : E n := WithLp.toLp 2 w
  have hnorm : ‖v‖=‖z‖ := by simp [v,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),size,z]
  let L : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ (v-z))ᗮ.reflection
  have hL : L v=z := Submodule.reflection_sub hnorm
  have hMP := hRad L
  unfold phi transform
  conv_lhs=>rw [←hMP.map_eq,integral_map hMP.measurable.aemeasurable (show Continuous (full c (fun a=>(w a:ℂ))) by unfold full sqNorm;fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    unfold full axis
    dsimp only
    congr 1
    have hInner := L.inner_map_map v (WithLp.toLp 2 x : E n)
    rw [hL] at hInner
    have h1 : (∑ a:Fin n,w a*(WithLp.ofLp (L (WithLp.toLp 2 x)) a))=size w*x a0 := by
      rw [EuclideanSpace.inner_single_left] at hInner
      simpa [z,v,PiLp.inner_apply,Real.inner_apply,mul_comm] using hInner
    have h2 : sqNorm (WithLp.ofLp (L (WithLp.toLp 2 x)))=sqNorm x := by rw [source_sqNorm,source_sqNorm,L.norm_map]
    rw [h2]
    simp_rw [←Complex.ofReal_mul]
    rw [←Complex.ofReal_sum,h1])
#print axioms source_even
#print axioms source_real_axis
end
end LeeYangRadialDirection
