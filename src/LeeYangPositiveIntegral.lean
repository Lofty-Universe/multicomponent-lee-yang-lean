import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set
namespace LeeYangPositiveIntegral
theorem source_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Integrable g μ) (hpos : ∀ x, 0 < g x) :
    0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hg]
  have he : Function.support g = univ := by
    ext x
    simp [Function.mem_support, (hpos x).ne']
  simp [he]
theorem source_nonzero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Integrable g μ) (hpos : ∀ x, 0 < g x) :
    (∫ x, (g x : ℂ) ∂μ) ≠ 0 := by
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (source_positive μ g hg hpos).ne'
#print axioms source_positive
#print axioms source_nonzero
end LeeYangPositiveIntegral

