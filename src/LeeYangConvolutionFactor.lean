import LeeYangConvolutionLaw
open MeasureTheory Finset
namespace LeeYangConvolutionFactor
open LeeYangConvolutionAlgebra LeeYangConvolutionSigns LeeYangConvolutionMoment LeeYangConvolutionLaw
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_factors (m : V→ℕ) (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)]
    (β : ℝ) (hβ : 0≤β) (hSym : ∀ v,MeasurePreserving (fun x : Fin n→ℝ=>-x) (μ v) (μ v))
    (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,(x a)^2)) (nu m μ i)) :
    ∀ v, Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (μ v) := by
  have hi := (source_moment m (Measure.pi μ) β hβ (source_sign_preserving m μ hSym) (source_mom m μ β hMom)).2.2
  intro v
  let g := fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)
  have hg : Continuous g := by unfold g; fun_prop
  have hm : MeasurePreserving (Function.eval v) (Measure.pi μ) (μ v) := measurePreserving_eval μ v
  apply (hm.integrable_comp hg.aestronglyMeasurable).mp
  apply hi.mono' (hg.comp (continuous_apply v)).aestronglyMeasurable
  exact ae_of_all _ (fun y=>by
    change ‖g (y v)‖ ≤ _
    unfold g
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hβ
    unfold allSq
    exact single_le_sum (fun i _=>sum_nonneg (fun a _=>sq_nonneg _)) (mem_univ v))
#print axioms source_factors
end
end LeeYangConvolutionFactor
