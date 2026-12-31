import LeeYangConvolutionLaw
import LeeYangWeightGrowth
import LeeYangRadialDirection
open MeasureTheory Finset ENNReal Set
namespace LeeYangNormalize
open LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangWeightGrowth LeeYangRadialDirection
noncomputable section
variable {I : Type*} [Fintype I] {X : Type*} [MeasurableSpace X]
def pnorm (μ : Measure X) : Measure X := (μ Set.univ)⁻¹ • μ
theorem source_pnorm (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≠0) : IsProbabilityMeasure (pnorm μ) := by
  constructor
  unfold pnorm
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
  · exact fun h=>hμ (Measure.measure_univ_eq_zero.mp h)
  · exact measure_ne_top _ _
theorem source_scale_finite (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≠0) :
    (μ Set.univ)⁻¹ ≠ 0 ∧ (μ Set.univ)⁻¹ ≠ ∞ :=
  ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),ENNReal.inv_ne_top.mpr (fun h=>hμ (Measure.measure_univ_eq_zero.mp h))⟩
theorem source_preserve (μ : Measure X) (f : X→X) (hf : MeasurePreserving f μ μ) :
    MeasurePreserving f (pnorm μ) (pnorm μ) := by
  refine ⟨hf.measurable,?_⟩
  unfold pnorm
  rw [Measure.map_smul,hf.map_eq]
theorem source_product_scale (μ : I→Measure X) [∀ i,IsFiniteMeasure (μ i)] (s : I→ℝ≥0∞) (hs : ∀ i,s i≠∞) :
    Measure.pi (fun i=>s i•μ i) = (∏ i,s i)•Measure.pi μ := by
  haveI (i : I) : IsFiniteMeasure (s i•μ i) := (μ i).smul_finite (hs i)
  apply Measure.pi_eq
  intro t ht
  rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,←prod_mul_distrib]
  simp [Measure.smul_apply,smul_eq_mul]
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_nu_scale (m : V→ℕ) (μ : Clone m→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (μ i)] (hμ : ∀ i,μ i≠0) (i : V) :
    nu m (fun a=>pnorm (μ a)) i = (∏ k:Fin (m i), (μ ⟨i,k⟩ Set.univ)⁻¹)•nu m μ i := by
  unfold nu siteLaw pnorm
  rw [source_product_scale (fun k:Fin (m i)=>μ ⟨i,k⟩) _ (fun k=>(source_scale_finite (μ ⟨i,k⟩) (hμ ⟨i,k⟩)).2),Measure.map_smul]
theorem source_norm_ly (μ : Measure (Fin n→ℝ)) [IsFiniteMeasure μ] (hμ:μ≠0) (a0 : Fin n) (c : ℝ)
    (hLY : ∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) : ∀ t:ℂ,t.re≠0→transform (pnorm μ) a0 c t≠0 := by
  intro t ht
  unfold transform pnorm
  rw [integral_smul_measure]
  exact smul_ne_zero (ENNReal.toReal_ne_zero.mpr (source_scale_finite μ hμ)) (hLY t ht)
theorem source_norm_radial (μ : Measure (Fin n→ℝ)) (hRad : radial μ) : radial (pnorm μ) := fun L=>source_preserve μ _ (hRad L)
#print axioms source_pnorm
#print axioms source_product_scale
#print axioms source_nu_scale
#print axioms source_norm_ly
end
end LeeYangNormalize
