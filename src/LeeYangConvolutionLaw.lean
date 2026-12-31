import LeeYangConvolutionMoment
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Finset Set
namespace LeeYangConvolutionLaw
open LeeYangConvolutionAlgebra LeeYangConvolutionMoment
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
abbrev Grouped (m : V → ℕ) := ∀ i:V, Fin (m i)→Fin n→ℝ
def flatten (m : V → ℕ) (z : Grouped (n:=n) m) : Y (n:=n) m := fun a=>z a.1 a.2
def siteLaw (m : V → ℕ) (μ : Clone m → Measure (Fin n→ℝ)) (i : V) :=
  Measure.pi (fun k : Fin (m i) => μ ⟨i,k⟩)
def addSite (m : V → ℕ) (i : V) (z : Fin (m i)→Fin n→ℝ) (a : Fin n) := ∑ k, z k a
def nu (m : V → ℕ) (μ : Clone m → Measure (Fin n→ℝ)) (i : V) := Measure.map (addSite m i) (siteLaw m μ i)
theorem source_flatten (m : V → ℕ) (μ : Clone m → Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (flatten (n:=n) m) (Measure.pi (siteLaw m μ)) (Measure.pi μ) := by
  haveI (i : V) : IsProbabilityMeasure (siteLaw m μ i) := by unfold siteLaw;infer_instance
  refine ⟨by unfold flatten; fun_prop,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by unfold flatten; fun_prop) (MeasurableSet.univ_pi hs)]
  have he : flatten (n:=n) m ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i : V => Set.univ.pi (fun k : Fin (m i) => s ⟨i,k⟩)) := by
    ext y
    simp [flatten,Sigma.forall]
  rw [he,Measure.pi_pi]
  simp_rw [siteLaw,Measure.pi_pi,Fintype.prod_sigma]
theorem source_collapse (m : V → ℕ) (μ : Clone m → Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)] :
    Measure.map (collapse m : Y (n:=n) m → V→Fin n→ℝ) (Measure.pi μ) = Measure.pi (nu m μ) := by
  haveI (i : V) : IsProbabilityMeasure (siteLaw m μ i) := by unfold siteLaw;infer_instance
  haveI (i : V) : IsProbabilityMeasure (Measure.map (addSite (n:=n) m i) (siteLaw m μ i)) := Measure.isProbabilityMeasure_map (show Measurable (addSite (n:=n) m i) by unfold addSite;fun_prop).aemeasurable
  rw [←(source_flatten m μ).map_eq,Measure.map_map (by unfold collapse;fun_prop) (by unfold flatten;fun_prop)]
  change Measure.map (fun z : Grouped (n:=n) m => fun i=>addSite m i (z i)) (Measure.pi (siteLaw m μ)) = _
  unfold nu
  apply Measure.pi_map_pi
  intro i
  exact (show Measurable (addSite (n:=n) m i) by unfold addSite;fun_prop).aemeasurable
theorem source_mom (m : V → ℕ) (μ : Clone m → Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)]
    (β : ℝ) (hMom : ∀ i, Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,(x a)^2)) (nu m μ i)) :
    Integrable (fun y : Y (n:=n) m => Real.exp (β*∑ i:V,∑ a:Fin n,(collapse m y i a)^2)) (Measure.pi μ) := by
  haveI (i : V) : IsProbabilityMeasure (siteLaw m μ i) := by unfold siteLaw;infer_instance
  haveI (i : V) : IsProbabilityMeasure (nu m μ i) := by
    unfold nu
    exact Measure.isProbabilityMeasure_map (show Measurable (addSite (n:=n) m i) by unfold addSite;fun_prop).aemeasurable
  have hMP : MeasurePreserving (collapse m : Y (n:=n) m → V→Fin n→ℝ) (Measure.pi μ) (Measure.pi (nu m μ)) := ⟨by unfold collapse;fun_prop,source_collapse m μ⟩
  have hI := Integrable.fintype_prod (μ := nu m μ) hMom
  have he (x : V → Fin n→ℝ) : Real.exp (β*∑ i:V,∑ a:Fin n,(x i a)^2) = ∏ i,Real.exp (β*∑ a:Fin n,(x i a)^2) := by rw [mul_sum,Real.exp_sum]
  simp_rw [←he] at hI
  exact hMP.integrable_comp_of_integrable hI
#print axioms source_flatten
#print axioms source_collapse
#print axioms source_mom
end
end LeeYangConvolutionLaw
