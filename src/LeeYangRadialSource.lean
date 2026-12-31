import LeeYangRadialOriginal
import LeeYangAverageSource
namespace LeeYangRadialSource
open MeasureTheory LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangConvolutionMoment LeeYangRadialOriginal LeeYangRadialEnergy LeeYangBridge LeeYangEntireApprox LeeYangGaussianSource LeeYangGaussianMGF
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_radial (m : V→ℕ) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)] (hEven : ∀ v,MeasurePreserving (fun x : Fin n→ℝ=>-x) (μ v) (μ v))
    (β : ℝ) (hβ : opnorm A/2<β) (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i))
    (C α : Clone m→ℝ) (b : Clone m→ℕ→ℝ) (hC : ∀ i,0<C i) (hα : ∀ i,0≤α i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPhi : ∀ i (z:Fin n→ℂ), Phi μ (liftA m A) i z = complexF (C i) (α i) (b i) (LeeYangSignMajorant.q z)) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V, partition (nu m μ) J h ≠ 0 := by
  apply source_radial_from_class m a0 A J hSym hA hJ hFirst μ hEven β hβ hMom C α b hC hα hb hpos hPhi
  exact LeeYangAverageSource.source_avg a0 (liftA m A) (liftJ m J) (fun a b=>hA a.1 b.1) (fun a b j=>hJ a.1 b.1 j) (fun a b=>hFirst a.1 b.1) C α b hC hα hb hpos
#print axioms source_radial
end
end LeeYangRadialSource
