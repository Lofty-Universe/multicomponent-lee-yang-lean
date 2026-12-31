import LeeYangAverageOriginal
import LeeYangSpinNoZero
open MeasureTheory Finset
namespace LeeYangAverageSource
open LeeYangAverageEntire LeeYangAverageDCT LeeYangAverageOriginal LeeYangGaussianSource LeeYangGaussianMGF LeeYangEdgeDirection
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_avg (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a, |J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (C α : V→ℝ) (b : V→ℕ→ℝ) (hC : ∀ i,0<C i) (hα : ∀ i,0≤α i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hreal : ∀ h : V→Fin n→ℝ, Integrable (fun G : Idx V n→ℝ => fR C α b (field A J G+h)) standard) :
    Differentiable ℂ (fun h : V→Fin n→ℂ => ∫ G:Idx V n→ℝ, fC C α b (addX h (field A J G)) ∂standard) ∧
      ∀ h∈D (V:=V) a0, (∫ G:Idx V n→ℝ,fC C α b (addX h (field A J G)) ∂standard) ≠ 0 := by
  apply source_avg_from_poly a0 A J hA hJ hFirst C α b hC hα hb hpos _ hreal
  intro m h hh
  exact LeeYangSpinNoZero.source_nozero a0 A J hA hJ hFirst _ _ (LeeYangApproxSpin.source_coeff_nonneg α b m hα hpos) _ (prod_pos (fun i _=>hC i)) _ hh
#print axioms source_avg
end
end LeeYangAverageSource
