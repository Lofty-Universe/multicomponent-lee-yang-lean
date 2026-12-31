import LeeYangGeneralBridge
import LeeYangMainNew
open MeasureTheory
open scoped ENNReal
namespace LeeYangBridgeMainJoin
open LeeYangBridge LeeYangGaussianMGF LeeYangGaussianSource LeeYangGeneralBridge LeeYangGaussianWeight LeeYangEdge LeeYangMainNew
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The main theorem's exact positive extended-integral condition is the
hypothesis of the general bridge. -/
theorem source_main_real_finite (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ) :
    (∀ h : V→Fin n→ℝ, realZ ν J h < ∞) ↔ RealPartitionFinite ν J := by
  unfold RealPartitionFinite
  exact forall_congr' (source_real_finite_iff ν J)

/-- Main manuscript's Tonelli identity, with explicit equality to the actual
finite nonnegative extended partition integral, and the finiteness certificate. -/
theorem source_main_absolute_identity (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hreal : ∀ h : V→Fin n→ℝ, realZ ν J h < ∞) (h : V→Fin n→ℂ) :
    (∫ G : Idx V n→ℝ, ∫ x, ‖integrand A J h G x‖ ∂Measure.pi ν ∂standard) =
      (realZ ν J (fun i a=>(h i a).re)).toReal ∧ realZ ν J (fun i a=>(h i a).re)<∞ := by
  refine ⟨?_,hreal _⟩
  rw [source_absolute_identity A J hSym hA hJ ν ((source_main_real_finite ν J).mp hreal) h]
  unfold realZ
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x=>Real.exp_nonneg _))
    ((source_main_real_finite ν J).mp hreal (fun i a=>(h i a).re)).aestronglyMeasurable

#print axioms source_main_real_finite
#print axioms source_main_absolute_identity
end
end LeeYangBridgeMainJoin
