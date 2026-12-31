import LeeYangMainMoment
import LeeYangMainNew
open MeasureTheory ENNReal
namespace LeeYangEndpointZero
open LeeYangRadialEnergy LeeYangWeightGrowth LeeYangBridge LeeYangGaussianWeight LeeYangMainNew
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}

/-- With the literal finite endpoint moment, the zero-field partition is finite,
even before a Lee–Yang assumption is imposed. -/
theorem source_zero_integrable (A:V→V→ℝ)(J:V→V→Fin n→ℝ)
  (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
  (ν:V→Measure (Fin n→ℝ)) [∀ i,SigmaFinite (ν i)]
  (hMom:∀ i,Integrable (fun x:Fin n→ℝ=>Real.exp ((opnorm A/2)*sqNorm x)) (ν i)):
  Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x)) (Measure.pi ν) := by
  have hP:=LeeYangMainMoment.source_product_moment ν (opnorm A/2) hMom
  refine hP.mono' ?_ (ae_of_all _ (fun x=>?_))
  · exact (show Continuous (fun x:V→Fin n→ℝ=>Real.exp (U J x)) by unfold U;fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (source_U A J hA hJ x)

theorem source_zero_finite (A:V→V→ℝ)(J:V→V→Fin n→ℝ)
  (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
  (ν:V→Measure (Fin n→ℝ)) [∀ i,SigmaFinite (ν i)]
  (hMom:∀ i,(∫⁻ x,ENNReal.ofReal (Real.exp ((opnorm A/2)*sqNorm x)) ∂ν i)<∞):
  realZ ν J 0<∞ := by
  apply (source_real_finite_iff ν J 0).mpr
  have h:=source_zero_integrable A J hA hJ ν (fun i=>(source_moment_iff (ν i) (opnorm A/2)).mp (hMom i))
  simpa [hdot] using h

#print axioms source_zero_integrable
#print axioms source_zero_finite
end
end LeeYangEndpointZero
