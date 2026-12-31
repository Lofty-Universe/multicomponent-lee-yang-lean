import LeeYangSphereBesselActual
open MeasureTheory Set
namespace LeeYangSphereUnconditional
open LeeYangSphereSource LeeYangBridge
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
theorem source_sphere (hn:2≤n) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : V→Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)] (R:V→ℝ) (hR : ∀ i,0<R i) (hS : ∀ i,sphere (μ i) (R i)) :
    Differentiable ℂ (partition μ J) ∧ ∀ h∈LeeYangAverageOriginal.D (V:=V) a0, partition μ J h≠0 :=LeeYangSphereSource.source_sphere LeeYangSphereBesselActual.source_Bessel hn a0 A J hSym hA hJ hFirst μ R hR hS
#print axioms source_sphere
end LeeYangSphereUnconditional
