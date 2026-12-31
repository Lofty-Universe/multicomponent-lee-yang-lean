import LeeYangAverageSource
import LeeYangBridgeIntegral
open MeasureTheory Finset
namespace LeeYangPartitionClass
open LeeYangAverageSource LeeYangAverageOriginal LeeYangAverageEntire LeeYangGaussianSource LeeYangGaussianMGF LeeYangBridge LeeYangBridgeIntegral LeeYangGaussianWeight LeeYangEntireApprox
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
theorem source_partition (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀ i,SigmaFinite (ν i)]
    (hInt : ∀ h : V→Fin n→ℂ, Integrable (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν))
    (C α : V→ℝ) (b : V→ℕ→ℝ) (hC : ∀ i,0<C i) (hα : ∀ i,0≤α i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPhi : ∀ i (z:Fin n→ℂ), Phi ν A i z=complexF (C i) (α i) (b i) (LeeYangSignMajorant.q z)) :
    Differentiable ℂ (partition ν J) ∧ ∀ h ∈ D (V:=V) a0, partition ν J h≠0 := by
  have hr := fun h => source_real_integrable A J hSym hA hJ h ν (hInt _) C α b hC hb hpos hPhi
  have havg := source_avg a0 A J hA hJ hFirst C α b hC hα hb hpos hr
  have he (h : V→Fin n→ℂ) : partition ν J h = ∫ G:Idx V n→ℝ,fC C α b (addX h (field A J G)) ∂standard := by
    rw [source_bridge A J hSym hA hJ h ν (hInt h)]
    simp_rw [hPhi]
    rfl
  have heq : partition ν J = _ := funext he
  constructor
  · rw [heq]
    exact havg.1
  · intro h hh
    rw [he]
    exact havg.2 h hh
#print axioms source_partition
end
end LeeYangPartitionClass
