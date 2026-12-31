import LeeYangMainMoment
import LeeYangMainNew
import LeeYangGeneralBridge
open MeasureTheory ENNReal
namespace LeeYangMainStrict
open LeeYangMainNew LeeYangRadialEnergy LeeYangBridge LeeYangGaussianWeight LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}
theorem source_strict_conditions (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (ν:V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)]
    (β:ℝ) (hβ:opnorm (fun i j=>J i j a0)/2<β)
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂ν i)<∞):
    (∃δ:ℝ,0<δ∧∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (δ*sqNorm x)) ∂ν i)<∞) ∧
    ∀h:V→Fin n→ℝ,realZ ν J h<∞ := by
  obtain ⟨hA,hJ⟩:=source_max_coupling a0 hn J hmax
  have hI (i:V):Integrable (fun x:Fin n→ℝ=>Real.exp (β*∑a,x a^2)) (ν i):=
    (source_moment_iff (ν i) β).mp (hMom i)
  obtain ⟨⟨δ,hδ,hM⟩,hInt⟩:= LeeYangMainMoment.source_moment_conditions
    (fun i j=>J i j a0) J hA hJ ν β hβ hI
  exact ⟨⟨δ,hδ,fun i=>(source_moment_iff (ν i) δ).mpr (hM i)⟩,
    fun h=>(source_real_finite_iff ν J h).mpr (hInt (fun i a=>(h i a:ℂ)))⟩

theorem source_strict_main (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀i j a,J i j a=J j i a)
    (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (ν : V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)] (hν:∀ i,ν i≠0) (hRad:∀ i,radial (ν i))
    (β:ℝ) (hβ:opnorm (fun i j=>J i j a0)/2<β)
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂ν i)<∞)
    (hLY:∀ i,∀t:ℂ,t.re≠0→transform (ν i) a0 (weight (fun i j=>J i j a0) i) t≠0):
    (∀ h:V→Fin n→ℂ,Integrable (fun x:V→Fin n→ℝ=>Complex.exp ((U J x:ℂ)+hdot h x)) (Measure.pi ν)) ∧
      Differentiable ℂ (partition ν J) ∧ ∀h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν J h≠0 := by
  obtain ⟨⟨δ,hδ,hM⟩,hreal⟩:=source_strict_conditions a0 hn J hmax ν β hβ hMom
  obtain ⟨hA,hJ⟩:=source_max_coupling a0 hn J hmax
  exact ⟨source_absolute ν J hreal,source_main a0 (fun i j=>J i j a0) J
    (fun i j=>hsym i j a0) hA hJ (fun _ _=>rfl) ν hν hRad δ hδ hM hreal hLY⟩
#print axioms source_strict_conditions
#print axioms source_strict_main
end
end LeeYangMainStrict
