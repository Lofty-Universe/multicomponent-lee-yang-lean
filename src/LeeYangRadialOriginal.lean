import LeeYangRadialPartition
import LeeYangBridgeIntegral
import LeeYangAverageEntire
open MeasureTheory Finset
namespace LeeYangRadialOriginal
open LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangConvolutionMoment LeeYangRadialPartition LeeYangRadialEnergy LeeYangBridge LeeYangBridgeIntegral LeeYangAverageEntire LeeYangEntireApprox LeeYangGaussianWeight LeeYangGaussianSource LeeYangGaussianMGF
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_partition_eq (m : V→ℕ) (J : V→V→Fin n→ℝ) (h : V→Fin n→ℂ) (μ : Clone m→Measure (Fin n→ℝ)) [∀ a,IsProbabilityMeasure (μ a)] :
    partition (nu m μ) J h = partition μ (liftJ m J) (liftH m h) := by
  unfold partition
  rw [←source_collapse m μ]
  have hc : Continuous (fun x : V→Fin n→ℝ => Complex.exp ((U J x:ℂ)+hdot h x)) := by unfold U hdot;fun_prop
  rw [integral_map (show Measurable (collapse m : Y (n:=n) m→V→Fin n→ℝ) by unfold collapse;fun_prop).aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun y=>by
    change Complex.exp ((U J (collapse m y):ℂ)+hdot h (collapse m y)) = Complex.exp ((U (liftJ m J) y:ℂ)+hdot (liftH m h) y)
    rw [source_energy m J y]
    unfold hdot
    rw [source_field m h y]))
def D (a0 : Fin n) (V : Type) [Fintype V] : Set (V→Fin n→ℂ) := {h | ∀ i:V, Real.sqrt (∑ a ∈ univ.erase a0,((h i a).im)^2)<(h i a0).re}
theorem source_radial_from_class (m : V→ℕ) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)] (hEven : ∀ v,MeasurePreserving (fun x : Fin n→ℝ=>-x) (μ v) (μ v))
    (β : ℝ) (hβ : opnorm A/2<β) (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i))
    (C α : Clone m→ℝ) (b : Clone m→ℕ→ℝ) (hC : ∀ i,0<C i) (hα : ∀ i,0≤α i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPhi : ∀ i (z:Fin n→ℂ), Phi μ (liftA m A) i z = complexF (C i) (α i) (b i) (LeeYangSignMajorant.q z))
    (hAvgGate : (∀ h : Clone m→Fin n→ℝ, Integrable (fun G : Idx (Clone m) n→ℝ => fR C α b (field (liftA m A) (liftJ m J) G+h)) standard) →
      Differentiable ℂ (fun h : Clone m→Fin n→ℂ=>∫ G:Idx (Clone m) n→ℝ,fC C α b (addX h (field (liftA m A) (liftJ m J) G)) ∂standard) ∧
      ∀ h∈D a0 (Clone m), (∫ G:Idx (Clone m) n→ℝ,fC C α b (addX h (field (liftA m A) (liftJ m J) G)) ∂standard)≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V, partition (nu m μ) J h ≠ 0 := by
  have hSym' : ∀ a b, liftA m A a b=liftA m A b a := fun a b=>hSym a.1 b.1
  have hA' : ∀ a b,0≤liftA m A a b := fun a b=>hA a.1 b.1
  have hJ' : ∀ a b j, |liftJ m J a b j|≤liftA m A a b := fun a b j=>hJ a.1 b.1 j
  have hFirst' : ∀ a b,liftJ m J a b a0=liftA m A a b := fun a b=>hFirst a.1 b.1
  have hInt := fun g => source_partition_integrable m A J hA hJ g β hβ μ hEven hMom
  have hR := fun h => source_real_integrable (liftA m A) (liftJ m J) hSym' hA' hJ' h μ (hInt _) C α b hC hb hpos hPhi
  have hAvg := hAvgGate hR
  have he (g : Clone m→Fin n→ℂ) : partition μ (liftJ m J) g = ∫ G:Idx (Clone m) n→ℝ,fC C α b (addX g (field (liftA m A) (liftJ m J) G)) ∂standard := by
    rw [source_bridge (liftA m A) (liftJ m J) hSym' hA' hJ' g μ (hInt g)]
    simp_rw [hPhi]
    rfl
  have heq : partition μ (liftJ m J) = _ := funext he
  rw [←heq] at hAvg
  have hLift : Differentiable ℂ (liftH (n:=n) m) := by unfold liftH; fun_prop
  constructor
  · have hh := hAvg.1.comp hLift
    have he' : partition (nu m μ) J = partition μ (liftJ m J) ∘ liftH m := funext (fun h=>source_partition_eq m J h μ)
    rw [he']
    exact hh
  · intro h hh
    rw [source_partition_eq m J h μ,he]
    exact hAvg.2 _ (fun a => hh a.1)
#print axioms source_partition_eq
#print axioms source_radial_from_class
end
end LeeYangRadialOriginal
