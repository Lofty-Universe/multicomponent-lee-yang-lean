import LeeYangRadialSource
import LeeYangWeightClass
import LeeYangConvolutionFactor
open MeasureTheory Finset
namespace LeeYangRadialLY
open LeeYangRadialOriginal LeeYangRadialSource LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangConvolutionFactor LeeYangHadamardGap LeeYangWeightGrowth LeeYangWeightClass LeeYangWeightTransform LeeYangRadialDirection LeeYangBridge LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def testWeight (m : V→ℕ) (A : V→V→ℝ) (i : V) : ℝ := 1/2*∑ j,(m j:ℝ)*A i j
theorem source_weight_eq (m : V→ℕ) (A : V→V→ℝ) (a : Clone m) :
    weight (liftA m A) a = testWeight m A a.1 := source_weight m A a
theorem source_radial_LY (hHad : OrderOneFactorization) (m : V→ℕ) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)] (hRad : ∀ v,radial (μ v))
    (β : ℝ) (hβ : opnorm A/2<β) (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i))
    (hLY : ∀ i : Clone m, ∀ t:ℂ,t.re≠0→transform (μ i) a0 (testWeight m A i.1) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V, partition (nu m μ) J h ≠ 0 := by
  have hβ' : 0<β := by have ht : 0≤opnorm A := norm_nonneg _; linarith
  have hEven := fun v => source_even (μ v) (hRad v)
  have hM := source_factors m μ β hβ'.le hEven hMom
  have hC (a : Clone m) : 0≤testWeight m A a.1 := by unfold testWeight; exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA a.1 j)))
  have hf (a : Clone m) := source_class hHad (μ a) (by
      intro h
      have hh : μ a Set.univ=1 := measure_univ
      rw [h] at hh
      simp at hh) (hRad a)
    β (testWeight m A a.1) hβ' (hC a) (hM a) a0 (hLY a)
  choose C α b hCp hαp hb hp hPhi using hf
  apply source_radial m a0 A J hSym hA hJ hFirst μ hEven β hβ hMom C α b hCp hαp hb hp
  intro i z
  have he : Phi μ (liftA m A) i z = phi (μ i) (testWeight m A i.1) z := by
    unfold Phi phi full normSq dot sqNorm
    rw [source_weight_eq]
    simp only [pow_two]
  rw [he,hPhi]
#print axioms source_radial_LY
end
end LeeYangRadialLY
