import LeeYangRadialLY
import LeeYangNormalize
open MeasureTheory Finset ENNReal
namespace LeeYangRadialFinite
open LeeYangRadialLY LeeYangRadialOriginal LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangNormalize LeeYangHadamardGap LeeYangRadialDirection LeeYangWeightGrowth LeeYangBridge
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def scale (m : V→ℕ) (μ : Clone m→Measure (Fin n→ℝ)) (i : V) : ℝ≥0∞ := ∏ k:Fin (m i), (μ ⟨i,k⟩ Set.univ)⁻¹
theorem source_scale_finite (m : V→ℕ) (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsFiniteMeasure (μ v)] (hμ : ∀ v,μ v≠0) (i : V) :
    scale m μ i≠0 ∧ scale m μ i≠∞ := by
  unfold scale
  exact ⟨Finset.prod_ne_zero_iff.mpr (fun k _=>(LeeYangNormalize.source_scale_finite (μ ⟨i,k⟩) (hμ ⟨i,k⟩)).1), ENNReal.prod_ne_top (fun k _=>(LeeYangNormalize.source_scale_finite (μ ⟨i,k⟩) (hμ ⟨i,k⟩)).2)⟩
theorem source_finite (hHad : OrderOneFactorization) (m : V→ℕ) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsFiniteMeasure (μ v)] (hμ : ∀ v,μ v≠0) (hRad : ∀ v,radial (μ v))
    (β : ℝ) (hβ : opnorm A/2<β) (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i))
    (hLY : ∀ i : Clone m, ∀ t:ℂ,t.re≠0→transform (μ i) a0 (testWeight m A i.1) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h ≠ 0 := by
  let ν := fun v=>pnorm (μ v)
  haveI (v:Clone m) : IsProbabilityMeasure (ν v) := source_pnorm (μ v) (hμ v)
  have hMom' (i:V) : Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m ν i) := by
    rw [source_nu_scale m μ hμ i]
    exact (integrable_smul_measure (source_scale_finite m μ hμ i).1 (source_scale_finite m μ hμ i).2).mpr (hMom i)
  have H := source_radial_LY hHad m a0 A J hSym hA hJ hFirst ν (fun v=>source_norm_radial _ (hRad v)) β hβ hMom'
    (fun v=>source_norm_ly (μ v) (hμ v) a0 _ (hLY v))
  haveI (i:V) : IsFiniteMeasure (nu m μ i) := by unfold nu siteLaw;infer_instance
  let s : ℝ≥0∞ := ∏ i,scale m μ i
  have hs0 : s≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(source_scale_finite m μ hμ i).1)
  have hstop : s≠∞ := ENNReal.prod_ne_top (fun i _=>(source_scale_finite m μ hμ i).2)
  have hs : s.toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hs0,hstop⟩
  have he (h:V→Fin n→ℂ) : partition (nu m ν) J h = (s.toReal:ℂ)*partition (nu m μ) J h := by
    unfold partition
    have heq : nu m ν = (fun i=>(scale m μ i)•nu m μ i) := funext (source_nu_scale m μ hμ)
    rw [heq]
    rw [source_product_scale _ _ (fun i=>(source_scale_finite m μ hμ i).2),integral_smul_measure]
    rfl
  have hfun : partition (nu m μ) J = fun h=>(s.toReal:ℂ)⁻¹*partition (nu m ν) J h := by
    funext h
    rw [he]
    rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs),one_mul]
  constructor
  · rw [hfun]
    exact H.1.const_mul _
  · intro h hh hz
    apply H.2 h hh
    rw [he,hz,mul_zero]
#print axioms source_finite
end
end LeeYangRadialFinite
