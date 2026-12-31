import LeeYangRadialFinite
import LeeYangWeights
open MeasureTheory Finset ENNReal
namespace LeeYangRadialTests
open LeeYangRadialLY LeeYangRadialFinite LeeYangRadialOriginal LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangConvolutionFactor LeeYangNormalize LeeYangHadamardGap LeeYangWeights LeeYangWeightGrowth LeeYangRadialDirection LeeYangBridge
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
theorem source_original_factor_mom (m:V→ℕ) (μ:Clone m→Measure (Fin n→ℝ)) [∀ v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:0≤β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i)) :
    ∀v, Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (μ v) := by
  let ν:=fun v=>pnorm (μ v)
  haveI (v:Clone m) : IsProbabilityMeasure (ν v):=source_pnorm (μ v) (hμ v)
  have hMom' (i:V) : Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m ν i) := by
    rw [source_nu_scale m μ hμ i]
    exact (integrable_smul_measure (LeeYangRadialFinite.source_scale_finite m μ hμ i).1 (LeeYangRadialFinite.source_scale_finite m μ hμ i).2).mpr (hMom i)
  have hEven (v:Clone m) : MeasurePreserving (fun x:Fin n→ℝ=>-x) (ν v) (ν v) := source_even (ν v) (source_norm_radial _ (hRad v))
  have hm:=source_factors m ν β hβ hEven hMom'
  intro v
  exact (integrable_smul_measure (LeeYangNormalize.source_scale_finite (μ v) (hμ v)).1 (LeeYangNormalize.source_scale_finite (μ v) (hμ v)).2).mp (hm v)
theorem source_common_test (hHad:OrderOneFactorization) (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (C:ℝ) (hC:0≤C) (hAbove:∀i,testWeight m A i≤C) (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 C t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 := by
  have hβ':0<β := by have ht:0≤opnorm A:=norm_nonneg _;linarith
  have hM:=source_original_factor_mom m μ hμ hRad β hβ'.le hMom
  apply source_finite hHad m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom
  intro v
  have hc:0≤testWeight m A v.1:=by unfold testWeight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA v.1 j)))
  exact source_weights hHad (μ v) (hμ v) (hRad v) β C hβ' hC (hM v) a0 (hLY v) (testWeight m A v.1) hc (hAbove v.1)
theorem source_all_test (hHad:OrderOneFactorization) (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀c:ℝ,0≤c→∀t:ℂ,t.re≠0→transform (μ v) a0 c t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 := by
  apply source_finite hHad m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom
  intro v
  exact hLY v _ (by unfold testWeight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA v.1 j))))
#print axioms source_common_test
#print axioms source_all_test
end
end LeeYangRadialTests
