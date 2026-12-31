import LeeYangRadialMax
import LeeYangHadamardFinal
open MeasureTheory Finset
namespace LeeYangRadialUnconditional
open LeeYangWeightTransform LeeYangHadamardFinal LeeYangRadialLY LeeYangRadialOriginal LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangWeightGrowth LeeYangRadialDirection LeeYangBridge LeeYangRadialMax LeeYangEntireApprox
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
theorem source_weights {n:ℕ} (μ:Measure (Fin n→ℝ)) [SigmaFinite μ] (hμ:μ≠0) (hRad:radial μ)
    (δ c:ℝ) (hδ:0<δ) (hc:0≤c) (hMom:Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0:Fin n)
    (hLY:∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) :
    ∀ b:ℝ,0≤b→b≤c→∀ t:ℂ,t.re≠0→transform μ a0 b t≠0 := LeeYangWeights.source_weights source_order_one μ hμ hRad δ c hδ hc hMom a0 hLY
#print axioms source_weights
theorem source_class (μ : Measure (Fin n→ℝ)) (hμ : μ≠0) (hRad : radial μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n)
    (hNZ : ∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) :
    ∃ C α : ℝ, ∃ b : ℕ→ℝ, 0<C ∧ 0≤α ∧ Summable b ∧ (∀ j,0≤b j) ∧ ∀ h,phi μ c h=complexF C α b (LeeYangSignMajorant.q h) := LeeYangWeightClass.source_class source_order_one μ hμ hRad δ c hδ hc hMom a0 hNZ
#print axioms source_class
theorem source_fixed_test (m : V→ℕ) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsFiniteMeasure (μ v)] (hμ : ∀ v,μ v≠0) (hRad : ∀ v,radial (μ v))
    (β : ℝ) (hβ : opnorm A/2<β) (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i))
    (hLY : ∀ i : Clone m, ∀ t:ℂ,t.re≠0→transform (μ i) a0 (testWeight m A i.1) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h ≠ 0 := LeeYangRadialFinite.source_finite source_order_one m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom hLY
#print axioms source_fixed_test
theorem source_all_test (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀c:ℝ,0≤c→∀t:ℂ,t.re≠0→transform (μ v) a0 c t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 := LeeYangRadialTests.source_all_test source_order_one m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom hLY
#print axioms source_all_test
theorem source_common_test (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (C:ℝ) (hC:0≤C) (hAbove:∀i,testWeight m A i≤C) (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 C t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 := LeeYangRadialTests.source_common_test source_order_one m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom C hC hAbove hLY
#print axioms source_common_test
theorem source_max_test [Nonempty V] (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (maxWeight m A) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 := LeeYangRadialMax.source_max_test source_order_one m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom hLY
#print axioms source_max_test
end
end LeeYangRadialUnconditional
