import LeeYangRadialTests
open MeasureTheory Finset
namespace LeeYangRadialMax
open LeeYangRadialTests LeeYangRadialLY LeeYangRadialOriginal LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangHadamardGap LeeYangWeightGrowth LeeYangRadialDirection LeeYangBridge
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V][Nonempty V]{n:ℕ}
def maxWeight (m:V→ℕ) (A:V→V→ℝ) : ℝ := univ.sup' univ_nonempty (testWeight m A)
theorem source_max_nonneg (m:V→ℕ) (A:V→V→ℝ) (hA:∀i j,0≤A i j) : 0≤maxWeight m A := by
  let i:V:=Classical.choice inferInstance
  have hi:0≤testWeight m A i:=by unfold testWeight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA i j)))
  exact hi.trans (le_sup' _ (mem_univ i))
theorem source_max_test (hHad:OrderOneFactorization) (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (maxWeight m A) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀h∈D a0 V,partition (nu m μ) J h≠0 :=
    source_common_test hHad m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom _ (source_max_nonneg m A hA) (fun i=>le_sup' _ (mem_univ i)) hLY
#print axioms source_max_test
end
end LeeYangRadialMax
