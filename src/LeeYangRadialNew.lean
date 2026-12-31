import LeeYangMainNew
import LeeYangRadialUnconditional
open MeasureTheory Finset ENNReal
namespace LeeYangRadialNew
open LeeYangConvolutionAlgebra LeeYangConvolutionLaw LeeYangConvolutionFactor LeeYangRadialEnergy LeeYangRadialPartition LeeYangRadialOriginal LeeYangRadialLY LeeYangRadialFinite LeeYangRadialTests LeeYangRadialMax LeeYangNormalize LeeYangWeightGrowth LeeYangRadialDirection LeeYangBridge LeeYangGaussianWeight
noncomputable section
set_option maxHeartbeats 400000
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}

/-- New manuscript proof: use Jensen/source_factors for (i), lifted
interaction integrability for (ii), and exactly the test weight for (iii).
Apply the new general Main theorem to the cloned sites. -/
theorem source_probability (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)] (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (testWeight m A v.1) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V, partition (nu m μ) J h≠0 := by
  have hβpos:0<β:=lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by norm_num)) hβ
  have hEven:=fun v=>source_even (μ v) (hRad v)
  have hFactorMom:=source_factors m μ β hβpos.le hEven hMom
  have hReal:=fun g:Clone m→Fin n→ℝ=>source_partition_integrable m A J hA hJ (fun v a=>(g v a:ℂ)) β hβ μ hEven hMom
  have hμ (v:Clone m):μ v≠0:=by
    intro hz
    have ht:μ v Set.univ=1:=measure_univ
    simp [hz] at ht
  have H:=LeeYangMainNew.source_main_integrable a0 (liftA m A) (liftJ m J)
    (fun i j=>hSym i.1 j.1) (fun i j=>hA i.1 j.1) (fun i j a=>hJ i.1 j.1 a)
    (fun i j=>hFirst i.1 j.1) μ hμ hRad β hβpos hFactorMom hReal
    (fun v t ht=>by rw [source_weight_eq];exact hLY v t ht)
  have hLift:Differentiable ℂ (liftH (n:=n) m):=by unfold liftH;fun_prop
  constructor
  · have he:partition (nu m μ) J=partition μ (liftJ m J) ∘ liftH m:=funext (fun h=>source_partition_eq m J h μ)
    rw [he]
    exact H.1.comp hLift
  · intro h hh
    rw [source_partition_eq m J h μ]
    exact H.2 _ (fun v=>hh v.1)

/-- Normalize the finite nonzero factors; restore the original partition
function by its strictly positive finite scaling constant. -/
theorem source_finite (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀ v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (testWeight m A v.1) t≠0) :
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V, partition (nu m μ) J h≠0 := by
  let ν:=fun v=>pnorm (μ v)
  haveI (v:Clone m):IsProbabilityMeasure (ν v):=source_pnorm (μ v) (hμ v)
  have hMom' (i:V):Integrable (fun x:Fin n→ℝ=>Real.exp (β*sqNorm x)) (nu m ν i):=by
    rw [source_nu_scale m μ hμ i]
    exact (integrable_smul_measure (LeeYangRadialFinite.source_scale_finite m μ hμ i).1 (LeeYangRadialFinite.source_scale_finite m μ hμ i).2).mpr (hMom i)
  have H:=source_probability m a0 A J hSym hA hJ hFirst ν (fun v=>source_norm_radial _ (hRad v)) β hβ hMom'
    (fun v=>source_norm_ly (μ v) (hμ v) a0 _ (hLY v))
  haveI (i:V):IsFiniteMeasure (nu m μ i):=by unfold nu siteLaw;infer_instance
  let s:ℝ≥0∞:=∏i,scale m μ i
  have hs0:s≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>(LeeYangRadialFinite.source_scale_finite m μ hμ i).1)
  have hstop:s≠∞:=ENNReal.prod_ne_top (fun i _=>(LeeYangRadialFinite.source_scale_finite m μ hμ i).2)
  have hs:s.toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨hs0,hstop⟩
  have he (h:V→Fin n→ℂ):partition (nu m ν) J h=(s.toReal:ℂ)*partition (nu m μ) J h:=by
    unfold partition
    have heq:nu m ν=(fun i=>(scale m μ i)•nu m μ i):=funext (source_nu_scale m μ hμ)
    rw [heq,source_product_scale _ _ (fun i=>(LeeYangRadialFinite.source_scale_finite m μ hμ i).2),integral_smul_measure]
    rfl
  have hfun:partition (nu m μ) J=fun h=>(s.toReal:ℂ)⁻¹*partition (nu m ν) J h:=by
    funext h
    rw [he,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs),one_mul]
  constructor
  · rw [hfun]
    exact H.1.const_mul _
  · intro h hh hz
    apply H.2 h hh
    rw [he,hz,mul_zero]

/-- Corollary's exact original hypotheses, including finite extended Gaussian
moments and positive multiplicities. -/
theorem source_radial_max [Nonempty V] (m:V→ℕ) (_hm:∀ i,1≤m i) (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀ i j a,J i j a=J j i a) (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm (fun i j=>J i j a0)/2<β)
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂nu m μ i)<∞)
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (testWeight m (fun i j=>J i j a0) v.1) t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 := by
  obtain ⟨hA,hJ⟩:=LeeYangMainNew.source_max_coupling a0 hn J hmax
  exact source_finite m a0 (fun i j=>J i j a0) J (fun i j=>hsym i j a0) hA hJ (fun _ _=>rfl) μ hμ hRad β hβ
    (fun i=>(LeeYangMainNew.source_moment_iff (nu m μ i) β).mp (hMom i)) hLY

/-- A common weight above all cloned row weights: apply the single-spin
downward-weight lemma, then the new Main route. -/
theorem source_common_test (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (nu m μ i))
    (C:ℝ) (hC:0≤C) (hAbove:∀ i,testWeight m A i≤C)
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 C t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 := by
  have hβpos:0<β:=lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by norm_num)) hβ
  have hM:=source_original_factor_mom m μ hμ hRad β hβpos.le hMom
  apply source_finite m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom
  intro v
  have hc:0≤testWeight m A v.1:=by unfold testWeight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA v.1 j)))
  exact LeeYangRadialUnconditional.source_weights (μ v) (hμ v) (hRad v) β C hβpos
    hC (hM v) a0 (hLY v) (testWeight m A v.1) hc (hAbove v.1)

/-- The "in particular" common maximal weight criterion, using the same
new main route after the single-spin downward-weight lemma. -/
theorem source_max_test [Nonempty V] (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (maxWeight m A) t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 :=
  source_common_test m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom
    (maxWeight m A) (source_max_nonneg m A hA) (fun i=>le_sup' _ (mem_univ i)) hLY

theorem source_all_test (m:V→ℕ) (a0:Fin n) (A:V→V→ℝ) (J:V→V→Fin n→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (hJ:∀i j a,|J i j a|≤A i j) (hFirst:∀i j,J i j a0=A i j)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm A/2<β) (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (nu m μ i))
    (hLY:∀v:Clone m,∀c:ℝ,0≤c→∀t:ℂ,t.re≠0→transform (μ v) a0 c t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 := by
  apply source_finite m a0 A J hSym hA hJ hFirst μ hμ hRad β hβ hMom
  intro v
  exact hLY v _ (by unfold testWeight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (hA v.1 j))))

/-- Original common-maximum variant, with the exact maximum-coupling form
and original extended-integral Gaussian moments. -/
theorem source_radial_max_weight [Nonempty V] (m:V→ℕ) (_hm:∀ i,1≤m i) (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀ i j a,J i j a=J j i a) (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm (fun i j=>J i j a0)/2<β)
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂nu m μ i)<∞)
    (hLY:∀v:Clone m,∀t:ℂ,t.re≠0→transform (μ v) a0 (maxWeight m (fun i j=>J i j a0)) t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 := by
  obtain ⟨hA,hJ⟩:=LeeYangMainNew.source_max_coupling a0 hn J hmax
  exact source_max_test m a0 (fun i j=>J i j a0) J (fun i j=>hsym i j a0) hA hJ (fun _ _=>rfl) μ hμ hRad β hβ
    (fun i=>(LeeYangMainNew.source_moment_iff (nu m μ i) β).mp (hMom i)) hLY

/-- Original all-nonnegative-weights variant. -/
theorem source_radial_all_weight [Nonempty V] (m:V→ℕ) (_hm:∀ i,1≤m i) (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀ i j a,J i j a=J j i a) (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (μ:Clone m→Measure (Fin n→ℝ)) [∀v,IsFiniteMeasure (μ v)] (hμ:∀v,μ v≠0) (hRad:∀v,radial (μ v))
    (β:ℝ) (hβ:opnorm (fun i j=>J i j a0)/2<β)
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂nu m μ i)<∞)
    (hLY:∀v:Clone m,∀c:ℝ,0≤c→∀t:ℂ,t.re≠0→transform (μ v) a0 c t≠0):
    Differentiable ℂ (partition (nu m μ) J) ∧ ∀ h∈D a0 V,partition (nu m μ) J h≠0 := by
  obtain ⟨hA,hJ⟩:=LeeYangMainNew.source_max_coupling a0 hn J hmax
  exact source_all_test m a0 (fun i j=>J i j a0) J (fun i j=>hsym i j a0) hA hJ (fun _ _=>rfl) μ hμ hRad β hβ
    (fun i=>(LeeYangMainNew.source_moment_iff (nu m μ i) β).mp (hMom i)) hLY

#print axioms source_probability
#print axioms source_finite
#print axioms source_radial_max
#print axioms source_common_test
#print axioms source_max_test
#print axioms source_all_test
#print axioms source_radial_max_weight
#print axioms source_radial_all_weight
end
end LeeYangRadialNew
