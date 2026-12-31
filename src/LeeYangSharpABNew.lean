import LeeYangSphereNew
import LeeYangSharpCouplingOriginal
import LeeYangSharpFieldOriginal
open MeasureTheory Finset ENNReal
namespace LeeYangSharpABNew
open LeeYangSphereUniform LeeYangSphereSource LeeYangSphereNew LeeYangWeightGrowth
open LeeYangBridge LeeYangGaussianWeight LeeYangRadialEnergy LeeYangMainNew
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V] {n:ℕ}

/-- The unit sphere counterexamples retain all the new analytic assumptions;
only the indicated coupling or field condition is relaxed. -/
theorem source_unit_conditions (hn:2≤n)(a0:Fin n)(J:V→V→Fin n→ℝ):
    let μ:V→Measure (Fin n→ℝ):=fun _=>σ n
    (∀ i,IsFiniteMeasure (μ i)) ∧ (∀ i,μ i≠0) ∧
    (∀i,LeeYangRadialDirection.radial (μ i)) ∧
    (∀β:ℝ,∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂μ i)<∞) ∧
    (∀ h:V→Fin n→ℝ,realZ μ J h<∞) ∧
    (∀ i c,0≤c→∀t:ℂ,t.re≠0→transform (μ i) a0 c t≠0) := by
  letI:NeZero n:=⟨by omega⟩
  let μ:V→Measure (Fin n→ℝ):=fun _=>σ n
  letI : IsProbabilityMeasure (σ n) := source_prob n
  letI : ∀ i:V,IsProbabilityMeasure (μ i) := fun _=>source_prob n
  let B : V→V→ℝ := fun i j=>∑ a:Fin n,|J i j a|
  have hB (i j:V):0≤B i j := sum_nonneg (fun a _=>abs_nonneg _)
  have hJ (i j:V)(a:Fin n):|J i j a|≤B i j := by unfold B; exact single_le_sum (f:=fun k:Fin n=>|J i j k|) (fun k _=>abs_nonneg _) (mem_univ a)
  have hSphere (i:V):sphere (μ i) 1:=source_sphere n
  refine ⟨fun i=>inferInstance,fun i=>IsProbabilityMeasure.ne_zero _,fun i=>(hSphere i).1,?_,?_,?_⟩
  · intro β i
    exact (source_moment_iff (μ i) β).mpr (LeeYangSphereSource.source_moment (μ i) 1 β (hSphere i))
  · intro h
    exact (source_real_finite_iff μ J h).mpr
      (LeeYangSphereSource.source_integrable B J hB hJ μ (fun _=>1) (fun _=>zero_lt_one) hSphere (fun i a=>(h i a:ℂ)))
  · intro i c hc t ht
    exact source_sphere_LY hn a0 (μ i) 1 c zero_lt_one hc (hSphere i) t ht

theorem source_coupling_sharp_new (n:ℕ)(hn:2≤n)(θ:ℝ)(hθ:0≤θ)(hθ':θ<1):
    ∃ (M:Fin 2→Fin 2→Fin n→ℝ)(h:Fin 2→Fin n→ℂ),
      let a:=LeeYangSharpField.first hn
      let μ:Fin 2→Measure (Fin n→ℝ):=fun _=>σ n
      (∀i j k,M i j k=M j i k)∧
      (∀i j,0≤M i j a)∧(∀i j k,k≠a→θ*|M i j k|≤M i j a)∧
      (∀β:ℝ,∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂μ i)<∞)∧
      (∀ g:Fin 2→Fin n→ℝ,realZ μ M g<∞)∧
      (∀ i c,0≤c→∀t:ℂ,t.re≠0→transform (μ i) a c t≠0)∧
      h∈LeeYangAverageOriginal.D (V:=Fin 2) a∧partition μ M h=0 := by
  obtain ⟨M,h,hsym,hA,hJ,hD,hZ⟩:=LeeYangSharpCouplingOriginal.source_coupling_sharp n hn θ hθ hθ'
  obtain ⟨_,_,_,hM,hR,hLY⟩:=source_unit_conditions hn (LeeYangSharpField.first hn) M
  exact ⟨M,h,hsym,hA,hJ,hM,hR,hLY,hD,hZ⟩

theorem source_field_sharp_new (n:ℕ)(hn:2≤n)(θ:ℝ)(hθ:0≤θ)(hθ':θ<1):
    ∃ h:Unit→Fin n→ℂ,
      let a:=LeeYangSharpField.first hn
      let μ:Unit→Measure (Fin n→ℝ):=fun _=>σ n
      let J:Unit→Unit→Fin n→ℝ:=fun _ _ _=>0
      (∀β:ℝ,∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂μ i)<∞)∧
      (∀g:Unit→Fin n→ℝ,realZ μ J g<∞)∧
      (∀i c,0≤c→∀t:ℂ,t.re≠0→transform (μ i) a c t≠0)∧
      (∀i,θ*Real.sqrt (∑j∈univ.erase a,(h i j).im^2)<(h i a).re)∧
      partition μ J h=0:=by
  obtain ⟨h,hD,hZ⟩:=LeeYangSharpFieldOriginal.source_field_sharp_partition n hn θ hθ hθ'
  obtain ⟨_,_,_,hM,hR,hLY⟩:=source_unit_conditions (V:=Unit) hn (LeeYangSharpField.first hn) (fun _ _ _=>0)
  exact ⟨h,hM,hR,hLY,hD,hZ⟩

#print axioms source_unit_conditions
#print axioms source_coupling_sharp_new
#print axioms source_field_sharp_new
end
end LeeYangSharpABNew
