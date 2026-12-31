import LeeYangShellActualSphere
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangSphereAmbient
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw LeeYangSphereScaleLaw
noncomputable section
def rawSphere (k:ℕ)(a:ℝ):Measure (Space k):=Measure.map (fun s:Ang k=>a • s.1) (angularProb k)
theorem source_raw_prob (k:ℕ)(a:ℝ):IsProbabilityMeasure (rawSphere k a):=by
 letI:=source_ang_prob k
 unfold rawSphere
 exact Measure.isProbabilityMeasure_map (by fun_prop)
theorem source_raw_project (k:ℕ)(a:ℝ):
 (rawSphere k a).map coord=sphereProjection k a:=by
 have hcoord:Measurable (coord:Space k→ℝ):=by unfold coord;fun_prop
 have hmul:Measurable (fun s:Ang k=>a • s.1):=by fun_prop
 have hco:Measurable (fun s:Ang k=>coord s.1):=hcoord.comp measurable_subtype_coe
 unfold rawSphere sphereProjection unitProjection
 rw [Measure.map_map hcoord hmul,Measure.map_map (by fun_prop) hco]
 congr 1
theorem source_raw_meas (k:ℕ):Measurable (rawSphere k):=by
 letI:=source_ang_prob k
 apply Measure.measurable_of_measurable_coe
 intro s hs
 have hf:Measurable (fun p:ℝ×Ang k=>p.1 • p.2.1):=by fun_prop
 have H:Measurable (fun a:ℝ=>∫⁻t:Ang k,s.indicator (fun _ =>(1:ℝ≥0∞)) (a • t.1)∂angularProb k):=
  ((measurable_const.indicator hs).comp hf).lintegral_prod_right'
 unfold rawSphere
 convert H using 1
 funext a
 rw [Measure.map_apply (by fun_prop) hs]
 have he:(fun t:Ang k=>s.indicator (fun _ =>(1:ℝ≥0∞)) (a • t.1))=((fun t:Ang k=>a • t.1) ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)):=by
   funext t;by_cases ht:a • t.1∈s<;>simp [ht]
 have hM:Measurable (fun t:Ang k=>a • t.1):=by fun_prop
 rw [he,lintegral_indicator (hM hs),lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]
theorem source_raw_support (k:ℕ)(a:ℝ)(ha:|a|≤1):
 ∀ᵐ x∂rawSphere k a,x∈closedBall (0:Space k) 1:=by
 unfold rawSphere
 rw [ae_map_iff (by fun_prop) (by measurability)]
 apply ae_of_all
 intro s
 have hN:‖s.1‖=1:=by simpa [mem_sphere_zero_iff_norm] using s.property
 rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,hN,mul_one]
 exact ha
#print axioms source_raw_project
#print axioms source_raw_meas
#print axioms source_raw_support
end
end LeeYangSphereAmbient
