import LeeYangShellRadial
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellWeightedKernel
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw LeeYangSphereAmbient
open LeeYangShellActualSphere LeeYangShellAmbientMixture LeeYangShellAmbientTilt LeeYangShellDensity
open LeeYangShellMomentFinal (L)
noncomputable section
def radialW (a:ℝ)(x:ℝ):ℝ:=Real.exp (-a*(1-x^2))
def weightedRadial (m:ℕ)(a:ℝ):Measure ℝ:=(volume.restrict (Icc (0:ℝ) m)).withDensity (fun u=>ENNReal.ofReal (r (L m) u)*ENNReal.ofReal (radialW a (r (L m) u)))
def kernel (m:ℕ)(u:ℝ)(s:Ang (k m)):Space (k m):=r (L m) u • s.1
def radialTilt (m:ℕ)(a:ℝ):Measure (Space (k m)):=(ambient m).withDensity (fun x=>ENNReal.ofReal (radialW a ‖x‖))
theorem source_ambient_prod (m:ℕ):
 ambient m=rawSphere (k m) 1+(((volume.restrict (Icc (0:ℝ) m)).withDensity (fun u=>ENNReal.ofReal (r (L m) u))).prod (angularProb (k m))).map (fun p=>kernel m p.1 p.2):=by
 letI:=source_ang_prob (k m)
 have hM:Measurable (fun p:ℝ×Ang (k m)=>kernel m p.1 p.2):=by unfold kernel r;fun_prop
 have hR:Measurable (fun u:ℝ=>ENNReal.ofReal (r (L m) u)):=by unfold r;fun_prop
 ext s hs
 rw [ambient,Measure.add_apply,Measure.add_apply,Measure.bind_apply hs (source_weighted_meas m).aemeasurable,Measure.map_apply hM hs,Measure.prod_apply (hM hs),lintegral_withDensity_eq_lintegral_mul _ hR (measurable_measure_prodMk_left (hM hs))]
 congr 1
 apply lintegral_congr
 intro u
 rw [weightedSphere,Measure.smul_apply,smul_eq_mul,rawSphere,Measure.map_apply (by fun_prop) hs]
 rfl
theorem source_raw_weight (k:ℕ)(a b:ℝ):
 (rawSphere k b).withDensity (fun x=>ENNReal.ofReal (radialW a ‖x‖))=ENNReal.ofReal (radialW a b) • rawSphere k b:=by
 have hM:Measurable (fun s:Ang k=>b • s.1):=by fun_prop
 have hw:Measurable (fun x:Space k=>ENNReal.ofReal (radialW a ‖x‖)):=by unfold radialW;fun_prop
 ext s hs
 rw [withDensity_apply _ hs,←lintegral_indicator hs,rawSphere,lintegral_map (hw.indicator hs) hM,Measure.smul_apply,smul_eq_mul,Measure.map_apply hM hs]
 have he:(fun x:Ang k=>s.indicator (fun x:Space k=>ENNReal.ofReal (radialW a ‖x‖)) (b • x.1))=
    ((fun x:Ang k=>b • x.1) ⁻¹' s).indicator (fun _=>ENNReal.ofReal (radialW a b)):=by
   funext t
   have hN:‖t.1‖=1:=mem_sphere_zero_iff_norm.mp t.property
   have hn:‖b • t.1‖=|b|:=by rw [norm_smul,Real.norm_eq_abs,hN,mul_one]
   by_cases ht:b • t.1∈s
   · simp [ht,hn,radialW,sq_abs]
   · simp [ht]
 rw [he,lintegral_indicator (hM hs),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
theorem source_radial_weight (m:ℕ)(a:ℝ):
 radialTilt m a=rawSphere (k m) 1+((weightedRadial m a).prod (angularProb (k m))).map (fun p=>kernel m p.1 p.2):=by
 letI:=source_ang_prob (k m)
 have hM:Measurable (fun p:ℝ×Ang (k m)=>kernel m p.1 p.2):=by unfold kernel r;fun_prop
 have hR:Measurable (fun u:ℝ=>ENNReal.ofReal (r (L m) u)):=by unfold r;fun_prop
 have hw:Measurable (fun x:Space (k m)=>ENNReal.ofReal (radialW a ‖x‖)):=by unfold radialW;fun_prop
 have hW:Measurable (fun u:ℝ=>ENNReal.ofReal (radialW a (r (L m) u))):=by unfold radialW r;fun_prop
 unfold radialTilt
 rw [source_ambient_prod,withDensity_add_measure,source_raw_weight,show radialW a 1=1 by simp [radialW],ENNReal.ofReal_one,one_smul]
 rw [←source_density_map _ _ hM _ hw]
 congr 1
 have he:(fun x:Space (k m)=>ENNReal.ofReal (radialW a ‖x‖)) ∘ (fun p:ℝ×Ang (k m)=>kernel m p.1 p.2)=
    fun p:ℝ×Ang (k m)=>ENNReal.ofReal (radialW a (r (L m) p.1)):=by
   funext p
   have hN:‖p.2.1‖=1:=mem_sphere_zero_iff_norm.mp p.2.property
   simp [Function.comp_def,kernel,norm_smul,Real.norm_eq_abs,hN,radialW,sq_abs]
 rw [he,←prod_withDensity_left hW,←withDensity_mul _ hR hW]
 rfl
#print axioms source_ambient_prod
#print axioms source_radial_weight
end
end LeeYangShellWeightedKernel
