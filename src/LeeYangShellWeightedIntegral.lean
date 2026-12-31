import LeeYangShellWeightedKernel
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellWeightedIntegral
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw LeeYangSphereAmbient
open LeeYangShellActualSphere LeeYangShellDensity LeeYangShellWeightedKernel
open LeeYangShellMomentFinal (L source_L)
noncomputable section
def pw (m:ℕ)(a u:ℝ):ℝ:=max 0 (r (L m) u)*radialW a (r (L m) u)
theorem source_pw_cont (m:ℕ)(a:ℝ):Continuous (pw m a):=by unfold pw radialW r;fun_prop
theorem source_pw_nonneg (m:ℕ)(a u:ℝ):0≤pw m a u:=by unfold pw radialW;positivity
theorem source_density (m:ℕ)(a:ℝ):
 weightedRadial m a=(volume.restrict (Icc (0:ℝ) m)).withDensity (fun u=>ENNReal.ofReal (pw m a u)):=by
 unfold weightedRadial
 congr 1
 funext u
 unfold pw
 rw [ENNReal.ofReal_mul (le_max_left _ _)]
 by_cases hu:0≤r (L m) u
 · simp [max_eq_right hu]
 · simp [max_eq_left (le_of_not_ge hu),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hu)]
theorem source_finite (m:ℕ)(a:ℝ):IsFiniteMeasure (weightedRadial m a):=by
 constructor
 rw [source_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal]
 · exact ENNReal.ofReal_lt_top
 · exact (source_pw_cont m a).continuousOn.integrableOn_compact isCompact_Icc
 · exact ae_of_all _ (source_pw_nonneg m a)
theorem source_support (m:ℕ)(a:ℝ):∀ᵐ u∂weightedRadial m a,u∈Icc (0:ℝ) m:=by
 rw [source_density,ae_iff]
 change ((volume.restrict (Icc (0:ℝ) m)).withDensity fun u=>ENNReal.ofReal (pw m a u)) (Icc (0:ℝ) m)ᶜ=0
 rw [withDensity_apply _ measurableSet_Icc.compl,Measure.restrict_restrict measurableSet_Icc.compl,compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
theorem source_integral (m:ℕ)(a:ℝ)(H:ℝ→ℂ)(hH:Continuous H):
 (∫x:Space (k m),H (coord x)∂radialTilt m a)=
 (∫s:Ang (k m),H (coord s.1)∂angularProb (k m))+
 ∫u in Icc (0:ℝ) m,(pw m a u:ℂ)*(∫s:Ang (k m),H (r (L m) u*coord s.1)∂angularProb (k m)):=by
 letI:=source_ang_prob (k m)
 letI:=source_finite m a
 letI:CompactSpace (Ang (k m)):=isCompact_iff_compactSpace.mp (isCompact_sphere (0:Space (k m)) 1)
 letI:=source_raw_prob (k m) 1
 have hc:Continuous (coord:Space (k m)→ℝ):=by unfold coord;fun_prop
 have hK:Continuous (fun p:ℝ×Ang (k m)=>kernel m p.1 p.2):=by unfold kernel r;fun_prop
 have hFun:Continuous (fun p:ℝ×Ang (k m)=>H (coord (kernel m p.1 p.2))):=hH.comp (hc.comp hK)
 have hi:Integrable (fun p:ℝ×Ang (k m)=>H (coord (kernel m p.1 p.2))) ((weightedRadial m a).prod (angularProb (k m))) :=by
   obtain ⟨B,hB⟩:∃B:ℝ,∀p∈Icc (0:ℝ) m ×ˢ (univ:Set (Ang (k m))),‖H (coord (kernel m p.1 p.2))‖≤B:=
      (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hFun.continuousOn
   apply Integrable.of_bound hFun.aestronglyMeasurable B
   rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p:ℝ×Ang (k m)|‖H (coord (kernel m p.1 p.2))‖≤B} from measurableSet_le hFun.norm.measurable measurable_const)]
   filter_upwards [source_support m a] with u hu
   exact ae_of_all _ (fun s=>hB (u,s) ⟨hu,mem_univ _⟩)
 have hi0:Integrable (fun x:Space (k m)=>H (coord x)) (rawSphere (k m) 1):=by
   obtain ⟨B,hB⟩:∃B:ℝ,∀x∈closedBall (0:Space (k m)) 1,‖H (coord x)‖≤B:=(isCompact_closedBall (0:Space (k m)) 1).exists_bound_of_continuousOn (hH.comp hc).continuousOn
   apply Integrable.of_bound (hH.comp hc).aestronglyMeasurable B
   filter_upwards [source_raw_support (k m) 1 (by norm_num)] with x hx
   exact hB x hx
 have hi1:Integrable (fun x:Space (k m)=>H (coord x)) (((weightedRadial m a).prod (angularProb (k m))).map (fun p=>kernel m p.1 p.2)):=
   (integrable_map_measure (hH.comp hc).aestronglyMeasurable hK.measurable.aemeasurable).2 hi
 rw [source_radial_weight,integral_add_measure hi0 hi1,integral_map (f:=fun x:Space (k m)=>H (coord x)) hK.measurable.aemeasurable (hH.comp hc).aestronglyMeasurable,
    integral_prod _ hi]
 unfold rawSphere
 rw [integral_map (f:=fun x:Space (k m)=>H (coord x)) (by fun_prop) (hH.comp hc).aestronglyMeasurable]
 simp only [one_smul]
 congr 1
 have hMeas:Measurable (fun u:ℝ=> ∫s:Ang (k m),H (coord (kernel m u s))∂angularProb (k m)):=hFun.stronglyMeasurable.integral_prod_right'.measurable
 rw [source_density,integral_withDensity_eq_integral_toReal_smul (source_pw_cont m a).measurable.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp only [ENNReal.toReal_ofReal (source_pw_nonneg m a _),Complex.real_smul,kernel,coord,WithLp.smul_fst,smul_eq_mul]
#print axioms source_integral
end
end LeeYangShellWeightedIntegral
