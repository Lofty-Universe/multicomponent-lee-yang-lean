import LeeYangSphereAmbient
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellAmbientMixture
open LeeYangSphereBallSlice LeeYangSphereProjectionLaw LeeYangSphereScaleLaw LeeYangSphereAmbient
open LeeYangShellDensity LeeYangShellActualSphere
open LeeYangShellMomentFinal (L source_L)
noncomputable section
def weightedSphere (m:ℕ)(u:ℝ):Measure (Space (k m)):=ENNReal.ofReal (r (L m) u) • rawSphere (k m) (r (L m) u)
def ambient (m:ℕ):Measure (Space (k m)):=rawSphere (k m) 1+(volume.restrict (Icc (0:ℝ) m)).bind (weightedSphere m)
theorem source_weighted_meas (m:ℕ):Measurable (weightedSphere m):=by
 apply Measure.measurable_of_measurable_coe
 intro s hs
 have ha:Measurable (r (L m)):=by unfold r;fun_prop
 have hM:Measurable (fun u=>rawSphere (k m) (r (L m) u) s):=
   (Measure.measurable_coe hs).comp ((source_raw_meas (k m)).comp ha)
 simp only [weightedSphere,Measure.smul_apply,smul_eq_mul]
 exact ha.ennreal_ofReal.mul hM
theorem source_projection (m:ℕ):
 (ambient m).map coord=LeeYangShellInteractingProjection.mix (L m) m (σ m):=by
 have hc:Measurable (coord:Space (k m)→ℝ):=by unfold coord;fun_prop
 have hM:Measurable (fun u:ℝ=>ENNReal.ofReal (r (L m) u) • σ m u):=by
   have H:Measurable (fun u=>(weightedSphere m u).map coord):=
      (Measure.measurable_map coord hc).comp (source_weighted_meas m)
   convert H using 1
   funext u
   rw [weightedSphere,Measure.map_smul,source_raw_project]
   rfl
 ext s hs
 rw [Measure.map_apply hc hs,LeeYangShellInteractingProjection.mix,Measure.add_apply,ambient,Measure.add_apply,Measure.bind_apply (hc hs) (source_weighted_meas m).aemeasurable,Measure.bind_apply hs hM.aemeasurable]
 have he:(rawSphere (k m) 1) (coord ⁻¹' s)=σ m 0 s:=by
   rw [←Measure.map_apply hc hs,source_raw_project]
   simp [σ,r]
 rw [he]
 congr 1
 apply lintegral_congr
 intro u
 rw [←Measure.map_apply hc hs,weightedSphere,Measure.map_smul,source_raw_project]
 rfl
theorem source_finite (m:ℕ):IsFiniteMeasure (ambient m):=by
 have hB:Measurable (r (L m)):=by unfold r;fun_prop
 have hR:∀u∈Icc (0:ℝ) m,ENNReal.ofReal (r (L m) u)≤1:=by
   intro u hu
   rw [←ENNReal.ofReal_one]
   apply ENNReal.ofReal_le_ofReal
   unfold r
   exact sub_le_self _ (div_nonneg hu.1 (by positivity))
 constructor
 rw [ambient,Measure.add_apply,Measure.bind_apply MeasurableSet.univ (source_weighted_meas m).aemeasurable]
 have hp:∀a,(rawSphere (k m) a) univ=1:=fun a=>(source_raw_prob (k m) a).measure_univ
 simp only [weightedSphere,Measure.smul_apply,smul_eq_mul,hp,mul_one]
 apply ENNReal.add_lt_top.2
 refine ⟨ENNReal.one_lt_top,?_⟩
 apply lt_of_le_of_lt (lintegral_mono_ae (g:=fun _=>1) ?_) ?_
 · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
   exact hR u hu
 · simp only [lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]
   exact isCompact_Icc.measure_lt_top
theorem source_support (m:ℕ)(hm:1000000≤m):∀ᵐ x∂ambient m,x∈closedBall (0:Space (k m)) 1:=by
 have h0:0<L m:=by have H:=source_L m hm;omega
 have hM:∀u∈Icc (0:ℝ) m,|r (L m) u|≤1:=by
   intro u hu
   have H:=source_r (L m) h0 u hu.1 (hu.2.trans (source_L m hm).2)
   rw [abs_of_nonneg (by linarith [H.1])]
   exact H.2
 rw [ae_iff]
 change ambient m (closedBall (0:Space (k m)) 1)ᶜ=0
 rw [ambient,Measure.add_apply,Measure.bind_apply isClosed_closedBall.measurableSet.compl (source_weighted_meas m).aemeasurable]
 have hA:∀a:ℝ, |a| ≤ 1 → rawSphere (k m) a (closedBall (0:Space (k m)) 1)ᶜ=0:=by
   intro a ha
   have H:=source_raw_support (k m) a ha
   rw [ae_iff] at H
   exact H
 rw [hA 1 (by norm_num),zero_add]
 apply lintegral_eq_zero_of_ae_eq_zero
 filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
 simp [weightedSphere,Measure.smul_apply,hA _ (hM u hu)]
#print axioms source_projection
#print axioms source_finite
#print axioms source_support
end
end LeeYangShellAmbientMixture
