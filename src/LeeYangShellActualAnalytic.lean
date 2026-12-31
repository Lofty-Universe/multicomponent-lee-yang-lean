import LeeYangBoundedPMGF
import LeeYangShellActualY
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellActualAnalytic
open LeeYangSphereBallSlice LeeYangSphereProjectionLaw LeeYangShellActualSphere LeeYangShellFreeFunction
open LeeYangShellFreeMeasure LeeYangShellWeightedKernel LeeYangShellWeightedIntegral LeeYangShellAmbientMixture LeeYangShellActualY
open LeeYangBoundedPSeries LeeYangBoundedPGrowth LeeYangBoundedPMGF
open LeeYangShellMomentFinal (L source_L)
noncomputable section
def freeProjection(m:ℕ):Measure ℝ:=(free m).map coord
theorem source_free_prob (m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (free m):=by
 constructor
 rw [source_normalize m hm,Measure.smul_apply,smul_eq_mul,source_mass]
 have hPos:0<1+∫u in Icc (0:ℝ) m,pw m (A m) u:=by linarith [integral_nonneg (μ:=volume.restrict (Icc (0:ℝ) m)) (show (0:ℝ→ℝ)≤pw m (A m) from source_pw_nonneg m _)]
 exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
theorem source_free_support (m:ℕ)(hm:1000000≤m):
 ∀ᵐ x∂free m,x∈closedBall (0:Space (k m)) 1:=by
 have H:=LeeYangShellAmbientMixture.source_support m hm
 rw [ae_iff] at H ⊢
 rw [source_normalize m hm]
 change ((radialTilt m (A m) univ)⁻¹ • radialTilt m (A m)) (closedBall (0:Space (k m)) 1)ᶜ=0
 rw [Measure.smul_apply,radialTilt,withDensity_apply _ isClosed_closedBall.measurableSet.compl]
 have h0:(ambient m).restrict (closedBall (0:Space (k m)) 1)ᶜ=0:=by rw [←Measure.measure_univ_eq_zero,Measure.restrict_apply MeasurableSet.univ,univ_inter];exact H
 rw [h0,lintegral_zero_measure,smul_zero]
theorem source_freeProjection_prob (m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (freeProjection m):=by
 letI:=source_free_prob m hm
 unfold freeProjection
 exact Measure.isProbabilityMeasure_map (by unfold coord;fun_prop)
theorem source_freeProjection_bound (m:ℕ)(hm:1000000≤m):∀ᵐ x∂freeProjection m, |x|≤1:=by
 unfold freeProjection
 rw [ae_map_iff (by unfold coord;fun_prop) (by measurability)]
 filter_upwards [source_free_support m hm] with x hx
 have hc:|coord x|≤‖x‖:=by simpa [coord,Real.norm_eq_abs] using WithLp.norm_fst_le ℝ x
 exact hc.trans (mem_closedBall_zero_iff.mp hx)
theorem source_F_P(m:ℕ):F m=P (freeProjection m):=by
 funext z
 unfold F P freeProjection
 rw [integral_map (by unfold coord;fun_prop) (source_H_cont z).aestronglyMeasurable]
theorem source_G_P(m:ℕ):G m=P (unitProjection (k m)):=by funext z;exact source_G m z
theorem source_G_entire(m:ℕ):AnalyticOnNhd ℂ (G m) univ:=by
 letI:=source_unit_prob (k m)
 rw [source_G_P]
 exact source_entire _ 1 (by norm_num) ((source_unit_support (k m)).mono (fun x hx=>abs_le.mpr hx))
theorem source_F_entire(m:ℕ)(hm:1000000≤m):AnalyticOnNhd ℂ (F m) univ:=by
 letI:=source_freeProjection_prob m hm
 rw [source_F_P]
 exact source_entire _ 1 (by norm_num) (source_freeProjection_bound m hm)
theorem source_Y_entire(m:ℕ)(hm:1000000≤m):AnalyticOnNhd ℂ (P (Y m)) univ:=by
 letI:=source_Y_prob m hm
 exact source_entire _ _ (Real.sqrt_nonneg _) (source_Y_bounded m hm)
theorem source_Y_growth(m:ℕ)(hm:1000000≤m)(z:ℂ):
 ‖P (Y m) z‖≤Real.exp (Real.sqrt (L m)*Real.sqrt ‖z‖):=by
 letI:=source_Y_prob m hm
 exact source_growth _ _ (Real.sqrt_nonneg _) (source_Y_bounded m hm) z
theorem source_Y_mgf(m:ℕ)(hm:1000000≤m)(t:ℂ):mgf (Y m) t=P (Y m) (-t^2):=by
 letI:=source_Y_prob m hm
 exact source_mgf _ _ (Real.sqrt_nonneg _) (source_Y_bounded m hm) (source_Y_symmetric m hm) t
#print axioms source_G_entire
#print axioms source_F_entire
#print axioms source_Y_entire
#print axioms source_Y_growth
#print axioms source_Y_mgf
end
end LeeYangShellActualAnalytic
