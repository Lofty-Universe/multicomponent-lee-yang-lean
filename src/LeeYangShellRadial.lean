import LeeYangSphereRotation
import LeeYangShellAmbientProbability
open MeasureTheory Metric Set
open scoped ENNReal
namespace LeeYangShellRadial
open LeeYangSphereBallSlice LeeYangSphereAmbient LeeYangSphereRotation LeeYangShellActualSphere LeeYangShellAmbientMixture LeeYangShellAmbientTilt
open LeeYangShellMomentFinal (L)
noncomputable section
theorem source_ambient_radial (m:ℕ)(e:Space (k m)≃ₗᵢ[ℝ]Space (k m)):
 (ambient m).map e=ambient m:=by
 ext s hs
 have he:=e.continuous.measurable
 rw [Measure.map_apply he hs,ambient,Measure.add_apply,Measure.add_apply,
     Measure.bind_apply (he hs) (source_weighted_meas m).aemeasurable,
     Measure.bind_apply hs (source_weighted_meas m).aemeasurable]
 have hR(a:ℝ):(rawSphere (k m) a) (e ⁻¹' s)=(rawSphere (k m) a) s:=by
   rw [←Measure.map_apply he hs,source_raw_rotation]
 rw [hR 1]
 congr 1
 apply lintegral_congr
 intro u
 simp [weightedSphere,Measure.smul_apply,hR]
theorem source_νraw_rotation(m:ℕ)(e:Space (k m)≃ₗᵢ[ℝ]Space (k m)):
 (νraw m).map e=νraw m:=by
 let w:=fun x:Space (k m)=>ENNReal.ofReal (Real.exp (cstar m*‖x‖^2))
 have hw:Measurable w:=by unfold w;fun_prop
 have hW:w∘e=w:=by funext x;simp [w,Function.comp_def]
 unfold νraw
 change ((ambient m).withDensity w).map e=_
 rw [←hW,source_density_map _ _ e.continuous.measurable _ hw,source_ambient_radial]
theorem source_ν_rotation(m:ℕ)(e:Space (k m)≃ₗᵢ[ℝ]Space (k m)):
 (ν m).map e=ν m:=by
 unfold ν
 rw [Measure.map_smul,source_νraw_rotation]
theorem source_ν_support(m:ℕ)(hm:1000000≤m):
 ∀ᵐ x∂ν m,x∈closedBall (0:Space (k m)) 1:=by
 have H:=source_support m hm
 rw [ae_iff] at H ⊢
 unfold ν νraw
 change (((ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp (cstar m*‖x‖^2))) univ)⁻¹ •
   (ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp (cstar m*‖x‖^2)))) (closedBall (0:Space (k m)) 1)ᶜ=0
 rw [Measure.smul_apply,withDensity_apply _ isClosed_closedBall.measurableSet.compl]
 have h0:(ambient m).restrict (closedBall (0:Space (k m)) 1)ᶜ=0:=by
   rw [←Measure.measure_univ_eq_zero,Measure.restrict_apply MeasurableSet.univ,univ_inter]
   exact H
 rw [h0,lintegral_zero_measure,smul_zero]
#print axioms source_ν_rotation
#print axioms source_ν_support
end
end LeeYangShellRadial
