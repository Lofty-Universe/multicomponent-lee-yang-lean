import LeeYangShellRadial
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellActualY
open LeeYangSphereBallSlice LeeYangShellActualSphere LeeYangShellAmbientMixture LeeYangShellAmbientTilt LeeYangShellAmbientProbability LeeYangShellRadial
open LeeYangShellMomentFinal (L)
noncomputable section
def Y (m:ℕ):Measure ℝ:=((interacting m univ)⁻¹ • interacting m).map (fun x=>Real.sqrt (L m)*coord x)
theorem source_Y_prob(m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (Y m):=by
 rw [Y,source_normalized m hm,source_direct_scaled]
 exact source_prob m hm
theorem source_Y_fourth(m:ℕ)(hm:1000000≤m):
 0<(∫y:ℝ,y^4∂Y m)-3*(∫y:ℝ,y^2∂Y m)^2:=source_actual_fourth m hm
theorem source_Y_bounded(m:ℕ)(hm:1000000≤m):∀ᵐ y∂Y m,|y|≤Real.sqrt (L m):=by
 have ha:∀ᵐ x∂ambient m,x∈closedBall (0:Space (k m)) 1:=source_support m hm
 have hb:∀ᵐ x∂((directTilt m univ)⁻¹ • directTilt m),x∈closedBall (0:Space (k m)) 1:=by
   rw [ae_iff] at ha ⊢
   change ((directTilt m univ)⁻¹ • directTilt m) (closedBall (0:Space (k m)) 1)ᶜ=0
   rw [Measure.smul_apply,directTilt,withDensity_apply _ isClosed_closedBall.measurableSet.compl]
   have h0:(ambient m).restrict (closedBall (0:Space (k m)) 1)ᶜ=0:=by rw [←Measure.measure_univ_eq_zero,Measure.restrict_apply MeasurableSet.univ,univ_inter];exact ha
   rw [h0,lintegral_zero_measure,smul_zero]
 unfold Y
 rw [source_normalized m hm,ae_map_iff (by unfold coord;fun_prop) (by measurability)]
 filter_upwards [hb] with x hx
 have hN:‖x‖≤1:=mem_closedBall_zero_iff.mp hx
 have hc:|coord x|≤‖x‖:=by simpa [coord,Real.norm_eq_abs] using WithLp.norm_fst_le ℝ x
 rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
 exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hc.trans hN)
theorem source_direct_neg(m:ℕ):
 (directTilt m).map (fun x=>-x)=directTilt m:=by
 let e:Space (k m)≃ₗᵢ[ℝ]Space (k m):=LinearIsometryEquiv.neg ℝ
 let w:=fun x:Space (k m)=>ENNReal.ofReal (Real.exp ((k m:ℝ)*coord x^2))
 have hw:Measurable w:=by unfold w coord;fun_prop
 have he:w∘e=w:=by funext x;simp [w,e,coord]
 unfold directTilt
 change ((ambient m).withDensity w).map e=_
 rw [←he,source_density_map _ _ e.continuous.measurable _ hw,source_ambient_radial]
theorem source_Y_symmetric(m:ℕ)(hm:1000000≤m):
 (Y m).map (fun y=>-y)=Y m:=by
 have hc:Measurable (fun x:Space (k m)=>Real.sqrt (L m)*coord x):=by unfold coord;fun_prop
 unfold Y
 rw [source_normalized m hm,Measure.map_map (by fun_prop) hc]
 have he:(fun y:ℝ=>-y)∘(fun x:Space (k m)=>Real.sqrt (L m)*coord x)=
   (fun x:Space (k m)=>Real.sqrt (L m)*coord x)∘(fun x=>-x):=by funext x;simp [coord]
 rw [he,←Measure.map_map hc (by fun_prop),Measure.map_smul,source_direct_neg]
#print axioms source_Y_prob
#print axioms source_Y_fourth
#print axioms source_Y_bounded
#print axioms source_Y_symmetric
end
end LeeYangShellActualY
