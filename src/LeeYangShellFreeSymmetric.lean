import LeeYangShellActualAnalytic
import LeeYangShellGeneralHadamard
open MeasureTheory Set Metric
namespace LeeYangShellFreeSymmetric
open LeeYangSphereBallSlice LeeYangShellActualSphere LeeYangShellFreeMeasure LeeYangShellWeightedKernel
open LeeYangShellAmbientMixture LeeYangShellAmbientTilt LeeYangShellRadial LeeYangShellActualAnalytic LeeYangShellFreeFunction LeeYangBoundedPMGF
open LeeYangShellGeneralHadamard
noncomputable section
theorem source_radialTilt_rotation (m:ℕ)(a:ℝ)(e:Space (k m)≃ₗᵢ[ℝ]Space (k m)):
 (radialTilt m a).map e=radialTilt m a:=by
 let w:=fun x:Space (k m)=>ENNReal.ofReal (radialW a ‖x‖)
 have hw:Measurable w:=by unfold w radialW;fun_prop
 have he:w∘e=w:=by funext x;simp [w]
 unfold radialTilt
 change ((ambient m).withDensity w).map e=_
 rw [←he,source_density_map _ _ e.continuous.measurable _ hw,source_ambient_radial]
theorem source_free_rotation(m:ℕ)(hm:1000000≤m)(e:Space (k m)≃ₗᵢ[ℝ]Space (k m)):
 (free m).map e=free m:=by
 rw [source_normalize m hm,Measure.map_smul,source_radialTilt_rotation]
theorem source_freeProjection_symm(m:ℕ)(hm:1000000≤m):
 (freeProjection m).map (fun x=>-x)=freeProjection m:=by
 let e:Space (k m)≃ₗᵢ[ℝ]Space (k m):=LinearIsometryEquiv.neg ℝ
 have hc:Measurable (coord:Space (k m)→ℝ):=by unfold coord;fun_prop
 have he:(fun x:ℝ=>-x)∘coord=coord∘e:=by funext x;simp [coord,e]
 unfold freeProjection
 rw [Measure.map_map (by fun_prop) hc,he,←Measure.map_map hc e.continuous.measurable,source_free_rotation m hm]
theorem source_mgf(m:ℕ)(hm:1000000≤m)(t:ℂ):
 mgf (freeProjection m) t=F m (-t^2):=by
 letI:=source_freeProjection_prob m hm
 rw [source_F_P]
 exact LeeYangBoundedPMGF.source_mgf _ 1 (by norm_num) (source_freeProjection_bound m hm) (source_freeProjection_symm m hm) t
theorem source_endpoint(m:ℕ)(hm:1000000≤m)(hHad:LeeYangHadamardGap.OrderOneFactorization)(hGen:OrderHalfInfiniteFactorization):
 ∀t:ℂ,t.re≠0→mgf (freeProjection m) t≠0:=by
 intro t ht hbad
 rw [source_mgf m hm] at hbad
 have hz:=source_actual_free m hm hHad hGen _ hbad
 simp only [pow_two,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,neg_eq_zero] at hz
 have hprod:t.re*t.im=0:=by nlinarith [hz.2]
 have hi:t.im=0:=(mul_eq_zero.mp hprod).resolve_left ht
 rw [hi,mul_zero,sub_zero] at hz
 nlinarith [sq_nonneg t.re]
#print axioms source_endpoint
end
end LeeYangShellFreeSymmetric
