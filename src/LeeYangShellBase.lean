import LeeYangShellCoordinates
import LeeYangShellActualAnalytic
import LeeYangShellActualY
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellBase
open LeeYangSphereBallSlice LeeYangShellActualSphere LeeYangShellAmbientTilt LeeYangShellAmbientProbability LeeYangShellRadial LeeYangShellCoordinates LeeYangShellActualAnalytic LeeYangShellFreeMeasure LeeYangShellActualY
open LeeYangShellMomentFinal (L)
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection LeeYangBoundedPMGF
noncomputable section
abbrev N (m:ℕ):=2*k m+3
def base (m:ℕ):Measure (Fin (N m)→ℝ):=(ν m).map (coords (k m))
theorem source_prob (m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (base m):=by
  letI:=source_ν_prob m hm
  exact Measure.isProbabilityMeasure_map (source_meas _).aemeasurable
theorem source_radial (m:ℕ):radial (base m):=by
  intro e
  let e' : Space (k m)≃ₗᵢ[ℝ] Space (k m) := (coordEquiv (k m)).trans (e.trans (coordEquiv (k m)).symm)
  have hme : Measurable (fun x : Fin (N m)→ℝ=>WithLp.ofLp (e (WithLp.toLp 2 x))) := by fun_prop
  refine ⟨hme,?_⟩
  unfold base
  rw [Measure.map_map hme (source_meas _)]
  have he : (fun x : Fin (N m)→ℝ=>WithLp.ofLp (e (WithLp.toLp 2 x))) ∘ coords (k m) = coords (k m) ∘ e' := by
    funext x
    simp [coords,e',LinearIsometryEquiv.trans_apply]
  rw [he,←Measure.map_map (source_meas _) e'.continuous.measurable,source_ν_rotation]
theorem source_support (m:ℕ)(hm:1000000≤m):∀ᵐ x∂base m,sqNorm x≤1:=by
  unfold base
  rw [ae_map_iff (source_meas _).aemeasurable (by exact measurableSet_le (by unfold sqNorm;fun_prop) measurable_const)]
  filter_upwards [source_ν_support m hm] with x hx
  rw [source_norm]
  rw [mem_closedBall_zero_iff] at hx
  nlinarith [norm_nonneg x]
theorem source_free_eq (m:ℕ)(t:ℂ):
    mgf (freeProjection m) t=((freeRaw m univ).toReal⁻¹:ℂ)*transform (base m) (0:Fin (N m)) (L m) t:=by
  unfold mgf freeProjection free
  rw [integral_map (show Measurable (coord:Space (k m)→ℝ) by unfold coord;fun_prop).aemeasurable (by fun_prop),integral_smul_measure]
  unfold freeRaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  unfold transform base
  rw [integral_map (source_meas _).aemeasurable (by unfold axis sqNorm;fun_prop),ENNReal.toReal_inv]
  rw [Complex.real_smul,Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    simp only [axis,source_coord,source_norm,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring)
def part (m:ℕ)(t:ℂ):ℂ:=∫x,Complex.exp (((k m:ℝ)*x 0^2-cstar m*sqNorm x:ℝ)+(t*x 0))∂base m
theorem source_Y_eq (m:ℕ)(t:ℂ):
    mgf (Y m) t=((interacting m univ).toReal⁻¹:ℂ)*part m ((Real.sqrt (L m):ℝ)*t):=by
  unfold mgf Y
  rw [integral_map (show Measurable (fun x:Space (k m)=>Real.sqrt (L m)*coord x) by unfold coord;fun_prop).aemeasurable (by fun_prop),integral_smul_measure]
  unfold interacting
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold U coord;fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  unfold part base
  rw [integral_map (source_meas _).aemeasurable (by unfold sqNorm;fun_prop),ENNReal.toReal_inv]
  rw [Complex.real_smul,Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    simp only [U,source_coord,source_norm,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring)
theorem source_interacting_mass (m:ℕ)(hm:1000000≤m):interacting m univ≠0∧interacting m univ≠∞:=by
  rw [source_interacting,Measure.smul_apply,smul_eq_mul]
  exact ⟨mul_ne_zero (by simp [source_νraw_finite m hm]) (source_direct_mass m hm).1,ENNReal.mul_ne_top (by simp [source_νraw_pos m hm]) (source_direct_mass m hm).2⟩
#print axioms source_prob
#print axioms source_radial
#print axioms source_support
#print axioms source_free_eq
#print axioms source_Y_eq
#print axioms source_interacting_mass
end
end LeeYangShellBase
