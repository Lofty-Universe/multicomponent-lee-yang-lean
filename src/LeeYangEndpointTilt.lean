import LeeYangRadialDirection
import LeeYangShellAmbientTilt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open MeasureTheory ENNReal Set
namespace LeeYangEndpointTilt
open LeeYangWeightGrowth LeeYangRadialDirection
noncomputable section
variable {n:ℕ}

def density (c:ℝ)(x:Fin n→ℝ):ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c*sqNorm x))
def tilt (μ:Measure (Fin n→ℝ))(c:ℝ):Measure (Fin n→ℝ):=μ.withDensity (density c)

theorem source_measurable (c:ℝ):Measurable (density (n:=n) c):=by unfold density sqNorm;fun_prop
theorem source_density_pos (c:ℝ)(x:Fin n→ℝ):density c x ≠ 0 := by
  unfold density
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))

theorem source_tilt_finite (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](c:ℝ)(hc:0≤c):IsFiniteMeasure (tilt μ c):=by
  constructor
  unfold tilt
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ x, (1:ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      unfold density
      have hn:0≤sqNorm x:=Finset.sum_nonneg (fun a _=>sq_nonneg _)
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hn))
    _ < ∞ := by simp [measure_lt_top]

theorem source_tilt_ne_zero (μ:Measure (Fin n→ℝ))(hμ:μ≠0)(c:ℝ):tilt μ c≠0:=by
  intro hz
  have h0 : (μ.withDensity (density c)) univ=0 := by rw [show μ.withDensity (density c)=0 from hz];simp
  have hh := (withDensity_apply_eq_zero (source_measurable c)).mp h0
  have he : {x:Fin n→ℝ | density c x≠0}=univ := by ext x; simp [source_density_pos c x]
  rw [he,univ_inter] at hh
  exact hμ (Measure.measure_univ_eq_zero.mp hh)

theorem source_tilt_radial (μ:Measure (Fin n→ℝ))(hRad:radial μ)(c:ℝ):radial (tilt μ c):=by
  intro L
  let f : (Fin n→ℝ)→(Fin n→ℝ):=fun x=>WithLp.ofLp (L (WithLp.toLp 2 x))
  have hp:=hRad L
  change MeasurePreserving f (tilt μ c) (tilt μ c)
  refine ⟨hp.measurable,?_⟩
  have he : density c ∘ f = density c := by
    funext x
    unfold density
    have hx : sqNorm (f x)=sqNorm x:=by rw [LeeYangRadialDirection.source_sqNorm,LeeYangRadialDirection.source_sqNorm]; simp [f]
    simp only [Function.comp_apply,hx]
  unfold tilt
  conv_lhs => rw [←he]
  rw [LeeYangShellAmbientTilt.source_density_map μ f hp.measurable _ (source_measurable c),hp.map_eq]

theorem source_tilt_moment_iff (μ:Measure (Fin n→ℝ))(c d:ℝ):
    Integrable (fun x=>Real.exp (d*sqNorm x)) (tilt μ c) ↔
    Integrable (fun x=>Real.exp ((d-c)*sqNorm x)) μ := by
  unfold tilt
  rw [integrable_withDensity_iff_integrable_smul' (source_measurable c) (ae_of_all _ (fun x=>by unfold density; exact ENNReal.ofReal_lt_top))]
  have he : (fun x:Fin n→ℝ=>(density c x).toReal • Real.exp (d*sqNorm x))=
      fun x=>Real.exp ((d-c)*sqNorm x):=by
    funext x
    unfold density
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,←Real.exp_add]
    congr 1
    ring
  rw [he]

theorem source_tilt_transform (μ:Measure (Fin n→ℝ))(c:ℝ)(a0:Fin n)(t:ℂ):
  transform (tilt μ c) a0 0 t=transform μ a0 c t := by
  unfold transform tilt
  rw [integral_withDensity_eq_integral_toReal_smul (source_measurable c) (ae_of_all _ (fun x=>by unfold density;exact ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    unfold density axis
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp, ←Complex.exp_add]
    congr 1
    push_cast
    ring)

#print axioms source_tilt_finite
#print axioms source_tilt_ne_zero
#print axioms source_tilt_radial
#print axioms source_tilt_moment_iff
#print axioms source_tilt_transform
end
end LeeYangEndpointTilt
