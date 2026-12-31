import LeeYangSharpMomentEndpoint
import LeeYangRadialDirection
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Finset
open scoped ENNReal
namespace LeeYangSharpGaussianBelow
open LeeYangWeightGrowth LeeYangSharpMomentEndpoint LeeYangRadialDirection
noncomputable section

theorem source_density_measurable {n:ℕ} (β:ℝ) :
    Measurable (fun x:Fin n→ℝ => ENNReal.ofReal (Real.exp (-β*sqNorm x))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul sqNorm_continuous)).measurable

theorem source_gaussian_integrable {n:ℕ} (δ:ℝ) (hδ:0<δ) :
    Integrable (fun x:Fin n→ℝ => Real.exp (-δ*sqNorm x)) := by
  have h := Integrable.fintype_prod (ι:=Fin n)
    (μ:= fun _=> (volume:Measure ℝ))
    (f:= fun _ (t:ℝ)=>Real.exp (-δ*t^2)) (fun _=>integrable_exp_neg_mul_sq hδ)
  rw [show (fun x : Fin n → ℝ => Real.exp (-δ*sqNorm x)) =
    (fun x => ∏ i, Real.exp (-δ*x i^2)) by
      funext x
      rw [←Real.exp_sum]
      congr 1
      simp [sqNorm,Finset.mul_sum]]
  exact h

/-- Every smaller positive Gaussian moment is finite. -/
theorem source_below_moment {n:ℕ} (γ β:ℝ) (hγ:γ<β) :
    Integrable (fun x:Fin n→ℝ=>Real.exp (γ*sqNorm x)) (gaussianTilt β) := by
  unfold gaussianTilt
  rw [integrable_withDensity_iff (source_density_measurable β) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have H := source_gaussian_integrable (n:=n) (β-γ) (sub_pos.mpr hγ)
  rw [show (fun x : Fin n → ℝ => Real.exp (γ*sqNorm x) *
      (ENNReal.ofReal (Real.exp (-β*sqNorm x))).toReal) =
      (fun x => Real.exp (-(β-γ)*sqNorm x)) by
      funext x
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),←Real.exp_add]
      congr 1
      ring]
  exact H

/-- The tilted volume transform is exactly a nonzero complex Gaussian integral. -/
theorem source_axis_gaussian {n:ℕ} (β c:ℝ) (hβ:0<β) (hc:0≤c) (a0:Fin n) (t:ℂ) :
    transform (gaussianTilt β) a0 c t =
      (Real.pi / ((β+c):ℂ)) ^ ((n:ℂ)/2) * Complex.exp (t^2/(4*((β+c):ℂ))) := by
  unfold transform gaussianTilt
  rw [integral_withDensity_eq_integral_toReal_smul (source_density_measurable β)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have hg : 0 < (((β+c):ℝ):ℂ).re := by simpa using add_pos_of_pos_of_nonneg hβ hc
  rw [show (fun x:Fin n→ℝ => (ENNReal.ofReal (Real.exp (-β*sqNorm x))).toReal • axis a0 c t x) =
      (fun x => Complex.exp (-(((β+c):ℝ):ℂ) * ∑i,(x i:ℂ)^2 + ∑i,(if i=a0 then t else 0)*(x i:ℂ))) by
        funext x
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp, axis,
          ←Complex.exp_add]
        congr 1
        have hlin : (∑ i : Fin n, (if i=a0 then t else 0)*(x i:ℂ)) = t*(x a0:ℂ) := by
          rw [sum_eq_single a0]
          · simp
          · intro i hi hne; simp [hne]
          · simp
        rw [hlin]
        simp [sqNorm,Complex.ofReal_sum]
        ring]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hg (fun i=>if i=a0 then t else 0)]
  rw [sum_eq_single a0]
  · simp
  · intro i hi hne; simp [hne]
  · simp

theorem source_all_LY {n:ℕ} (β:ℝ) (hβ:0<β) (a0:Fin n) :
    ∀ c:ℝ,0≤c→∀ t:ℂ,transform (gaussianTilt β) a0 c t ≠ 0 := by
  intro c hc t
  rw [source_axis_gaussian β c hβ hc]
  apply mul_ne_zero
  · apply Complex.cpow_ne_zero_iff.mpr
    left
    have ht : (β+c:ℂ) ≠ 0 := by exact_mod_cast (add_pos_of_pos_of_nonneg hβ hc).ne'
    exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) ht
  · exact Complex.exp_ne_zero _

/-- The unnormalized Gaussian is a finite, nonzero positive measure. -/
theorem source_finite {n:ℕ} (β:ℝ) (hβ:0<β) : IsFiniteMeasure (gaussianTilt (n:=n) β) := by
  have h := source_below_moment (n:=n) 0 β hβ
  simp only [zero_mul, Real.exp_zero] at h
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp h

theorem source_nonzero {n:ℕ} (β:ℝ) (hβ:0<β) (a0:Fin n) : gaussianTilt (n:=n) β ≠ 0 := by
  intro h
  have hh := source_all_LY β hβ a0 0 le_rfl 0
  apply hh
  rw [h]
  simp [transform]

/-- Radiality proved for the original Pi-coordinate measure via the volume-preserving
    Euclidean-space isometry and preservation of the exact quadratic density. -/
theorem source_radial {n:ℕ} (β:ℝ) : radial (gaussianTilt (n:=n) β) := by
  intro L
  let f : (Fin n→ℝ) → (Fin n→ℝ) := fun x=>WithLp.ofLp (L (WithLp.toLp 2 x))
  have hMP : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp
      (L.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n)))
  refine ⟨hMP.measurable, ?_⟩
  change (gaussianTilt (n:=n) β).map f = gaussianTilt β
  ext s hs
  rw [Measure.map_apply hMP.measurable hs]
  unfold gaussianTilt
  rw [withDensity_apply _ (hMP.measurable hs), withDensity_apply _ hs]
  have heq (x:Fin n→ℝ) : sqNorm (f x) = sqNorm x := by
    unfold f
    rw [source_sqNorm,source_sqNorm]
    simp
  have h := hMP.setLIntegral_comp_preimage hs (source_density_measurable β)
  simp_rw [heq] at h
  exact h

theorem source_LY_absolute {n:ℕ} (β:ℝ) (hβ:0<β) (a0:Fin n) (c:ℝ) (hc:0≤c) (t:ℂ) :
    Integrable (axis a0 c t) (gaussianTilt β) ∧ transform (gaussianTilt β) a0 c t ≠ 0 := by
  refine ⟨source_axis_integrable (gaussianTilt β) (β/2) c hc (by positivity)
    (source_below_moment (β/2) β (by linarith)) a0 t, source_all_LY β hβ a0 c hc t⟩

#print axioms source_finite
#print axioms source_nonzero
#print axioms source_radial
#print axioms source_LY_absolute
#print axioms source_below_moment
#print axioms source_axis_gaussian
#print axioms source_all_LY
end
end LeeYangSharpGaussianBelow
