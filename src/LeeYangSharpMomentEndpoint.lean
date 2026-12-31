import LeeYangWeightGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open MeasureTheory Finset
open scoped ENNReal
namespace LeeYangSharpMomentEndpoint
open LeeYangWeightGrowth
noncomputable section

/-- The actual (unnormalized) Gaussian measure used in the proposed example. -/
def gaussianTilt {n : ℕ} (β : ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-β * sqNorm x)))

theorem sqNorm_continuous {n : ℕ} : Continuous (sqNorm (n:=n)) := by
  unfold sqNorm
  fun_prop

theorem source_volume_univ {n : ℕ} (hn : 0 < n) :
    (volume : Measure (Fin n → ℝ)) Set.univ = ⊤ := by
  rw [MeasureTheory.volume_pi, Measure.pi_univ]
  simp [hn.ne']

/-- The exact β-moment of the Gaussian witness in proof (c) is infinite,
    since the two exponentials cancel and positive-dimensional volume is infinite. -/
theorem source_endpoint_moment {n : ℕ} (hn : 0 < n) (β : ℝ) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (β * sqNorm x)) ∂gaussianTilt β) = ⊤ := by
  unfold gaussianTilt
  rw [lintegral_withDensity_eq_lintegral_mul]
  · have heq : (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (-β * sqNorm x)) *
        ENNReal.ofReal (Real.exp (β * sqNorm x))) = fun _ => (1 : ℝ≥0∞) := by
      funext x
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      rw [show -β * sqNorm x + β * sqNorm x = 0 by ring]
      simp
    change (∫⁻ a : Fin n → ℝ, ENNReal.ofReal (Real.exp (-β * sqNorm a)) * ENNReal.ofReal (Real.exp (β * sqNorm a)) ∂volume) = ⊤
    rw [heq, lintegral_const, one_mul, source_volume_univ hn]
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul sqNorm_continuous)).measurable
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul sqNorm_continuous)).measurable

/-- Consequently the source's finite moment hypothesis at the endpoint is false for its witness. -/
theorem source_fails_endpoint_hypothesis {n : ℕ} (hn : 0 < n) (β : ℝ) :
    ¬ Integrable (fun x : Fin n → ℝ => Real.exp (β * sqNorm x)) (gaussianTilt β) := by
  intro h
  have hh := h.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hh
  have heq : (fun x : Fin n → ℝ => ‖Real.exp (β * sqNorm x)‖ₑ) =
       fun x => ENNReal.ofReal (Real.exp (β * sqNorm x)) := by
    funext x
    rw [Real.enorm_eq_ofReal (Real.exp_nonneg _)]
  rw [heq, source_endpoint_moment hn β] at hh
  exact (lt_irrefl (⊤ : ℝ≥0∞)) hh

#print axioms source_endpoint_moment
#print axioms source_fails_endpoint_hypothesis
end
end LeeYangSharpMomentEndpoint
