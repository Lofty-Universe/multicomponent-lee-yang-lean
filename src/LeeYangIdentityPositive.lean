import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
open Filter Set Metric
open scoped Topology
namespace LeeYangIdentityPositive
theorem source_identity (f g : ℂ→ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ x : ℝ,0<x→ f x=g x) : f=g := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀:=0) (hf.differentiableOn.analyticOnNhd isOpen_univ) (hg.differentiableOn.analyticOnNhd isOpen_univ)
  by_contra h
  have hn := not_frequently.mp h
  have h' : ∀ᶠ z in 𝓝 (0:ℂ), z≠0→ f z≠g z := by
    simpa [eventually_nhdsWithin_iff] using hn
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h'
  have hx : ((r/2:ℝ):ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith
  exact hr' hx (Complex.ofReal_ne_zero.mpr (by positivity : r/2≠0)) (he (r/2) (by positivity))
#print axioms source_identity
end LeeYangIdentityPositive
