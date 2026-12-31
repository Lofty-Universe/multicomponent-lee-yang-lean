import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Filter Set
open scoped Topology
namespace LeeYangUniformDCT
theorem source_uniform {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → H → Ω → ℂ) (f : H → Ω → ℂ) (S : Set H) (M : Ω → ℝ)
    (hM : Integrable M μ)
    (hF : ∀ n h, h ∈ S → AEStronglyMeasurable (F n h) μ)
    (hf : ∀ h, h ∈ S → AEStronglyMeasurable (f h) μ)
    (hbound : ∀ n h x, h ∈ S → ‖F n h x‖ ≤ M x)
    (hfb : ∀ h x, h ∈ S → ‖f h x‖ ≤ M x)
    (hconv : ∀ x, TendstoUniformlyOn (fun n h => F n h x) (fun h => f h x) atTop S) :
    TendstoUniformlyOn (fun n h => ∫ x, F n h x ∂μ) (fun h => ∫ x, f h x ∂μ) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra! hc
  rw [frequently_atTop] at hc
  choose n hn y hy hbad using hc
  have hnt : Tendsto n atTop atTop := tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b, fun k hk => hk.trans (hn k)⟩)
  have hm : ∀ k, AEStronglyMeasurable (fun x => F (n k) (y k) x - f (y k) x) μ := fun k => (hF _ _ (hy k)).sub (hf _ (hy k))
  have hb : ∀ k, ∀ᵐ x ∂μ, ‖F (n k) (y k) x - f (y k) x‖ ≤ 2 * M x :=
    fun k => ae_of_all _ (fun x => (norm_sub_le _ _).trans (by linarith [hbound (n k) (y k) x (hy k), hfb (y k) x (hy k)]))
  have hl : ∀ᵐ x ∂μ, Tendsto (fun k => F (n k) (y k) x - f (y k) x) atTop (𝓝 0) := ae_of_all _ (by
    intro x
    rw [Metric.tendsto_nhds]
    intro η hη
    have h := (Metric.tendstoUniformlyOn_iff.mp (hconv x)) η hη
    filter_upwards [hnt.eventually h] with k hk
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hk _ (hy k))
  have hD := tendsto_integral_of_dominated_convergence (fun x => 2*M x) hm (hM.const_mul 2) hb hl
  simp only [integral_zero] at hD
  have he : ∀ k, (∫ x, F (n k) (y k) x - f (y k) x ∂μ) = (∫ x, F (n k) (y k) x ∂μ) - ∫ x, f (y k) x ∂μ := by
    intro k
    apply integral_sub
    · exact hM.mono' (hF _ _ (hy k)) (ae_of_all _ (fun x => hbound _ _ x (hy k)))
    · exact hM.mono' (hf _ (hy k)) (ae_of_all _ (fun x => hfb _ x (hy k)))
  simp_rw [he] at hD
  have hh := (Metric.tendsto_nhds.mp hD) ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp hh
  have ht := hk k le_rfl
  rw [dist_zero_right, ← dist_eq_norm, dist_comm] at ht
  exact (not_lt_of_ge (hbad k)) ht
#print axioms source_uniform
end LeeYangUniformDCT

