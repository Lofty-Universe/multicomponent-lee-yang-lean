import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
open Filter Set Metric
open scoped Topology
namespace LeeYangHurwitz
theorem source_hurwitz (p : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hp : ∀ n, Differentiable ℂ (p n))
    (hlim : TendstoLocallyUniformly p f atTop)
    (U : Set ℂ) (hU : IsOpen U) (hnz : ∀ n z, z∈U → p n z ≠ 0)
    (w : ℂ) (hw : f w ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  have hd : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.mpr hlim).differentiableOn (Eventually.of_forall (fun n => (hp n).differentiableOn)) isOpen_univ
  intro z hz hfz
  have hA := hd.analyticAt z
  have hne : ¬∀ᶠ x in 𝓝 z, f x=0 := by
    intro h
    have hh := (hd.differentiableOn (s := univ)).analyticOnNhd isOpen_univ
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) h
    exact hw (he (mem_univ w))
  have hiso := hA.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  have hmem : ∀ᶠ y in 𝓝 z, y∈U := hU.mem_nhds hz
  obtain ⟨r,hr,hR,hI⟩ : ∃ r > 0, closedBall z r ⊆ U ∧ ∀ y ∈ closedBall z r, y ≠ z → f y ≠ 0 := by
    obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (hmem.and (eventually_nhdsWithin_iff.mp hiso))
    exact ⟨r,hr,fun y hy => (hh hy).1,fun y hy hn => (hh hy).2 (by simpa using hn)⟩
  have hs : ∀ y ∈ sphere z r, f y ≠ 0 := fun y hy => hI y (sphere_subset_closedBall hy) (ne_of_mem_sphere hy hr.ne')
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere z r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le) (continuous_norm.comp_continuousOn hd.continuous.continuousOn)
  let δ := ‖f v‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hs v hv)
  have hl := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) (closedBall z r) (isCompact_closedBall z r)
  have hclose := (Metric.tendstoUniformlyOn_iff.mp hl) (δ/3) (by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hclose
  have hmz : ‖p m z‖ < δ/3 := by
    have h := hm m le_rfl z (mem_closedBall_self hr.le)
    simpa [hfz,dist_comm] using h
  have hbound : ∀ y∈sphere z r, ‖(p m y)⁻¹‖ ≤ 2/δ := by
    intro y hy
    have hc := hm m le_rfl y (sphere_subset_closedBall hy)
    rw [dist_eq_norm] at hc
    have hnorm : δ ≤ ‖f y‖ := hmin hy
    have hlow : δ/2 ≤ ‖p m y‖ := by
      have ht := norm_sub_norm_le (f y) (p m y)
      linarith
    rw [norm_inv]
    have hnn : 0 < ‖p m y‖ := lt_of_lt_of_le (by positivity) hlow
    apply (inv_le_iff_one_le_mul₀ hnn).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hδ).2
    nlinarith
  have hinv : DiffContOnCl ℂ (fun y => (p m y)⁻¹) (ball z r) := by
    constructor
    · apply (hp m).differentiableOn.inv
      exact fun y hy => hnz m y (hR (ball_subset_closedBall hy))
    · rw [closure_ball z hr.ne']
      exact (hp m).continuous.continuousOn.inv₀ (fun y hy => hnz m y (hR hy))
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x:=z) (r:=r)) hinv (fun y hy => hbound y (frontier_ball_subset_sphere hy)) (subset_closure (mem_ball_self hr))
  rw [norm_inv] at H
  have hnn : 0 < ‖p m z‖ := norm_pos_iff.mpr (hnz m z hz)
  have hh := (inv_le_iff_one_le_mul₀ hnn).mp H
  rw [div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hδ).mp hh
  nlinarith
#print axioms source_hurwitz
end LeeYangHurwitz

