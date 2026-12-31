import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
open Filter Set Metric
open scoped Topology
namespace LeeYangFrechetLimit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
theorem source_derivative_bound (g : E → ℂ) (hg : Differentiable ℂ g) (x : E) (R ε : ℝ)
    (hx : ‖x‖ ≤ R) (hb : ∀ y, ‖y‖ ≤ R+1 → ‖g y‖ ≤ ε) :
    ‖fderiv ℂ g x‖ ≤ 2*ε := by
  have hmap : MapsTo g (ball x 1) (closedBall (g x) (2*ε)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    have hyn : ‖y‖ ≤ R+1 := by
      have hd := mem_ball.mp hy
      rw [dist_eq_norm] at hd
      have ht := norm_sub_norm_le y x
      linarith
    exact (norm_sub_le _ _).trans (by linarith [hb y hyn,hb x (by linarith)])
  simpa using Complex.norm_fderiv_le_div_of_mapsTo_ball hg.differentiableOn hmap (by norm_num : 0 < (1 : ℝ))
theorem source_derivative_cauchy (p : ℕ → E → ℂ) (f : E → ℂ) (hp : ∀ n,Differentiable ℂ (p n))
    (hlim : TendstoLocallyUniformly p f atTop) (R ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (m n : ℕ), m ≥ N → n ≥ N → ∀ x, ‖x‖ ≤ R → ‖fderiv ℂ (p m) x - fderiv ℂ (p n) x‖ ≤ ε := by
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) (closedBall (0:E) (R+1)) (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hU) (ε/4) (by positivity))
  refine ⟨N,?_⟩
  intro m n hm hn x hx
  have hb (y : E) (hy : ‖y‖ ≤ R+1) : ‖p m y-p n y‖ ≤ ε/2 := by
    have hy' : y ∈ closedBall (0:E) (R+1) := by simpa [mem_closedBall,dist_eq_norm] using hy
    have hm' := hN m hm y hy'
    have hn' := hN n hn y hy'
    rw [dist_comm,dist_eq_norm] at hm'
    rw [dist_eq_norm] at hn'
    calc
      _ ≤ ‖p m y-f y‖+‖f y-p n y‖ := by simpa only [sub_add_sub_cancel] using (norm_add_le (p m y-f y) (f y-p n y))
      _ ≤ _ := by linarith
  have ht := source_derivative_bound (fun y=>p m y-p n y) ((hp m).sub (hp n)) x R (ε/2) hx hb
  change ‖fderiv ℂ (p m-p n) x‖ ≤ 2*(ε/2) at ht
  rw [fderiv_sub (hp m x) (hp n x)] at ht
  linarith
theorem source_entire (p : ℕ → E → ℂ) (f : E → ℂ) (hp : ∀ n,Differentiable ℂ (p n))
    (hlim : TendstoLocallyUniformly p f atTop) : Differentiable ℂ f := by
  have hc (x : E) : CauchySeq (fun n => fderiv ℂ (p n) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := source_derivative_cauchy p f hp hlim ‖x‖ (ε/2) (by positivity)
    exact ⟨N,fun m hm n hn => (by rw [dist_eq_norm]; exact (hN m n hm hn x le_rfl).trans_lt (by linarith))⟩
  choose D hD using fun x : E => cauchySeq_tendsto_of_complete (hc x)
  have hDu : TendstoLocallyUniformly (fun n x => fderiv ℂ (p n) x) D atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R,hR⟩ := (hK.bddAbove_image continuous_norm.continuousOn : BddAbove (norm '' K))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := source_derivative_cauchy p f hp hlim R (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with m hm x hx
    have hT : Tendsto (fun n => fderiv ℂ (p n) x-fderiv ℂ (p m) x) atTop (𝓝 (D x-fderiv ℂ (p m) x)) := (hD x).sub tendsto_const_nhds
    have hbd : ‖D x-fderiv ℂ (p m) x‖ ≤ ε/2 :=
      le_of_tendsto hT.norm (by filter_upwards [eventually_ge_atTop N] with n hn; exact hN n m hn hm x (hR (mem_image_of_mem norm hx)))
    rw [dist_eq_norm]
    exact hbd.trans_lt (by linarith)
  intro x
  have h := hasFDerivAt_of_tendstoLocallyUniformlyOn (s:=univ) isOpen_univ (tendstoLocallyUniformlyOn_univ.mpr hDu)
    (fun n y _=>(hp n y).hasFDerivAt) (fun y _=>((tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) {y} isCompact_singleton).tendsto_at (mem_singleton y)) (mem_univ x)
  exact h.differentiableAt
#print axioms source_derivative_bound
#print axioms source_derivative_cauchy
#print axioms source_entire
end LeeYangFrechetLimit
