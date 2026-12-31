import LeeYangWeightGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral
import LeeYangUniformDCT
import LeeYangHurwitz
open MeasureTheory Filter Set Metric Finset
open scoped Topology
namespace LeeYangWeightClosed
open LeeYangWeightGrowth
noncomputable section
variable {n : ℕ}
theorem source_entire (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hc : 0≤c) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) :
    Differentiable ℂ (transform μ a0 c) := by
  intro t
  let B := ‖t‖+2
  let bound := fun x : Fin n→ℝ => Real.exp (B^2/(4*δ))*Real.exp (δ*sqNorm x)
  let F := fun (z:ℂ) (x:Fin n→ℝ) => axis a0 c z x
  let F' := fun (z:ℂ) (x:Fin n→ℝ) => (x a0:ℂ)*axis a0 c z x
  have hb : Integrable bound μ := hMom.const_mul _
  have hderiv : ∀ x z, HasDerivAt (fun z=>F z x) (F' z x) z := by
    intro x z
    unfold F F' axis
    have hbase : HasDerivAt (fun t:ℂ=>t*(x a0:ℂ)-(c*sqNorm x:ℝ)) (x a0:ℂ) z := by
      simpa only [id,one_mul] using (((hasDerivAt_id z).mul_const (x a0:ℂ)).sub_const ((c*sqNorm x:ℝ):ℂ))
    simpa only [mul_comm] using hbase.cexp
  have hbound : ∀ᵐ x ∂μ, ∀ z ∈ ball t 1, ‖F' z x‖ ≤ bound x := ae_of_all _ (by
    intro x z hz
    have hz' : ‖z‖≤‖t‖+1 := by
      rw [mem_ball,dist_eq_norm] at hz
      linarith [norm_sub_norm_le z t]
    unfold F' axis bound
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ ≤ Real.exp |x a0| * Real.exp (z.re*x a0-c*sqNorm x) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |x a0|]) (Real.exp_pos _).le
      _ = Real.exp (|x a0|+(z.re*x a0-c*sqNorm x)) := by rw [Real.exp_add]
      _ ≤ _ := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlin : z.re*x a0 ≤ ‖z‖ * |x a0| := by
          calc
            _≤|z.re*x a0| := le_abs_self _
            _=|z.re| * |x a0| := abs_mul _ _
            _≤_ := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _)
        have hn : 0≤sqNorm x := sum_nonneg (fun a _=>sq_nonneg _)
        have hx : (x a0)^2≤sqNorm x := single_le_sum (fun a _=>sq_nonneg _) (mem_univ a0)
        have hy := source_scalar_bound δ B |x a0| hδ
        rw [sq_abs] at hy
        dsimp [B] at *
        nlinarith [mul_nonneg hc hn,mul_le_mul_of_nonneg_left hx hδ.le,mul_le_mul_of_nonneg_right hz' (abs_nonneg (x a0))])
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ball t 1) (F:=F) (F':=F') (ball_mem_nhds _ zero_lt_one)
      (Eventually.of_forall (fun z => (source_axis_integrable μ δ c hc hδ hMom a0 z).aestronglyMeasurable))
      (source_axis_integrable μ δ c hc hδ hMom a0 t)
      (show AEStronglyMeasurable (F' t) μ by apply Continuous.aestronglyMeasurable; unfold F' axis sqNorm;fun_prop)
      hbound hb (ae_of_all _ (fun x z _=>hderiv x z))
  exact hi.2.differentiableAt
theorem source_positive_zero (μ : Measure (Fin n→ℝ)) (hμ: μ ≠ 0) (δ c : ℝ) (hc : 0≤c) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) :
    transform μ a0 c 0 ≠ 0 := by
  have hR : Integrable (fun x=>Real.exp (-(c*sqNorm x))) μ := by
    have hI := (source_axis_integrable μ δ c hc hδ hMom a0 0).norm
    simp only [axis,zero_mul,zero_sub,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,neg_mul] at hI
    exact hI
  have hp : 0 < ∫x,Real.exp (-(c*sqNorm x)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x=>(Real.exp_pos _).le) hR]
    have he : Function.support (fun x : Fin n→ℝ=>Real.exp (-(c*sqNorm x))) = Set.univ := by ext x; simp
    rw [he]
    exact pos_iff_ne_zero.mpr (fun h=>hμ (Measure.measure_univ_eq_zero.mp h))
  unfold transform axis
  simp only [zero_mul,zero_sub,←Complex.ofReal_neg,←Complex.ofReal_exp,integral_complex_ofReal,neg_mul]
  exact Complex.ofReal_ne_zero.mpr hp.ne'
theorem source_closed (μ : Measure (Fin n→ℝ)) (hμ: μ ≠ 0) (δ : ℝ) (hδ : 0<δ) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n)
    (c : ℕ→ℝ) (C : ℝ) (hc : ∀ m,0≤c m) (hC : 0≤C) (hlim : Tendsto c atTop (𝓝 C))
    (hnz : ∀ m t, t.re≠0→transform μ a0 (c m) t ≠ 0) :
    ∀ t, t.re≠0→transform μ a0 C t≠0 := by
  have hloc : TendstoLocallyUniformly (fun m=>transform μ a0 (c m)) (transform μ a0 C) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨H,hH⟩ := (hK.bddAbove_image continuous_norm.continuousOn : BddAbove (norm '' K))
    let R:=max H 0
    have hR : ∀ z∈K, ‖z‖≤R := fun z hz=>(hH (mem_image_of_mem norm hz)).trans (le_max_left _ _)
    let M:=fun x : Fin n→ℝ=>Real.exp (R^2/(4*δ))*Real.exp (δ*sqNorm x)
    unfold transform
    apply LeeYangUniformDCT.source_uniform _ _ _ K M (hMom.const_mul _)
    · intro m h hh; exact (source_axis_integrable μ δ (c m) (hc m) hδ hMom a0 h).aestronglyMeasurable
    · intro h hh; exact (source_axis_integrable μ δ C hC hδ hMom a0 h).aestronglyMeasurable
    · intro m h x hh
      refine (source_axis_norm a0 (c m) δ (hc m) hδ h x).trans ?_
      unfold M
      gcongr
      exact hR h hh
    · intro h x hh
      refine (source_axis_norm a0 C δ hC hδ h x).trans ?_
      unfold M
      gcongr
      exact hR h hh
    · intro x
      have hu : UniformContinuousOn (fun z : ℂ×ℝ => axis a0 z.2 z.1 x) (K ×ˢ Icc (C-1) (C+1)) :=
        (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous (by unfold axis;fun_prop)
      have ht : TendstoUniformlyOn (fun m z=> (z,c m)) (fun z=>(z,C)) atTop K := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with m hm z hz
        simpa [Prod.dist_eq,dist_comm] using hm
      have hI : ∀ᶠ m in atTop, c m∈Icc (C-1) (C+1) := hlim.eventually (Icc_mem_nhds (by linarith) (by linarith))
      have hF : ∀ᶠ m in atTop, ∀ z∈K, (z,c m) ∈ K ×ˢ Icc (C-1) (C+1) := by
        filter_upwards [hI] with m hm z hz
        exact ⟨hz,hm⟩
      have hG : ∀ z∈K, (z,C) ∈ K ×ˢ Icc (C-1) (C+1) := fun z hz=>⟨hz,by constructor <;> linarith⟩
      exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hF hG hu ht
  have hOpen : IsOpen {t:ℂ|t.re≠0} := isOpen_ne_fun Complex.continuous_re continuous_const
  exact LeeYangHurwitz.source_hurwitz _ _ (fun m=>source_entire μ δ (c m) (hc m) hδ hMom a0) hloc _ hOpen hnz 0 (source_positive_zero μ hμ δ C hC hδ hMom a0)
#print axioms source_entire
#print axioms source_positive_zero
#print axioms source_closed
end
end LeeYangWeightClosed
