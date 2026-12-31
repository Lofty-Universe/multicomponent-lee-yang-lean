import LeeYangHadamardInput
open Filter Finset Set Metric
open scoped Topology
namespace LeeYangEvenPositive
open LeeYangEvenSeries LeeYangWeightGrowth LeeYangAxisSeries LeeYangWeightClosed
noncomputable section
variable {n : ℕ}
theorem source_pos (μ : MeasureTheory.Measure (Fin n→ℝ)) (hμ : μ≠0) (hEven : MeasureTheory.MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : MeasureTheory.Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (u : ℝ) (hu : 0≤u) :
    0<(F μ a0 c (u:ℂ)).re ∧ (F μ a0 c (u:ℂ)).im=0 := by
  have hs := source_summable μ δ c hδ hc hMom a0 u hu
  have he : F μ a0 c (u:ℂ) = ((∑' k, u^k*coeff μ a0 c k):ℝ) := by
    unfold F
    simp_rw [←Complex.ofReal_pow,←Complex.ofReal_mul,mul_comm (coeff μ a0 c _)]
    rw [Complex.ofReal_tsum]
  rw [he]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  have h0 : coeff μ a0 c 0≠0 := by
    intro h
    apply source_positive_zero μ hμ δ c hc hδ hMom a0
    rw [←source_axis_series μ hEven δ c hδ hc hMom a0 0]
    unfold F
    rw [tsum_eq_single 0]
    · simp [h]
    · intro k hk; simp [zero_pow hk]
  have hp := lt_of_le_of_ne (source_coeff_nonneg μ a0 c 0) (Ne.symm h0)
  have hbound := hs.le_tsum 0 (fun k _=>mul_nonneg (pow_nonneg hu _) (source_coeff_nonneg μ a0 c k))
  simp at hbound
  exact hp.trans_le hbound
theorem source_deriv_nonneg (μ : MeasureTheory.Measure (Fin n→ℝ)) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : MeasureTheory.Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (u : ℝ) (hu : 0≤u) :
    0≤(deriv (F μ a0 c) (u:ℂ)).re := by
  let R:=u+1
  have hR:0≤R := by dsimp[R];linarith
  have hs := source_summable μ δ c hδ hc hMom a0 R hR
  have hU : (u:ℂ)∈ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
    dsimp [R];linarith
  have hD := Complex.hasSum_deriv_of_summable_norm (F:=fun k : ℕ=>fun z : ℂ=>(coeff μ a0 c k:ℂ)*z^k) hs
    (fun k=>by fun_prop) (isOpen_ball (x:=0) (ε:=R)) (fun k w hw=>by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (source_coeff_nonneg μ a0 c k),norm_pow]
      have hn : ‖w‖≤R := by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp hw).le
      rw [mul_comm]
      gcongr
      exact source_coeff_nonneg μ a0 c k) hU
  have hRe := Complex.hasSum_re hD
  have hnon (k:ℕ) : 0≤(deriv (fun z:ℂ=>(coeff μ a0 c k:ℂ)*z^k) (u:ℂ)).re := by
    rw [deriv_const_mul_field,deriv_pow_field]
    simp only [←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (source_coeff_nonneg μ a0 c k) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu _))
  unfold F
  rw [←hRe.tsum_eq]
  exact tsum_nonneg hnon
#print axioms source_pos
#print axioms source_deriv_nonneg
end
end LeeYangEvenPositive
