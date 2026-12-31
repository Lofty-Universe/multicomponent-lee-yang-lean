import LeeYangEvenSeries
open MeasureTheory Finset
namespace LeeYangAxisSeries
open LeeYangWeightGrowth LeeYangEvenSeries
noncomputable section
variable {n : ℕ}
theorem source_even (μ : Measure (Fin n→ℝ)) (hEven : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ) (a0 : Fin n) (c : ℝ) (t : ℂ) :
    transform μ a0 c (-t)=transform μ a0 c t := by
  have he (x : Fin n→ℝ) : axis a0 c t (-x)=axis a0 c (-t) x := by
    unfold axis sqNorm
    simp [Pi.neg_apply,neg_sq,mul_neg,neg_mul]
  unfold transform
  conv_rhs => rw [←hEven.map_eq, integral_map hEven.measurable.aemeasurable (show Continuous (axis a0 c t) by unfold axis sqNorm;fun_prop).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun x=> (he x).symm))
theorem source_cosh_integral (μ : Measure (Fin n→ℝ)) (hEven : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (t : ℂ) :
    transform μ a0 c t = ∫x, Complex.cosh (t*(x a0:ℂ))*Complex.exp (-(c*sqNorm x:ℝ)) ∂μ := by
  have hI := source_axis_integrable μ δ c hc hδ hMom a0 t
  have hJ := source_axis_integrable μ δ c hc hδ hMom a0 (-t)
  have he (x : Fin n→ℝ) : Complex.cosh (t*(x a0:ℂ))*Complex.exp (-(c*sqNorm x:ℝ)) =
      (2:ℂ)⁻¹*(axis a0 c t x + axis a0 c (-t) x) := by
    unfold axis Complex.cosh
    rw [sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,neg_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add hI hJ,←transform,←transform,source_even μ hEven]
  ring
theorem source_axis_series (μ : Measure (Fin n→ℝ)) (hEven : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (t : ℂ) :
    F μ a0 c (t^2) = transform μ a0 c t := by
  let f := fun (k:ℕ) (x:Fin n→ℝ)=> (momentTerm a0 c k x:ℂ)*(t^2)^k
  have hI (k:ℕ) : Integrable (f k) μ := (source_term_integrable μ δ c hδ hc hMom a0 k).ofReal.mul_const _
  have hnorm (k:ℕ) : (∫x,‖f k x‖ ∂μ) = (‖t‖^2)^k*coeff μ a0 c k := by
    unfold f coeff
    simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (source_term_nonneg a0 c k _),norm_pow]
    simp_rw [mul_comm (momentTerm a0 c k _)]
    rw [integral_const_mul]
  have hs : Summable (fun k=>∫ x,‖f k x‖ ∂μ) := by
    simp_rw [hnorm]
    exact source_summable μ δ c hδ hc hMom a0 _ (by positivity)
  have ht := hasSum_integral_of_summable_integral_norm hI hs
  have he (k:ℕ) : (∫ x,f k x ∂μ) = (coeff μ a0 c k:ℂ)*(t^2)^k := by
    unfold f coeff
    rw [integral_mul_const,integral_complex_ofReal]
  simp_rw [he] at ht
  unfold F
  rw [ht.tsum_eq,source_cosh_integral μ hEven δ c hδ hc hMom a0 t]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    have h := ((Complex.hasSum_cosh (t*(x a0:ℂ))).mul_right (Complex.exp (-(c*sqNorm x:ℝ)))).tsum_eq
    have heq : (fun k:ℕ=>f k x) = (fun k:ℕ=>(t*(x a0:ℂ))^(2*k)/(Nat.factorial (2*k):ℂ)*Complex.exp (-(c*sqNorm x:ℝ))) := by
      funext k
      unfold f momentTerm
      push_cast
      rw [mul_pow, pow_mul t 2 k]
      ring
    change (∑' k, f k x) = _
    rw [heq]
    exact h)
#print axioms source_even
#print axioms source_axis_series
end
end LeeYangAxisSeries
