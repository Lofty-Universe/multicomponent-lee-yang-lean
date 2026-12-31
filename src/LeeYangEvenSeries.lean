import LeeYangWeightGrowth
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Finset Filter Set Metric
open scoped Topology
namespace LeeYangEvenSeries
open LeeYangWeightGrowth
noncomputable section
variable {n : ℕ}
def momentTerm (a0 : Fin n) (c : ℝ) (k : ℕ) (x : Fin n→ℝ) : ℝ := (x a0)^(2*k)/(Nat.factorial (2*k):ℝ)*Real.exp (-(c*sqNorm x))
def coeff (μ : Measure (Fin n→ℝ)) (a0 : Fin n) (c : ℝ) (k : ℕ) : ℝ := ∫x, momentTerm a0 c k x ∂μ
def F (μ : Measure (Fin n→ℝ)) (a0 : Fin n) (c : ℝ) (z : ℂ) : ℂ := ∑' k, (coeff μ a0 c k:ℂ)*z^k
theorem source_term_nonneg (a0 : Fin n) (c : ℝ) (k : ℕ) (x : Fin n→ℝ) : 0≤momentTerm a0 c k x := by unfold momentTerm; rw [pow_mul]; positivity
theorem source_coeff_nonneg (μ : Measure (Fin n→ℝ)) (a0 : Fin n) (c : ℝ) (k : ℕ) : 0≤coeff μ a0 c k := integral_nonneg (source_term_nonneg a0 c k)
theorem source_cosh_bound (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (R : ℝ) (hR : 0≤R) (a0 : Fin n) (x : Fin n→ℝ) :
    Real.cosh (Real.sqrt R*|x a0|)*Real.exp (-(c*sqNorm x)) ≤ Real.exp (R/(4*δ))*Real.exp (δ*sqNorm x) := by
  have ht : 0≤Real.sqrt R*|x a0| := by positivity
  have hcos : Real.cosh (Real.sqrt R*|x a0|)≤Real.exp (Real.sqrt R*|x a0|) := by
    rw [Real.cosh_eq]
    have he := Real.exp_le_exp.mpr (show -(Real.sqrt R * |x a0|) ≤ Real.sqrt R * |x a0| by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_right hcos (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have hh := source_scalar_bound δ (Real.sqrt R) |x a0| hδ
  rw [Real.sq_sqrt hR,sq_abs] at hh
  have hnorm : 0≤sqNorm x := sum_nonneg (fun a _=>sq_nonneg _)
  have hx : (x a0)^2≤sqNorm x := single_le_sum (fun a _=>sq_nonneg _) (mem_univ a0)
  linarith [mul_nonneg hc hnorm,mul_le_mul_of_nonneg_left hx hδ.le]
theorem source_cosh_series (R : ℝ) (hR : 0≤R) (a0 : Fin n) (c : ℝ) (x : Fin n→ℝ) :
    HasSum (fun k => R^k*momentTerm a0 c k x) (Real.cosh (Real.sqrt R*|x a0|)*Real.exp (-(c*sqNorm x))) := by
  have h := (Real.hasSum_cosh (Real.sqrt R*|x a0|)).mul_right (Real.exp (-(c*sqNorm x)))
  have heq : (fun k:ℕ=>R^k*momentTerm a0 c k x) = (fun k:ℕ=> (Real.sqrt R*|x a0|)^(2*k)/(Nat.factorial (2*k):ℝ)*Real.exp (-(c*sqNorm x))) := by
    funext k
    unfold momentTerm
    have he : (Real.sqrt R * |x a0|)^(2*k) = R^k*(x a0)^(2*k) := by
      rw [mul_pow,pow_mul (Real.sqrt R) 2 k,Real.sq_sqrt hR,pow_mul |x a0| 2 k,sq_abs,←pow_mul]
    rw [he]
    ring
  rw [heq]
  exact h
theorem source_term_integrable (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (k : ℕ) :
    Integrable (momentTerm a0 c k) μ := by
  refine (hMom.const_mul (Real.exp (1/(4*δ)))).mono' (show Continuous (momentTerm a0 c k) by unfold momentTerm sqNorm;fun_prop).aestronglyMeasurable (ae_of_all _ (fun x=>?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (source_term_nonneg a0 c k x)]
  have hs := source_cosh_series 1 zero_le_one a0 c x
  have hh := hs.summable.le_tsum k (fun j hn => mul_nonneg (pow_nonneg zero_le_one _) (source_term_nonneg a0 c j x))
  rw [hs.tsum_eq] at hh
  simpa using hh.trans (source_cosh_bound δ c hδ hc 1 zero_le_one a0 x)
theorem source_summable (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (R : ℝ) (hR : 0≤R) :
    Summable (fun k=>R^k*coeff μ a0 c k) := by
  apply summable_of_sum_le (fun k=>mul_nonneg (pow_nonneg hR _) (source_coeff_nonneg μ a0 c k))
  intro s
  unfold coeff
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum s (fun k _=>(source_term_integrable μ δ c hδ hc hMom a0 k).const_mul _)]
  apply integral_mono (integrable_finsetSum s (fun k _=> (source_term_integrable μ δ c hδ hc hMom a0 k).const_mul _)) (hMom.const_mul (Real.exp (R/(4*δ))))
  intro x
  have hs := source_cosh_series R hR a0 c x
  have hh := hs.summable.sum_le_tsum s (fun j _=>mul_nonneg (pow_nonneg hR _) (source_term_nonneg a0 c j x))
  rw [hs.tsum_eq] at hh
  exact hh.trans (source_cosh_bound δ c hδ hc R hR a0 x)
theorem source_entire (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) :
    Differentiable ℂ (F μ a0 c) := by
  intro z
  let R:=‖z‖+1
  have hR:0≤R := by dsimp[R];positivity
  let K:=ball (0:ℂ) R
  have hz:z∈K := by simp [K,mem_ball,dist_eq_norm,R]
  have hs : Summable (fun k=>R^k*coeff μ a0 c k) := source_summable μ δ c hδ hc hMom a0 R hR
  have hDiff := Complex.differentiableOn_tsum_of_summable_norm (F:=fun k : ℕ => fun z : ℂ => (coeff μ a0 c k:ℂ)*z^k) hs (fun k=>by fun_prop) (isOpen_ball (x:=0) (ε:=R))
    (fun k w hw=>by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (source_coeff_nonneg μ a0 c k),norm_pow]
      have hn : ‖w‖≤R := by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp hw).le
      rw [mul_comm]
      gcongr
      exact source_coeff_nonneg μ a0 c k)
  exact hDiff.differentiableAt (isOpen_ball.mem_nhds hz)
#print axioms source_cosh_series
#print axioms source_summable
#print axioms source_entire
end
end LeeYangEvenSeries
