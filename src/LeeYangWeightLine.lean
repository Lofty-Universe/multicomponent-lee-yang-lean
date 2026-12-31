import LeeYangWeightTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Filter Finset Metric
open scoped Topology
namespace LeeYangWeightLine
open LeeYangWeightGrowth LeeYangWeightTransform
noncomputable section
variable {n : ℕ}
def dot (h : Fin n→ℂ) (x : Fin n→ℝ) : ℂ := ∑ a,h a*(x a:ℂ)
def l1 (h : Fin n→ℂ) : ℝ := ∑ a,‖h a‖
theorem source_dot (h : Fin n→ℂ) (x : Fin n→ℝ) : ‖dot h x‖≤l1 h*Real.sqrt (sqNorm x) := by
  unfold dot l1
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (Real.le_sqrt (abs_nonneg _) (sum_nonneg (fun a _=>sq_nonneg _))).2
  rw [sq_abs]
  exact single_le_sum (fun a _=>sq_nonneg _) (mem_univ a)
theorem source_line_entire (μ : Measure (Fin n→ℝ)) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (u v : Fin n→ℂ) :
    Differentiable ℂ (fun z:ℂ=>phi μ c (fun a=>u a+z*v a)) := by
  intro z
  let R:=‖z‖+1
  let B:=l1 u+R*l1 v+1
  let f := fun (t:ℂ) (x:Fin n→ℝ)=>full c (fun a=>u a+t*v a) x
  let f' := fun (t:ℂ) (x:Fin n→ℝ)=>dot v x * f t x
  let bound := fun x : Fin n→ℝ=>l1 v*Real.exp (B^2/(4*δ))*Real.exp (δ*sqNorm x)
  have hB : Integrable bound μ := hMom.const_mul _
  have hdot (t:ℂ) (x:Fin n→ℝ) : dot (fun a=>u a+t*v a) x = dot u x+t*dot v x := by
    unfold dot
    simp_rw [add_mul,mul_assoc]
    rw [sum_add_distrib,mul_sum]
  have hderiv (x:Fin n→ℝ) (t:ℂ) : HasDerivAt (fun s=>f s x) (f' t x) t := by
    have hbase : HasDerivAt (fun s:ℂ=>dot u x+s*dot v x-(c*sqNorm x:ℝ)) (dot v x) t := by
      simpa only [id,one_mul] using (((hasDerivAt_id t).mul_const (dot v x)).const_add (dot u x)).sub_const ((c*sqNorm x:ℝ):ℂ)
    unfold f f' full
    change HasDerivAt (fun s=>Complex.exp (dot (fun a=>u a+s*v a) x-(c*sqNorm x:ℝ))) (dot v x*Complex.exp (dot (fun a=>u a+t*v a) x-(c*sqNorm x:ℝ))) t
    simp_rw [hdot]
    simpa only [mul_comm] using hbase.cexp
  have hb : ∀ᵐ x ∂μ, ∀ t ∈ ball z 1, ‖f' t x‖ ≤ bound x := ae_of_all _ (by
    intro x t ht
    have hR : ‖t‖≤R := by
      rw [mem_ball,dist_eq_norm] at ht
      dsimp [R]
      linarith [norm_sub_norm_le t z]
    have hn : 0≤sqNorm x := sum_nonneg (fun a _=>sq_nonneg _)
    have hS : 0≤Real.sqrt (sqNorm x) := Real.sqrt_nonneg _
    have hv : 0≤l1 v := sum_nonneg (fun _ _=>norm_nonneg _)
    have hu : 0≤l1 u := sum_nonneg (fun _ _=>norm_nonneg _)
    have hExp : ‖f t x‖ ≤ Real.exp ((B-1)*Real.sqrt (sqNorm x)) := by
      unfold f full
      rw [Complex.norm_exp,Real.exp_le_exp]
      change (dot (fun a=>u a+t*v a) x-(c*sqNorm x:ℝ)).re ≤ _
      rw [hdot,Complex.sub_re,Complex.ofReal_re]
      have h1 := (Complex.re_le_norm (dot u x+t*dot v x)).trans (norm_add_le _ _)
      rw [norm_mul] at h1
      simp only [Complex.add_re] at h1
      have h2 := source_dot u x
      have h3 := source_dot v x
      have hh := mul_le_mul_of_nonneg_left h3 (norm_nonneg t)
      have hh' := mul_le_mul_of_nonneg_right hR (mul_nonneg hv hS)
      dsimp [B]
      nlinarith [mul_nonneg hc hn]
    unfold f' bound
    rw [norm_mul]
    calc
      _ ≤ (l1 v*Real.sqrt (sqNorm x))*Real.exp ((B-1)*Real.sqrt (sqNorm x)) := mul_le_mul (source_dot v x) hExp (norm_nonneg _) (mul_nonneg hv hS)
      _ ≤ (l1 v*Real.exp (Real.sqrt (sqNorm x)))*Real.exp ((B-1)*Real.sqrt (sqNorm x)) := by
        gcongr
        linarith [Real.add_one_le_exp (Real.sqrt (sqNorm x))]
      _ = l1 v*Real.exp (B*Real.sqrt (sqNorm x)) := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        rw [mul_assoc,←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hv
        apply Real.exp_le_exp.mpr
        have hy := source_scalar_bound δ B (Real.sqrt (sqNorm x)) hδ
        rw [Real.sq_sqrt hn] at hy
        linarith)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ball z 1) (F:=f) (F':=f') (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall (fun t=>(source_full_integrable μ c δ hc hδ hMom _).aestronglyMeasurable))
    (source_full_integrable μ c δ hc hδ hMom _)
    (show AEStronglyMeasurable (f' z) μ by apply Continuous.aestronglyMeasurable;unfold f' f dot full sqNorm;fun_prop)
    hb hB (ae_of_all _ (fun x t _=>hderiv x t))
  exact hi.2.differentiableAt
#print axioms source_dot
#print axioms source_line_entire
end
end LeeYangWeightLine
