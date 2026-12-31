import LeeYangGaussianMGF
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Finset
namespace LeeYangGaussianGrowth
open LeeYangGaussianMGF
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
def majorant(n:ℕ)(x:I→ℝ):ℝ:=1+∑i,|x i|^n
theorem source_coordinate_moment (i:I)(n:ℕ):
    Integrable (fun x:I→ℝ=>|x i|^n) standard:=by
  have hh:=memLp_id_gaussianReal' (μ:=0) (v:=1) (n:ENNReal) (by simp)
  have hM:Integrable (fun x:ℝ=>|x|^n) (gaussianReal 0 1):=by simpa [Real.norm_eq_abs] using hh.integrable_norm_pow'
  rw [←source_coordinate i] at hM
  exact hM.comp_aemeasurable (measurable_pi_apply i).aemeasurable
theorem source_majorant (n:ℕ):
    Integrable (majorant n (I:=I)) standard:=by
  letI:IsProbabilityMeasure (standard (I:=I)):=source_prob
  unfold majorant
  exact (integrable_const 1).add (integrable_finset_sum _ (fun i _=>source_coordinate_moment i n))
theorem source_growth {E:Type*}[NormedAddCommGroup E] (f:(I→ℝ)→E)
    (hf:AEStronglyMeasurable f standard)(C:ℝ)(n:ℕ)(h:∀x,‖f x‖≤C*majorant n x):
    Integrable f standard:=by
  apply ((source_majorant n).const_mul C).mono' hf
  exact ae_of_all _ h
theorem source_1D (f:ℝ→ℝ)(hf:AEStronglyMeasurable f (gaussianReal 0 1))(C:ℝ)(n:ℕ)(h:∀x,‖f x‖≤C*(1+|x|^n)):
    Integrable f (gaussianReal 0 1):=by
  have hh:=memLp_id_gaussianReal' (μ:=0) (v:=1) (n:ENNReal) (by simp)
  have hm:Integrable (fun x:ℝ=>|x|^n) (gaussianReal 0 1):=by simpa [Real.norm_eq_abs] using hh.integrable_norm_pow'
  exact ((integrable_const 1).add hm |>.const_mul C).mono' hf (ae_of_all _ h)
#print axioms source_coordinate_moment
#print axioms source_growth
#print axioms source_1D
end
end LeeYangGaussianGrowth
