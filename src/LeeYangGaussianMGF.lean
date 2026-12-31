import LeeYangGaussianWeight
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory BigOperators Finset
open scoped ENNReal
namespace LeeYangGaussianMGF
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
def standard : Measure (I→ℝ):=Measure.pi (fun _=>gaussianReal 0 1)
theorem source_prob:IsProbabilityMeasure (standard (I:=I)):=by unfold standard;infer_instance
theorem source_coordinate (i:I):(standard (I:=I)).map (fun x=>x i)=gaussianReal 0 1:=by
  unfold standard
  have H:=Measure.pi_map_eval (fun _:I=>gaussianReal 0 1) i
  simpa using H
theorem source_indep : iIndepFun (fun (i:I) (x:I→ℝ)=>x i) standard:=by
  unfold standard
  exact iIndepFun_pi (X:=fun _:I=>id) (fun _=>aemeasurable_id)
theorem source_mgf (c:I→ℝ)(t:ℝ):
    mgf (fun x:I→ℝ=>∑i,c i*x i) standard t=Real.exp ((∑i,c i^2)*t^2/2):=by
  have hInd:=source_indep (I:=I)
  have hInd':iIndepFun (fun (i:I) (x:I→ℝ)=>c i*x i) standard:=hInd.comp (fun i v=>c i*v) (fun i=>measurable_const.mul measurable_id)
  have hM(i:I):Measurable (fun x:I→ℝ=>c i*x i):=measurable_const.mul (measurable_pi_apply i)
  change mgf (fun x:I→ℝ=>∑i,c i*x i) standard t=_
  have he:(fun x:I→ℝ=>∑i,c i*x i)=∑i: I,fun x:I→ℝ=>c i*x i:=by ext x;simp
  rw [he,hInd'.mgf_sum hM Finset.univ]
  have h(i:I):mgf (fun x:I→ℝ=>c i*x i) standard t=Real.exp (c i^2*t^2/2):=by
    rw [mgf_const_mul]
    rw [mgf_gaussianReal (source_coordinate i)]
    congr 1
    norm_num
    ring
  simp_rw [h]
  rw [←Real.exp_sum]
  congr 1
  rw [←Finset.sum_div,←Finset.sum_mul]
#print axioms source_indep
#print axioms source_mgf
end
end LeeYangGaussianMGF
