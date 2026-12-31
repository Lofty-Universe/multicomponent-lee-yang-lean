import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open MeasureTheory Set
open scoped Topology
namespace LeeYangIntervalMomentExt
noncomputable section
set_option maxHeartbeats 1000000
abbrev Interval:=Icc (-1:ℝ) 1
theorem source_poly (μ ν:Measure Interval)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
 (hMom:∀j:ℕ,(∫x:Interval,(x:ℝ)^j∂μ)=∫x:Interval,(x:ℝ)^j∂ν)(p:Polynomial ℝ):
 (∫x:Interval,p.eval (x:ℝ)∂μ)=∫x:Interval,p.eval (x:ℝ)∂ν:=by
 letI:CompactSpace Interval:=isCompact_iff_compactSpace.mp isCompact_Icc
 have hI:∀q:Polynomial ℝ,∀(η:Measure Interval)[IsProbabilityMeasure η],Integrable (fun x:Interval=>q.eval (x:ℝ)) η:=by
   intro q η _
   have hc:Continuous (fun x:Interval=>q.eval (x:ℝ)):=q.continuous.comp continuous_subtype_val
   exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 induction p using Polynomial.induction_on' with
 |add p q hp hq=>
   simp only [Polynomial.eval_add,integral_add (hI p μ) (hI q μ),integral_add (hI p ν) (hI q ν),hp,hq]
 |monomial j a=>
   simp only [Polynomial.eval_monomial,integral_const_mul,hMom j]
theorem source_ext (μ ν:Measure Interval)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
 (hMom:∀j:ℕ,(∫x:Interval,(x:ℝ)^j∂μ)=∫x:Interval,(x:ℝ)^j∂ν):μ=ν:=by
 letI:CompactSpace Interval:=isCompact_iff_compactSpace.mp isCompact_Icc
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 by_contra h
 let δ:=|(∫x:Interval,f x∂μ)-∫x:Interval,f x∂ν|/3
 have hδ:0<δ:=div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
 obtain ⟨p,hp⟩:=exists_polynomial_near_continuousMap (-1) 1 f.toContinuousMap δ hδ
 have hP:∀x:Interval,|p.eval (x:ℝ)-f x|≤δ:=by
   intro x
   exact (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn Interval-f.toContinuousMap) x).trans hp.le
 have hpc:Continuous (fun x:Interval=>p.eval (x:ℝ)):=p.continuous.comp continuous_subtype_val
 have hpi:∀(η:Measure Interval)[IsProbabilityMeasure η],Integrable (fun x:Interval=>p.eval (x:ℝ)) η:=fun η _=>hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have hf:∀(η:Measure Interval)[IsProbabilityMeasure η],Integrable (fun x:Interval=>f x) η:=fun η _=>f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have hμ:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x:Interval=>p.eval (x:ℝ)-f x) (C:=δ) (ae_of_all _ (fun x=>by simpa [Real.norm_eq_abs] using hP x))
 have hν:=norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun x:Interval=>p.eval (x:ℝ)-f x) (C:=δ) (ae_of_all _ (fun x=>by simpa [Real.norm_eq_abs] using hP x))
 rw [integral_sub (hpi μ) (hf μ),Real.norm_eq_abs,probReal_univ,mul_one] at hμ
 rw [integral_sub (hpi ν) (hf ν),Real.norm_eq_abs,probReal_univ,mul_one] at hν
 rw [source_poly μ ν hMom p] at hμ
 have H:=abs_sub_le (∫x:Interval,f x∂μ) (∫x:Interval,p.eval (x:ℝ)∂ν) (∫x:Interval,f x∂ν)
 have hμ':|(∫x:Interval,f x∂μ)-(∫x:Interval,p.eval (x:ℝ)∂ν)|≤δ:=by rwa [abs_sub_comm]
 have hh:=H.trans (add_le_add hμ' hν)
 unfold δ at hδ hh
 linarith
#print axioms source_ext
end
end LeeYangIntervalMomentExt
