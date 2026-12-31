import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
namespace LeeYangSharpConcentration
noncomputable section
variable {X:Type*}[TopologicalSpace X][CompactSpace X][MeasurableSpace X][BorelSpace X]
theorem source_neg_region (V f:X→ℝ)(hV:Continuous V)(hf:Continuous f)(b:ℝ)(hMax:∀x,V x≤b)
    (hPoles:∀x,V x=b→f x=-1):∃δ:ℝ,0<δ∧∀x,b-δ<V x→f x< -(1/2:ℝ):=by
  let S: Set X:={x|-(1/2:ℝ)≤f x}
  have hS:IsClosed S:=isClosed_le continuous_const hf
  by_cases he:S.Nonempty
  · obtain ⟨x,hx,hSup⟩:=hS.isCompact.exists_isMaxOn he hV.continuousOn
    have hb:V x<b:=lt_of_le_of_ne (hMax x) (fun h=>by have HH:=hPoles x h;have hx':-(1/2:ℝ)≤f x:=hx;linarith)
    refine ⟨b-V x,sub_pos.mpr hb,?_⟩
    intro y hy
    by_contra! hy'
    have hyS:y∈S:=hy'
    have H:V y≤V x:=hSup hyS
    linarith
  · refine ⟨1,one_pos,?_⟩
    intro y hy
    by_contra! hy'
    exact he ⟨y,hy'⟩
theorem source_negative (μ:Measure X)[IsProbabilityMeasure μ][Measure.IsOpenPosMeasure μ]
    (V H f:X→ℝ)(hV:Continuous V)(hH:Continuous H)(hf:Continuous f)(b M:ℝ)
    (hMax:∀x,V x≤b)(hHbound:∀x,|H x|≤M)(hfBound:∀x,f x≤1)
    (hPoles:∀x,V x=b→f x=-1)(hAttain:∃x,V x=b):
    ∃s:ℝ,0<s∧∫x,Real.exp (s*V x+H x)*f x∂μ<0:=by
  obtain ⟨δ,hδ,hZone⟩:=source_neg_region V f hV hf b hMax hPoles
  let A:Set X:={x|b-δ/2<V x}
  have hA:IsOpen A:=isOpen_lt continuous_const hV
  have hAN:A.Nonempty:=by obtain ⟨x,hx⟩:=hAttain;refine ⟨x,?_⟩;change b-δ/2<V x;rw [hx];linarith
  have hMass:0<μ.real A:=ENNReal.toReal_pos (hA.measure_ne_zero μ hAN) (measure_ne_top _ _)
  let s:=max 1 ((2*M+Real.log (2/(μ.real A))+1)/(δ/2))
  have hs:0<s:=(zero_lt_one.trans_le (le_max_left _ _))
  have hsD:2*M+Real.log (2/(μ.real A))<s*(δ/2):=by
    have hh:=le_max_right (1:ℝ) ((2*M+Real.log (2/μ.real A)+1)/(δ/2))
    rw [div_le_iff₀ (by positivity)] at hh
    exact (lt_add_one _).trans_le hh
  let U:=Real.exp (s*(b-δ)+M)
  let L:ℝ:=1/2*Real.exp (s*(b-δ/2)-M)
  have hUL:U< L*μ.real A:=by
    have hm0:0<2/μ.real A:=by positivity
    have hExp:Real.exp (2*M-s*δ/2)<μ.real A/2:=by
      rw [←Real.exp_log (show 0<μ.real A/2 by positivity)]
      apply Real.exp_lt_exp.mpr
      rw [Real.log_div hMass.ne' (by norm_num)]
      rw [Real.log_div (by norm_num) hMass.ne'] at hsD
      linarith
    have hE:U=Real.exp (2*M-s*δ/2)*Real.exp (s*(b-δ/2)-M):=by
      unfold U
      rw [←Real.exp_add]
      congr 1
      ring
    rw [hE]
    unfold L
    nlinarith [mul_lt_mul_of_pos_right hExp (Real.exp_pos (s*(b-δ/2)-M))]
  have hPoint:∀x,Real.exp (s*V x+H x)*f x≤U-A.indicator (fun _=>L) x:=by
    intro x
    have hM: -M≤H x∧H x≤M:=abs_le.mp (hHbound x)
    by_cases hx:x∈A
    · rw [indicator_of_mem hx]
      have hx':b-δ/2<V x:=hx
      have hF:f x< -(1/2:ℝ):=hZone x (by linarith)
      have hE:Real.exp (s*(b-δ/2)-M)≤Real.exp (s*V x+H x):=Real.exp_le_exp.mpr (by nlinarith)
      have HH:=mul_le_mul_of_nonneg_left hF.le (Real.exp_nonneg (s*V x+H x))
      unfold L U
      nlinarith [Real.exp_pos (s*(b-δ)+M)]
    · rw [indicator_of_notMem hx,sub_zero]
      by_cases hh:b-δ<V x
      · have hF:f x< -(1/2:ℝ):=hZone x hh
        exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)).trans (Real.exp_pos _).le
      · have hV':V x≤b-δ:=le_of_not_gt hh
        calc
          _ ≤ Real.exp (s*V x+H x)*1:=mul_le_mul_of_nonneg_left (hfBound x) (Real.exp_nonneg _)
          _ ≤ U:=by rw [mul_one];apply Real.exp_le_exp.mpr;nlinarith
  refine ⟨s,hs,?_⟩
  have hI:Integrable (fun x=>Real.exp (s*V x+H x)*f x) μ:=by
    have hc:Continuous (fun x=>Real.exp (s*V x+H x)*f x):=by fun_prop
    obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ (fun x=>hC x (mem_univ _)))
  have hL:Integrable (A.indicator (fun _=>L)) μ:=(integrable_const L).indicator hA.measurableSet
  apply lt_of_le_of_lt (integral_mono hI ((integrable_const U).sub hL) hPoint)
  rw [integral_sub' (integrable_const _) hL,integral_indicator_const L hA.measurableSet]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul]
  change 1*U-μ.real A*L<0
  rw [mul_comm (μ.real A) L]
  linarith
#print axioms source_neg_region
#print axioms source_negative
end
end LeeYangSharpConcentration
