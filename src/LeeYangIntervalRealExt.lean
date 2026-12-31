import LeeYangIntervalMomentExt
open MeasureTheory Set
namespace LeeYangIntervalRealExt
open LeeYangIntervalMomentExt
noncomputable section
theorem source_ext (μ ν:Measure ℝ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
 (hμ:∀ᵐ x∂μ,x∈Icc (-1:ℝ) 1)(hν:∀ᵐ x∂ν,x∈Icc (-1:ℝ) 1)
 (hMom:∀j:ℕ,(∫x:ℝ,x^j∂μ)=∫x:ℝ,x^j∂ν):μ=ν:=by
 let μ':Measure Interval:=μ.comap Subtype.val
 let ν':Measure Interval:=ν.comap Subtype.val
 have hMapμ:Measure.map Subtype.val μ'=μ:=by
   rw [map_comap_subtype_coe measurableSet_Icc,Measure.restrict_eq_self_of_ae_mem hμ]
 have hMapν:Measure.map Subtype.val ν'=ν:=by
   rw [map_comap_subtype_coe measurableSet_Icc,Measure.restrict_eq_self_of_ae_mem hν]
 have hpμ:μ' univ=1:=by
   have H:=congrArg (fun η:Measure ℝ=>η univ) hMapμ
   simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using H
 have hpν:ν' univ=1:=by
   have H:=congrArg (fun η:Measure ℝ=>η univ) hMapν
   simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using H
 letI:IsProbabilityMeasure μ':=⟨hpμ⟩
 letI:IsProbabilityMeasure ν':=⟨hpν⟩
 have hMom':∀j:ℕ,(∫x:Interval,(x:ℝ)^j∂μ')=∫x:Interval,(x:ℝ)^j∂ν':=by
   intro j
   have H1:(∫x:ℝ,x^j∂Measure.map Subtype.val μ')=(∫x:Interval,(x:ℝ)^j∂μ'):=integral_map (μ:=μ') (measurable_subtype_coe.aemeasurable) (by fun_prop)
   have H2:(∫x:ℝ,x^j∂Measure.map Subtype.val ν')=(∫x:Interval,(x:ℝ)^j∂ν'):=integral_map (μ:=ν') (measurable_subtype_coe.aemeasurable) (by fun_prop)
   rw [hMapμ] at H1
   rw [hMapν] at H2
   rw [←H1,←H2]
   exact hMom j
 have hEq:=LeeYangIntervalMomentExt.source_ext μ' ν' hMom'
 rw [←hMapμ,←hMapν,hEq]
#print axioms source_ext
end
end LeeYangIntervalRealExt
