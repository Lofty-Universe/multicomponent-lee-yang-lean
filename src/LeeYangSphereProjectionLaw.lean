import LeeYangSpherePolarMoments
import LeeYangIntervalRealExt
import LeeYangShellProjectionMeasure
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangSphereProjectionLaw
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
def angularProb (k:ℕ):Measure (Ang k):=(angular k univ)⁻¹ • angular k
def unitProjection (k:ℕ):Measure ℝ:=Measure.map (fun s:Ang k=>coord s.1) (angularProb k)
def slice (k:ℕ)(x:ℝ):ℝ:=(max 0 (1-x^2))^k
def sliceProb (k:ℕ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (slice k x/I k 0))
theorem source_ang_univ (k:ℕ):angular k univ≠0∧angular k univ≠∞:=by
 have h:angular k≠0:=by unfold angular;exact Measure.toSphere_ne_zero _
 exact ⟨fun H=>h (Measure.measure_univ_eq_zero.mp H),measure_ne_top _ _⟩
theorem source_ang_prob (k:ℕ):IsProbabilityMeasure (angularProb k):=by
 constructor
 unfold angularProb
 rw [Measure.smul_apply,smul_eq_mul]
 exact ENNReal.inv_mul_cancel (source_ang_univ k).1 (source_ang_univ k).2
theorem source_coord_bound {k:ℕ}(s:Ang k):|coord s.1|≤1:=by
 have hN:‖s.1‖=1:=by simpa [mem_sphere_zero_iff_norm] using s.property
 simpa [coord,Real.norm_eq_abs,hN] using WithLp.norm_fst_le ℝ s.1
theorem source_unit_prob (k:ℕ):IsProbabilityMeasure (unitProjection k):=by
 letI:=source_ang_prob k
 unfold unitProjection
 exact Measure.isProbabilityMeasure_map (by unfold coord;fun_prop)
theorem source_unit_support (k:ℕ):∀ᵐ x∂unitProjection k,x∈Icc (-1:ℝ) 1:=by
 unfold unitProjection
 have hMeas:Measurable (fun s:Ang k=>coord s.1):=by unfold coord;fun_prop
 rw [ae_map_iff hMeas.aemeasurable (by measurability)]
 exact ae_of_all _ (fun s=>abs_le.mp (source_coord_bound s))
theorem source_unit_moment (k j:ℕ):
 (∫x:ℝ,x^j∂unitProjection k)=I k j/I k 0:=by
 unfold unitProjection angularProb
 rw [integral_map (by unfold coord;fun_prop) (by fun_prop),integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
 have he:angMom k 0=(angular k).real univ:=by unfold angMom;simp
 change (angular k univ).toReal⁻¹*angMom k j=_
 rw [←measureReal_def,←he,←source_ang_ratio]
 ring
theorem source_slice_nonneg (k:ℕ)(x:ℝ):0≤slice k x:=by unfold slice;positivity
theorem source_slice_meas (k:ℕ):Measurable (slice k):=by unfold slice;fun_prop
theorem source_slice_support (k:ℕ)(hk:0<k)(x:ℝ)(hx:x∉Icc (-1:ℝ) 1):slice k x=0:=by
 have ha : 1 < |x| :=lt_of_not_ge (fun H=>hx (abs_le.mp H))
 have hX:1<x^2:=by have H:=pow_lt_pow_left₀ ha (by norm_num:0≤(1:ℝ)) (by decide:2≠0);simpa [sq_abs] using H
 unfold slice
 rw [max_eq_left (by linarith),zero_pow hk.ne']
theorem source_slice_int (k:ℕ)(hk:0<k)(j:ℕ):Integrable (fun x:ℝ=>x^j*slice k x):=by
 have hc:Continuous (fun x:ℝ=>x^j*slice k x):=by unfold slice;fun_prop
 have hI:IntegrableOn (fun x:ℝ=>x^j*slice k x) (Icc (-1) 1):=hc.continuousOn.integrableOn_compact isCompact_Icc
 have hEq:(fun x:ℝ=>x^j*slice k x)=(Icc (-1) 1).indicator (fun x=>x^j*slice k x):=by
   funext x
   by_cases hx:x∈Icc (-1:ℝ) 1
   · simp [hx]
   · simp [hx,source_slice_support k hk x hx]
 rw [hEq]
 exact (integrable_indicator_iff measurableSet_Icc).mpr hI
theorem source_slice_moment_raw (k:ℕ)(hk:0<k)(j:ℕ):
 (∫x:ℝ,x^j*slice k x)=I k j:=by
 have hEq:(fun x:ℝ=>x^j*slice k x)=(Icc (-1) 1).indicator (fun x=>x^j*(1-x^2)^k):=by
   funext x
   by_cases hx:x∈Icc (-1:ℝ) 1
   · have hX:0≤1-x^2:=sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).2 (abs_le.mpr hx))
     simp [slice,hx,max_eq_right hX]
   · simp [hx,source_slice_support k hk x hx]
 rw [hEq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
 rfl
theorem source_slice_prob (k:ℕ)(hk:0<k):IsProbabilityMeasure (sliceProb k):=by
 have h0:=source_pos k
 have hi:Integrable (slice k):=by simpa using source_slice_int k hk 0
 have hI:=hi.div_const (I k 0)
 constructor
 unfold sliceProb
 rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x=>div_nonneg (source_slice_nonneg k x) h0.le)),integral_div]
 have H:(∫x:ℝ,slice k x)=I k 0:=by simpa using source_slice_moment_raw k hk 0
 rw [H,div_self h0.ne',ENNReal.ofReal_one]
theorem source_slice_support_ae(k:ℕ)(hk:0<k):∀ᵐ x∂sliceProb k,x∈Icc (-1:ℝ) 1:=by
 rw [ae_iff]
 unfold sliceProb
 change (volume.withDensity fun x=>ENNReal.ofReal (slice k x/I k 0)) (Icc (-1:ℝ) 1)ᶜ=0
 rw [withDensity_apply _ (measurableSet_Icc.compl)]
 apply lintegral_eq_zero_of_ae_eq_zero
 filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
 simp [source_slice_support k hk x hx]
theorem source_slice_moment (k:ℕ)(hk:0<k)(j:ℕ):
 (∫x:ℝ,x^j∂sliceProb k)=I k j/I k 0:=by
 have h0:=source_pos k
 have hn:∀x,0≤slice k x/I k 0:=fun x=>div_nonneg (source_slice_nonneg k x) h0.le
 unfold sliceProb
 rw [integral_withDensity_eq_integral_toReal_smul ((source_slice_meas k).div_const _).ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
 have he:∀x:ℝ,slice k x/I k 0*x^j=(x^j*slice k x)/I k 0:=by intro x;ring
 simp_rw [he]
 rw [integral_div,source_slice_moment_raw k hk]
theorem source_unit (k:ℕ)(hk:0<k):unitProjection k=sliceProb k:=by
 letI:=source_unit_prob k
 letI:=source_slice_prob k hk
 exact LeeYangIntervalRealExt.source_ext _ _ (source_unit_support k) (source_slice_support_ae k hk)
   (fun j=>(source_unit_moment k j).trans (source_slice_moment k hk j).symm)
#print axioms source_unit
end
end LeeYangSphereProjectionLaw
