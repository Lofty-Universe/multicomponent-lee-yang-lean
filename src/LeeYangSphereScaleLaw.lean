import LeeYangSphereProjectionLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangSphereScaleLaw
open LeeYangSphereProjectionLaw LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
def radiusDensity (k:ℕ)(r x:ℝ):ℝ:=(1/I k 0)/r*slice k (x/r)
def radiusLaw (k:ℕ)(r:ℝ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (radiusDensity k r x))
def sphereProjection (k:ℕ)(r:ℝ):Measure ℝ:=Measure.map (fun x:ℝ=>r*x) (unitProjection k)
theorem source_density_int(k:ℕ)(hk:0<k)(r:ℝ)(hr:0<r):Integrable (radiusDensity k r):=by
 have hi:Integrable (slice k):=by simpa using source_slice_int k hk 0
 have hf:= (hi.comp_mul_left' (inv_ne_zero hr.ne')).const_mul ((1/I k 0)/r)
 convert hf using 1
 funext x
 unfold radiusDensity
 rw [div_eq_mul_inv x r,mul_comm r⁻¹ x]
theorem source_radius_finite (k:ℕ)(hk:0<k)(r:ℝ)(hr:0<r):IsFiniteMeasure (radiusLaw k r):=by
 have h0:=source_pos k
 have hn:∀x,0≤radiusDensity k r x:=fun x=>mul_nonneg (div_nonneg (by positivity) hr.le) (source_slice_nonneg k _)
 constructor
 unfold radiusLaw
 rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal (source_density_int k hk r hr) (ae_of_all _ hn)]
 exact ENNReal.ofReal_lt_top
theorem source_radius (k:ℕ)(hk:0<k)(r:ℝ)(hr:0<r):
 sphereProjection k r=radiusLaw k r:=by
 letI:=source_unit_prob k
 letI:IsProbabilityMeasure (sphereProjection k r):=Measure.isProbabilityMeasure_map (by fun_prop)
 letI:=source_radius_finite k hk r hr
 have h0:=source_pos k
 have hMeas:Measurable (radiusDensity k r):=by unfold radiusDensity slice;fun_prop
 have hn:∀x,0≤radiusDensity k r x:=fun x=>mul_nonneg (div_nonneg (by positivity) hr.le) (source_slice_nonneg k _)
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 unfold sphereProjection radiusLaw
 rw [integral_map (by fun_prop) (by fun_prop),source_unit k hk]
 unfold sliceProb
 rw [integral_withDensity_eq_integral_toReal_smul ((source_slice_meas k).div_const _).ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)),
     integral_withDensity_eq_integral_toReal_smul hMeas.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp_rw [ENNReal.toReal_ofReal (div_nonneg (source_slice_nonneg k _) h0.le),ENNReal.toReal_ofReal (hn _),smul_eq_mul]
 let F:=fun x:ℝ=>radiusDensity k r x*f x
 have H:=Measure.integral_comp_mul_left F r
 rw [abs_of_nonneg (inv_nonneg.mpr hr.le),smul_eq_mul] at H
 have he:(fun x:ℝ=>F (r*x))=(fun x:ℝ=>r⁻¹*(slice k x/I k 0*f (r*x))):=by
   funext x
   unfold F radiusDensity
   rw [show r*x/r=x by field_simp]<;>ring
 rw [he,integral_const_mul] at H
 exact (mul_left_cancel₀ (inv_ne_zero hr.ne') H)
#print axioms source_radius
end
end LeeYangSphereScaleLaw
