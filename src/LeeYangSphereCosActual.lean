import LeeYangShellFreeFunction
import LeeYangSphereCosODE
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangSphereCosActual
open LeeYangSphereSliceMoments LeeYangSphereProjectionLaw LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangSphereCosODE
open LeeYangShellMomentFinal (L source_L)
noncomputable section
theorem source_H_square (t x:ℝ):H ((t:ℂ)^2) x=(Real.cos (t*x):ℂ):=by
 have he:root ((t:ℂ)^2)^2=(t:ℂ)^2:=source_root _
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
 · unfold H;rw [h,←Complex.ofReal_mul,←Complex.ofReal_cos]
 · unfold H;rw [h,neg_mul,Complex.cos_neg,←Complex.ofReal_mul,←Complex.ofReal_cos]
theorem source_G_cos (m:ℕ)(hm:1000000≤m)(t:ℝ):
 (G m ((t:ℂ)^2)).re=J (k m) t/I (k m) 0:=by
 have hk:0<k m:=by
   have h:0<L m:=by have H:=source_L m hm;omega
   unfold k;positivity
 have hI:=source_pos (k m)
 rw [source_G,source_unit (k m) hk]
 simp_rw [source_H_square,integral_complex_ofReal]
 simp only [Complex.ofReal_re]
 unfold sliceProb
 rw [integral_withDensity_eq_integral_toReal_smul ((source_slice_meas (k m)).div_const _).ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp only [ENNReal.toReal_ofReal (div_nonneg (source_slice_nonneg (k m) _) hI.le),smul_eq_mul]
 have he:(fun x:ℝ=>slice (k m) x/I (k m) 0*Real.cos (t*x))=
       (fun x:ℝ=>Real.cos (t*x)*slice (k m) x/I (k m) 0):=by funext x;ring
 rw [he,integral_div]
 congr 1
 have hEq:(fun x:ℝ=>Real.cos (t*x)*slice (k m) x)= (Icc (-1:ℝ) 1).indicator (fun x=>Real.cos (t*x)*(1-x^2)^(k m)):=by
   funext x
   by_cases hx:x∈Icc (-1:ℝ) 1
   · have hX:0≤1-x^2:=sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).2 (abs_le.mpr hx))
     simp [slice,hx,max_eq_right hX]
   · simp [hx,source_slice_support (k m) hk x hx]
 rw [hEq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
 rfl
#print axioms source_G_cos
end
end LeeYangSphereCosActual
