import LeeYangShellProjectionMeasure
import LeeYangShellMomentLaw
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangShellInteractingProjection
open LeeYangShellDensity LeeYangShellTiltBridge LeeYangShellProjectionMeasure LeeYangShellMomentsBase LeeYangShellMomentFinal
noncomputable section
set_option maxHeartbeats 1000000
def mix (L:ℕ)(m:ℝ)(σ:ℝ→Measure ℝ):Measure ℝ:=σ 0+(volume.restrict (Icc 0 m)).bind (fun u=>ENNReal.ofReal (r L u) • σ u)
def tilt (L:ℕ)(m:ℝ)(σ:ℝ→Measure ℝ):Measure ℝ:=(mix L m σ).withDensity (fun x=>ENNReal.ofReal (Real.exp ((L:ℝ)^2*x^2)))
def scaled (L:ℕ)(m:ℝ)(σ:ℝ→Measure ℝ):Measure ℝ:=Measure.map (fun x:ℝ=>Real.sqrt L*x) ((tilt L m σ univ)⁻¹ • tilt L m σ)
theorem source_tilt (C:ℝ)(hC:0≤C)(L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)
 (σ:ℝ→Measure ℝ)(hσ:∀u∈Icc 0 m,σ u=projectedSphere C L u):
 tilt L m σ=volume.withDensity (fun x=>ENNReal.ofReal (C*density L m (Real.sqrt L*x))) :=by
 have hMix:=source_projection C hC L hL m hm hmL σ hσ
 have hMeas:Measurable (lambdaSlice L m):=by
   have H := ((source_slice_meas L).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc 0 m))
   have H0:Measurable (fun x:ℝ=>sphereSlice L 0 x):=by unfold sphereSlice r;fun_prop
   exact H0.add H.measurable
 unfold tilt mix
 rw [hMix,←withDensity_mul volume (hMeas.const_mul C).ennreal_ofReal (by fun_prop)]
 congr 1
 funext x
 have hn:0≤lambdaSlice L m x:=add_nonneg (by unfold sphereSlice;positivity) (integral_nonneg (fun u=>by unfold sphereSlice;positivity))
 simp only [Pi.mul_apply]
 rw [←ENNReal.ofReal_mul (mul_nonneg hC hn)]
 congr 1
 rw [mul_assoc,mul_comm (lambdaSlice L m x),source_density L hL m x]
theorem source_mass (C:ℝ)(hC:0<C)(m:ℕ)(hm:1000000≤m)(σ:ℝ→Measure ℝ)
 (hσ:∀u∈Icc (0:ℝ) m,σ u=projectedSphere C (L m) u):
 tilt (L m) m σ univ=ENNReal.ofReal ((C/Real.sqrt (L m))*moment (L m) m 0):=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hL0:0<L m:=by omega
 have hm0:0≤(m:ℝ):=by positivity
 have hS:0<Real.sqrt (L m):=Real.sqrt_pos.2 (by exact_mod_cast hL0)
 have hInt:Integrable (density (L m) m):=by simpa using source_int (L m) hL0 m hm0 hmL 0
 have hi:= (hInt.comp_mul_left' hS.ne').const_mul C
 have hn:∀x,0≤C*density (L m) m (Real.sqrt (L m)*x):=fun x=>mul_nonneg hC.le (source_density_bounds (L m) hL0 m hm0 hmL _).1
 rw [source_tilt C hC.le (L m) hL0 m hm0 hmL σ hσ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),integral_const_mul,Measure.integral_comp_mul_left]
 congr 1
 simp [abs_of_nonneg (inv_nonneg.mpr hS.le),smul_eq_mul,moment,div_eq_mul_inv,mul_assoc]
theorem source_prob (C:ℝ)(hC:0<C)(m:ℕ)(hm:1000000≤m)(σ:ℝ→Measure ℝ)
 (hσ:∀u∈Icc (0:ℝ) m,σ u=projectedSphere C (L m) u):
 IsProbabilityMeasure (scaled (L m) m σ):=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hM:0<moment (L m) m 0:=by linarith [(source_moments m hm).1]
 have hS:0<Real.sqrt (L m):=by apply Real.sqrt_pos.2;exact_mod_cast (show 0<L m by omega)
 constructor
 unfold scaled
 rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,Measure.smul_apply,smul_eq_mul,source_mass C hC m hm σ hσ]
 exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
theorem source_moment (C:ℝ)(hC:0<C)(m:ℕ)(hm:1000000≤m)(σ:ℝ→Measure ℝ)
 (hσ:∀u∈Icc (0:ℝ) m,σ u=projectedSphere C (L m) u)(j:ℕ):
 (∫y:ℝ,y^j∂scaled (L m) m σ)=moment (L m) m j/moment (L m) m 0:=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hL0:0<L m:=by omega
 have hm0:0≤(m:ℝ):=by positivity
 have hM:0<moment (L m) m 0:=by linarith [(source_moments m hm).1]
 have hS:0<Real.sqrt (L m):=Real.sqrt_pos.2 (by exact_mod_cast hL0)
 have hf:Measurable (fun x:ℝ=>ENNReal.ofReal (C*density (L m) m (Real.sqrt (L m)*x))):=
    (((source_meas (L m) m).comp (by fun_prop)).const_mul C).ennreal_ofReal
 have hn:∀x,0≤C*density (L m) m (Real.sqrt (L m)*x):=fun x=>mul_nonneg hC.le (source_density_bounds (L m) hL0 m hm0 hmL _).1
 have hPos:0<(C/Real.sqrt (L m))*moment (L m) m 0:=by positivity
 unfold scaled
 rw [integral_map (by fun_prop) (by fun_prop),integral_smul_measure,source_mass C hC m hm σ hσ,source_tilt C hC.le (L m) hL0 m hm0 hmL σ hσ,
     integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
 have hEq:(fun x:ℝ=>C*density (L m) m (Real.sqrt (L m)*x)*(Real.sqrt (L m)*x)^j)=(fun x:ℝ=>C*((Real.sqrt (L m)*x)^j*density (L m) m (Real.sqrt (L m)*x))) :=by funext x;ring
 rw [hEq,integral_const_mul]
 have H:=Measure.integral_comp_mul_left (fun y:ℝ=>y^j*density (L m) m y) (Real.sqrt (L m))
 rw [show (∫x:ℝ,(Real.sqrt (L m)*x)^j*density (L m) m (Real.sqrt (L m)*x))=|(Real.sqrt (L m))⁻¹| • moment (L m) m j by exact H]
 simp [ENNReal.toReal_inv,ENNReal.toReal_ofReal hPos.le,abs_of_nonneg (inv_nonneg.mpr hS.le),smul_eq_mul]
 field_simp [hM.ne',hS.ne',hC.ne'] <;> ring
theorem source_fourth (C:ℝ)(hC:0<C)(m:ℕ)(hm:1000000≤m)(σ:ℝ→Measure ℝ)
 (hσ:∀u∈Icc (0:ℝ) m,σ u=projectedSphere C (L m) u):
 0<(∫y:ℝ,y^4∂scaled (L m) m σ)-3*(∫y:ℝ,y^2∂scaled (L m) m σ)^2:=by
 rw [source_moment C hC m hm σ hσ 4,source_moment C hC m hm σ hσ 2]
 exact source_positive_kurtosis m hm
#print axioms source_prob
#print axioms source_fourth
end
end LeeYangShellInteractingProjection
