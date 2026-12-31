import LeeYangShellTiltBridge
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangShellProjectionMeasure
open LeeYangShellDensity LeeYangShellTiltBridge LeeYangShellMomentsBase
noncomputable section
set_option maxHeartbeats 1000000
def projectedSphere (C:ℝ)(L:ℕ)(u:ℝ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (coordinateSlice C L u x))
def weighted (C:ℝ)(L:ℕ)(u:ℝ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (C*sphereSlice L u x))
theorem source_slice_meas (L:ℕ):Measurable (fun z:ℝ×ℝ=>sphereSlice L z.1 z.2):=by unfold sphereSlice r;fun_prop
theorem source_weighted_meas (C:ℝ)(L:ℕ):Measurable (weighted C L):=by
 apply measurable_withDensity
 exact ((measurable_const.mul (source_slice_meas L))).ennreal_ofReal
theorem source_weighted (C:ℝ)(hC:0≤C)(L:ℕ)(hL:0<L)(u:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10):
 ENNReal.ofReal (r L u) • projectedSphere C L u=weighted C L u:=by
 have hr:0<r L u:=by linarith [(source_r L hL u hu huL).1]
 unfold projectedSphere weighted
 have hf:Measurable (fun x:ℝ=>ENNReal.ofReal (coordinateSlice C L u x)):=by unfold coordinateSlice sphereSlice r;fun_prop
 rw [←withDensity_smul _ hf]
 congr 1
 funext x
 simp only [Pi.smul_apply,smul_eq_mul]
 rw [←ENNReal.ofReal_mul hr.le]
 congr 1
 unfold coordinateSlice
 field_simp [hr.ne'] <;> ring
theorem source_sphere_int (C:ℝ)(L:ℕ)(m x:ℝ):
 IntegrableOn (fun u=>C*sphereSlice L u x) (Icc 0 m):=by
 have hM:Measurable (fun u:ℝ=>C*sphereSlice L u x):=by unfold sphereSlice r;fun_prop
 apply Measure.integrableOn_of_bounded (M:=|C|) isCompact_Icc.measure_lt_top.ne hM.aestronglyMeasurable
 filter_upwards with u
 have hS:0≤sphereSlice L u x:=by unfold sphereSlice;positivity
 have hS1:sphereSlice L u x≤1:=by
   unfold sphereSlice
   have H:max 0 (1-x^2/(r L u)^2)≤1:=max_le (by norm_num) (sub_le_self _ (by positivity))
   exact pow_le_one₀ (le_max_left _ _) H
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hS]
 exact mul_le_of_le_one_right (abs_nonneg _) hS1
theorem source_mix (C:ℝ)(hC:0≤C)(L:ℕ)(m:ℝ):
 (volume.restrict (Icc 0 m)).bind (weighted C L)=volume.withDensity (fun x=>ENNReal.ofReal (C*∫u in Icc 0 m,sphereSlice L u x)):=by
 ext s hs
 rw [Measure.bind_apply hs (source_weighted_meas C L).aemeasurable,withDensity_apply _ hs]
 simp only [weighted,withDensity_apply _ hs]
 let μ:=volume.restrict (Icc 0 m)
 let ν:=volume.restrict s
 let f:=fun z:ℝ×ℝ=>ENNReal.ofReal (C*sphereSlice L z.1 z.2)
 have hf:Measurable f:=((measurable_const.mul (source_slice_meas L))).ennreal_ofReal
 have hswap: (∫⁻u,∫⁻x,f (u,x)∂ν∂μ)=∫⁻x,∫⁻u,f (u,x)∂μ∂ν:=by
   calc
     _=∫⁻z,f z∂μ.prod ν:=(lintegral_prod f hf.aemeasurable).symm
     _=∫⁻z,f z.swap∂ν.prod μ:=(lintegral_prod_swap f).symm
     _=_:=lintegral_prod (fun z=>f z.swap) (hf.comp measurable_swap).aemeasurable
 change (∫⁻u,∫⁻x,f (u,x)∂ν∂μ)=_
 rw [hswap]
 apply lintegral_congr
 intro x
 have hI:=source_sphere_int C L m x
 have hn:∀u,0≤C*sphereSlice L u x:=fun u=>mul_nonneg hC (by unfold sphereSlice;positivity)
 rw [←ofReal_integral_eq_lintegral_ofReal (μ:=μ) hI (ae_of_all _ hn),integral_const_mul]
theorem source_projection (C:ℝ)(hC:0≤C)(L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)
 (σ:ℝ→Measure ℝ)(hσ:∀u∈Icc 0 m,σ u=projectedSphere C L u):
 σ 0+(volume.restrict (Icc 0 m)).bind (fun u=>ENNReal.ofReal (r L u) • σ u)=
 volume.withDensity (fun x=>ENNReal.ofReal (C*lambdaSlice L m x)):=by
 have h0:σ 0=weighted C L 0:=by rw [hσ 0 ⟨le_rfl,hm⟩];simpa [r] using (source_weighted C hC L hL 0 le_rfl (by positivity))
 have hE:(volume.restrict (Icc 0 m)).bind (fun u=>ENNReal.ofReal (r L u) • σ u)=(volume.restrict (Icc 0 m)).bind (weighted C L):=by
   apply Measure.bind_congr_right
   filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
   rw [hσ u hu]
   exact source_weighted C hC L hL u hu.1 (hu.2.trans hmL)
 rw [h0,hE,source_mix C hC L m]
 unfold weighted lambdaSlice
 have hf:Measurable (fun x:ℝ=>ENNReal.ofReal (C*sphereSlice L 0 x)):=by unfold sphereSlice r;fun_prop
 rw [←withDensity_add_left hf]
 congr 1
 funext x
 rw [mul_add,ENNReal.ofReal_add]
 · rfl
 · exact mul_nonneg hC (by unfold sphereSlice;positivity)
 · exact mul_nonneg hC (integral_nonneg (fun u=>by unfold sphereSlice;positivity))
#print axioms source_projection
end
end LeeYangShellProjectionMeasure
