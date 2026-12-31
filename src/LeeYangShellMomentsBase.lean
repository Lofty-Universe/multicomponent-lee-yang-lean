import LeeYangShellDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set
namespace LeeYangShellMomentsBase
open LeeYangShellDensity
noncomputable section
set_option maxHeartbeats 1000000
def density (L:ℕ)(m y:ℝ):ℝ:=g L 0 y+∫u in Icc 0 m,g L u y
def moment (L:ℕ)(m:ℝ)(j:ℕ):ℝ:=∫y:ℝ,y^j*density L m y
theorem g_meas (L:ℕ):Measurable (fun z:ℝ×ℝ=>g L z.2 z.1):=by unfold g r;fun_prop
theorem source_meas (L:ℕ)(m:ℝ):Measurable (density L m):=by
 have hg:= (g_meas L).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc 0 m))
 have h0:Measurable (fun y:ℝ=>g L 0 y):=by unfold g r;fun_prop
 exact h0.add hg.measurable
theorem source_g_int (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(y:ℝ):
 IntegrableOn (fun u=>g L u y) (Icc 0 m):=by
 have hM:Measurable (fun u:ℝ=>g L u y):=by unfold g r;fun_prop
 apply Measure.integrableOn_of_bounded (M:=1) (isCompact_Icc.measure_lt_top.ne) hM.aestronglyMeasurable
 filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
 rw [Real.norm_eq_abs,abs_of_nonneg (source_nonneg L u y)]
 refine (source_upper L hL u y hu.1 (hu.2.trans hmL)).trans ?_
 rw [Real.exp_le_one_iff]
 nlinarith [mul_nonneg hu.1 (sq_nonneg y),sq_nonneg (y^2)]
theorem source_density_bounds (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(y:ℝ):
 0≤density L m y∧density L m y≤1+m:=by
 have hnon:0≤∫u in Icc 0 m,g L u y:=integral_nonneg (source_nonneg L · y)
 have hI:∫u in Icc 0 m,g L u y≤∫u in Icc 0 m,(1:ℝ):=by
   apply setIntegral_mono_on (source_g_int L hL m hm hmL y) (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
   intro u hu
   refine (source_upper L hL u y hu.1 (hu.2.trans hmL)).trans ?_
   rw [Real.exp_le_one_iff]
   nlinarith [mul_nonneg hu.1 (sq_nonneg y),sq_nonneg (y^2)]
 have hC:(∫u in Icc 0 m,(1:ℝ))=m:=by rw [setIntegral_const,Real.volume_real_Icc];simp [hm]
 have h0:g L 0 y≤1:=by
   refine (source_upper L hL 0 y le_rfl (by positivity)).trans ?_
   rw [Real.exp_le_one_iff]
   nlinarith [sq_nonneg (y^2)]
 unfold density
 rw [hC] at hI
 exact ⟨add_nonneg (source_nonneg L _ _) hnon,add_le_add h0 hI⟩
theorem source_g_support (L:ℕ)(hL:0<L)(u y:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10)(hy:Real.sqrt L < |y|):
 g L u y=0:=by
 obtain ⟨hr,hr1⟩:=source_r L hL u hu huL
 have hR:0<r L u:=by linarith
 have hL':0<(L:ℝ):=by exact_mod_cast hL
 have hY:(L:ℝ)<y^2:=by
   have H:=pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) (by decide:2≠0)
   rwa [Real.sq_sqrt hL'.le,sq_abs] at H
 have hR2:(r L u)^2≤1:=by simpa using pow_le_pow_left₀ hR.le hr1 2
 have hV:1≤y^2/((L:ℝ)*(r L u)^2):=(le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hR2 hL'.le])
 unfold g
 rw [max_eq_left (by linarith),zero_pow (by positivity),mul_zero]
theorem source_support (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(y:ℝ)(hy:Real.sqrt L < |y|):density L m y=0:=by
 unfold density
 rw [source_g_support L hL 0 y le_rfl (by positivity) hy,zero_add]
 apply integral_eq_zero_of_ae
 filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
 exact source_g_support L hL u y hu.1 (hu.2.trans hmL) hy
theorem source_int (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(j:ℕ):
 Integrable (fun y=>y^j*density L m y):=by
 let S:=Icc (-Real.sqrt L) (Real.sqrt L)
 let f:=fun y:ℝ=>y^j*density L m y
 have hM:Measurable f:=(measurable_id.pow_const j).mul (source_meas L m)
 have hF:IntegrableOn f S:=by
   apply Measure.integrableOn_of_bounded (M:=(Real.sqrt L)^j*(1+m)) (isCompact_Icc.measure_lt_top.ne) hM.aestronglyMeasurable
   filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
   have hh:|y|≤Real.sqrt L:=abs_le.mpr hy
   have hd:=source_density_bounds L hL m hm hmL y
   unfold f
   rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hd.1]
   exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh j) hd.2 hd.1 (by positivity)
 have he:f=S.indicator f:=by
   funext y
   by_cases hy:y∈S
   · simp [hy]
   · have hh:Real.sqrt L < |y|:=lt_of_not_ge (fun H=>hy (abs_le.mp H))
     simp [hy,f,source_support L hL m hm hmL y hh]
 change Integrable f volume
 rw [he]
 exact (integrable_indicator_iff measurableSet_Icc).mpr hF
#print axioms source_int
end
end LeeYangShellMomentsBase
