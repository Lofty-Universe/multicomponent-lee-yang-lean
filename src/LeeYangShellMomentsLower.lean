import LeeYangShellMomentsBase
import Mathlib.Analysis.Complex.ExponentialBounds
open MeasureTheory Set
namespace LeeYangShellMomentsLower
open LeeYangShellDensity LeeYangShellMomentsBase
noncomputable section
set_option maxHeartbeats 1000000
theorem source_g_small (L:ℕ)(hL:4≤L)(m:ℝ)(hm:1≤m)(hmL:m≤(L:ℝ)/10)(u y:ℝ)(hu:0≤u)(hum:u≤m)(hy:|y|≤1/(2*Real.sqrt m)):
 Real.exp (-1)≤g L u y:=by
 have hL0:0<L:=by omega
 obtain ⟨hr,hr1⟩:=source_r L hL0 u hu (hum.trans hmL)
 have hR:0<r L u:=by linarith
 have hs:0<Real.sqrt m:=Real.sqrt_pos.2 (by linarith)
 have hs1:1≤Real.sqrt m:=by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt hm
 have hy1:|y|≤1:=hy.trans ((div_le_one (by positivity)).mpr (by linarith))
 have hY:y^2≤1/(4*m):=by
   have H:=pow_le_pow_left₀ (abs_nonneg _) hy 2
   rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt (by linarith)] at H
   norm_num at H
   rw [show 1/(4*m)=m⁻¹*(1/4) by field_simp <;> ring]
   exact H
 have hy4:y^4≤1/16:=by
   have H:y^2≤1/4:=hY.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
   have h:=pow_le_pow_left₀ (sq_nonneg y) H 2
   nlinarith
 have hRy:(1/2:ℝ)≤(r L u)^4:=by
   have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤9/10) hr 4
   norm_num at h
   linarith
 have hThird:3*u*y^2≤3/4:=by
   have h1:=mul_le_mul_of_nonneg_left hY (show 0≤3*u by positivity)
   have h2:3*u*(1/(4*m))≤3/4:=by apply (le_of_eq_of_le (by ring:3*u*(1/(4*m))=(3*u)/(4*m)));exact (div_le_iff₀ (by positivity)).mpr (by linarith)
   exact h1.trans h2
 have hFourth:y^4/(r L u)^4≤1/4:=(div_le_iff₀ (by positivity)).mpr (by linarith)
 refine (Real.exp_le_exp.mpr ?_).trans (source_lower L hL u y hu (hum.trans hmL) hy1)
 linarith
theorem source_density_small (L:ℕ)(hL:4≤L)(m:ℝ)(hm:1≤m)(hmL:m≤(L:ℝ)/10)(y:ℝ)(hy:|y|≤1/(2*Real.sqrt m)):
 m*Real.exp (-1)≤density L m y:=by
 have hL0:0<L:=by omega
 have H:(∫u in Icc 0 m,Real.exp (-1))≤∫u in Icc 0 m,g L u y:=by
   apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) (source_g_int L hL0 m (by linarith) hmL y) measurableSet_Icc
   intro u hu
   exact source_g_small L hL m hm hmL u y hu.1 hu.2 hy
 rw [setIntegral_const,Real.volume_real_Icc] at H
 simp [show 0≤m by linarith,smul_eq_mul] at H
 unfold density
 linarith [source_nonneg L 0 y]
theorem source_M0 (L:ℕ)(hL:4≤L)(m:ℝ)(hm:1000000≤m)(hmL:m≤(L:ℝ)/10):
 300<moment L m 0:=by
 have hL0:0<L:=by omega
 have hs:0<Real.sqrt m:=Real.sqrt_pos.2 (by linarith)
 have hs1000:(1000:ℝ)≤Real.sqrt m:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num;linarith)
 let a:ℝ:=1/(2*Real.sqrt m)
 have ha:0≤a:=by unfold a;positivity
 have hInt:Integrable (density L m):=by simpa using source_int L hL0 m (by linarith) hmL 0
 have hNon:∀y,0≤density L m y:=fun y=>(source_density_bounds L hL0 m (by linarith) hmL y).1
 have H:(∫y in Icc (-a) a,m*Real.exp (-1))≤∫y in Icc (-a) a,density L m y:=by
   apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) hInt.integrableOn measurableSet_Icc
   intro y hy
   exact source_density_small L hL m (by linarith) hmL y (abs_le.mpr hy)
 have H2:=setIntegral_le_integral (s:=Icc (-a) a) hInt (ae_of_all _ hNon)
 have hC:(∫y in Icc (-a) a,m*Real.exp (-1))=Real.sqrt m/Real.exp 1:=by
   rw [setIntegral_const,Real.volume_real_Icc]
   simp only [smul_eq_mul,sub_neg_eq_add,max_eq_left (add_nonneg ha ha),Real.exp_neg]
   unfold a
   field_simp [hs.ne']
   nlinarith [Real.sq_sqrt (by linarith:0≤m)]
 rw [hC] at H
 have hE:300<Real.sqrt m/Real.exp 1:=(lt_div_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_three])
 exact hE.trans_le (H.trans (by simpa [moment] using H2))
theorem source_M4 (L:ℕ)(hL:4≤L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10):
 1/10<moment L m 4:=by
 have hL0:0<L:=by omega
 have hInt:=source_int L hL0 m hm hmL 4
 have hNon:∀y,0≤y^4*density L m y:=fun y=>mul_nonneg (by positivity) (source_density_bounds L hL0 m hm hmL y).1
 have H:(∫y in Icc (-1:ℝ) 1,y^4*Real.exp (-1))≤∫y in Icc (-1:ℝ) 1,y^4*density L m y:=by
   have hcont:Continuous (fun y:ℝ=>y^4*Real.exp (-1)):=by fun_prop
   apply setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc) hInt.integrableOn measurableSet_Icc
   intro y hy
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hY:|y|≤1:=abs_le.mpr hy
   have hY4:y^4≤1:=by
     have hh:=pow_le_pow_left₀ (sq_nonneg y) ((sq_le_one_iff_abs_le_one y).2 hY) 2
     nlinarith
   have hG:Real.exp (-1)≤g L 0 y:=by
     refine (Real.exp_le_exp.mpr ?_).trans (source_lower L hL 0 y le_rfl (by positivity) hY)
     simp [r]
     linarith
   unfold density
   exact hG.trans (le_add_of_nonneg_right (integral_nonneg (source_nonneg L · y)))
 have H2:=setIntegral_le_integral (s:=Icc (-1:ℝ) 1) hInt (ae_of_all _ hNon)
 have hC:(∫y in Icc (-1:ℝ) 1,y^4*Real.exp (-1))=2/(5*Real.exp 1):=by
   rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_mul_const,integral_pow,Real.exp_neg]
   norm_num
   ring
 rw [hC] at H
 have hE:1/10<2/(5*Real.exp 1):=(lt_div_iff₀ (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
 exact hE.trans_le (H.trans H2)
#print axioms source_M0
#print axioms source_M4
end
end LeeYangShellMomentsLower
