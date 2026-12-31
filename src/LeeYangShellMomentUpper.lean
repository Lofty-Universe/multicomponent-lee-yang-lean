import LeeYangShellMomentsBase
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Filter Set
open scoped Topology
namespace LeeYangShellMomentUpper
open LeeYangShellDensity LeeYangShellMomentsBase
noncomputable section
set_option maxHeartbeats 1000000
theorem source_shell_integral (m:ℝ)(hm:0≤m)(y:ℝ):
 (∫u in Icc 0 m,y^2*Real.exp (-2*u*y^2))≤1/2:=by
 let F:=fun u:ℝ=>-Real.exp (-2*u*y^2)/2
 have hD:∀u:ℝ,HasDerivAt F (y^2*Real.exp (-2*u*y^2)) u:=by
   intro u
   have harg:=(((hasDerivAt_id u).const_mul (-2)).mul_const (y^2))
   have H:=(harg.exp.neg).div_const 2
   convert! H using 1 <;> try rfl
   simp only [id_eq]
   ring
 have hC:Continuous (fun u:ℝ=>y^2*Real.exp (-2*u*y^2)):=by fun_prop
 have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=m) (fun u _=>hD u) (hC.intervalIntegrable 0 m)
 rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hm,H]
 unfold F
 norm_num
 linarith [Real.exp_pos (-(2*m*y^2))]
theorem source_point (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(y:ℝ):
 y^2*density L m y≤(y^2+1/2)*Real.exp (-y^4/2):=by
 have hInt:=source_g_int L hL m hm hmL y
 have hT:Continuous (fun u:ℝ=>y^2*Real.exp (-2*u*y^2)*Real.exp (-y^4/2)):=by fun_prop
 have H:(∫u in Icc 0 m,y^2*g L u y)≤∫u in Icc 0 m,y^2*Real.exp (-2*u*y^2)*Real.exp (-y^4/2):=by
   apply setIntegral_mono_on (hInt.const_mul _) (hT.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
   intro u hu
   rw [mul_assoc,←Real.exp_add]
   simpa [sub_eq_add_neg,neg_div] using mul_le_mul_of_nonneg_left (source_upper L hL u y hu.1 (hu.2.trans hmL)) (sq_nonneg y)
 rw [integral_const_mul,integral_mul_const] at H
 have h0:=source_upper L hL 0 y le_rfl (by positivity)
 norm_num at h0
 have hShell:=mul_le_mul_of_nonneg_right (source_shell_integral m hm y) (Real.exp_pos (-y^4/2)).le
 have hS:=H.trans hShell
 unfold density
 rw [mul_add,add_mul]
 exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [neg_div] using h0) (sq_nonneg y)) hS
theorem source_tail :
 IntegrableOn (fun y:ℝ=>y^3*Real.exp (-y^4/2)) (Ioi 1)∧
 (∫y in Ioi (1:ℝ),y^3*Real.exp (-y^4/2))=Real.exp (-1/2)/2:=by
 let F:=fun y:ℝ=>-Real.exp (-y^4/2)/2
 have hD:∀y∈Ici (1:ℝ),HasDerivAt F (y^3*Real.exp (-y^4/2)) y:=by
   intro y _
   have H:=((((hasDerivAt_id y).pow 4).neg.div_const 2).exp.neg).div_const 2
   convert! H using 1 <;> try rfl
   simp only [id_eq,Pi.neg_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,mul_one]
   ring
 have hL:Tendsto F atTop (𝓝 0):=by
   have hPow:Tendsto (fun y:ℝ=>y^4) atTop atTop:=tendsto_pow_atTop (by decide:4≠0)
   have ht:Tendsto (fun y:ℝ=>-(y^4)/2) atTop atBot:=(tendsto_neg_atTop_atBot.comp hPow).atBot_div_const (by norm_num)
   have hE:=Real.tendsto_exp_atBot.comp ht
   simpa [F,Function.comp_def] using hE.neg.div_const 2
 have hPos:∀y∈Ioi (1:ℝ),0≤y^3*Real.exp (-y^4/2):=fun y hy=>mul_nonneg (pow_nonneg (by linarith [show 1<y from hy]) _) (Real.exp_pos _).le
 refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hPos hL,?_⟩
 rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hPos hL]
 norm_num [F] <;> ring
theorem source_M2 (L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10):
 moment L m 2<3:=by
 let f:=fun y:ℝ=>y^2*density L m y
 have hInt:Integrable f:=source_int L hL m hm hmL 2
 have hEven:∀y,f (-y)=f y:=by intro y; simp [f,density,g,neg_sq]
 have he:moment L m 2=2*∫y in Ioi (0:ℝ),f y:=by
   unfold moment
   change (∫y,f y)=_
   have h:=integral_comp_abs (f:=f)
   have H:(fun y=>f |y|)=f:=by funext y;by_cases hy:0≤y <;> simp [abs_of_nonneg,abs_of_neg,hy,lt_of_not_ge,hEven]
   rw [H] at h
   exact h
 have hC:(∫y in Ioc (0:ℝ) 1,f y)≤5/6:=by
   have hCont:Continuous (fun y:ℝ=>y^2+1/2):=by fun_prop
   have H:(∫y in Ioc (0:ℝ) 1,f y)≤∫y in Ioc (0:ℝ) 1,y^2+1/2:=by
     apply setIntegral_mono_on hInt.integrableOn ((hCont.intervalIntegrable 0 1).1) measurableSet_Ioc
     intro y hy
     exact (source_point L hL m hm hmL y).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y^2)])))
   refine H.trans_eq ?_
   rw [←intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_add (continuous_pow 2 |>.intervalIntegrable _ _) (intervalIntegrable_const),integral_pow,intervalIntegral.integral_const]
   norm_num
 have hTail:(∫y in Ioi (1:ℝ),f y)≤3/2*(Real.exp (-1/2)/2):=by
   obtain ⟨hT,hE⟩:=source_tail
   calc
     _≤∫y in Ioi (1:ℝ),(3/2:ℝ)*(y^3*Real.exp (-y^4/2)):=by
       apply setIntegral_mono_on hInt.integrableOn (hT.const_mul _) measurableSet_Ioi
       intro y hy
       refine (source_point L hL m hm hmL y).trans ?_
       have hh:1<y:=hy
       have hCoeff:y^2+1/2≤(3/2:ℝ)*y^3:=by nlinarith [mul_nonneg (sq_nonneg y) (show 0≤y-1 by linarith),mul_nonneg (show 0≤y by linarith) (show 0≤y-1 by linarith)]
       simpa [mul_assoc] using mul_le_mul_of_nonneg_right hCoeff (Real.exp_pos _).le
     _=_:=by rw [integral_const_mul,hE]
 have hSet:Ioi (0:ℝ)=Ioc 0 1∪Ioi 1:=by ext y;simp
 have hDis:Disjoint (Ioc (0:ℝ) 1) (Ioi 1):=Set.disjoint_left.mpr (fun y hy h=>not_lt_of_ge hy.2 h)
 rw [he,hSet,setIntegral_union hDis measurableSet_Ioi hInt.integrableOn hInt.integrableOn]
 have hExp:Real.exp (-1/2)<8/9:=by
   rw [show -1/2=-(1/2:ℝ) by ring,Real.exp_neg,inv_eq_one_div]
   have H:=Real.add_one_le_exp (1/2:ℝ)
   exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
 linarith
#print axioms source_M2
end
end LeeYangShellMomentUpper
