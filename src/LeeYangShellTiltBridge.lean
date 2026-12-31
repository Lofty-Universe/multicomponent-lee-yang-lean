import LeeYangShellMomentsBase
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open MeasureTheory Set
namespace LeeYangShellTiltBridge
open LeeYangShellDensity LeeYangShellMomentsBase
noncomputable section
set_option maxHeartbeats 1000000
def sphereSlice (L:ℕ)(u x:ℝ):ℝ:=(max 0 (1-x^2/(r L u)^2))^(L^2)
-- Exact coordinate slice density premise, up to a fixed positive C, from the original sphere.
def coordinateSlice (C:ℝ)(L:ℕ)(u x:ℝ):ℝ:=C/(r L u)*sphereSlice L u x
def lambdaSlice (L:ℕ)(m x:ℝ):ℝ:=sphereSlice L 0 x+∫u in Icc 0 m,sphereSlice L u x
theorem source_weight_cancel (C:ℝ)(L:ℕ)(hL:0<L)(m:ℝ)(hm:0≤m)(hmL:m≤(L:ℝ)/10)(x:ℝ):
 coordinateSlice C L 0 x+∫u in Icc 0 m,r L u*coordinateSlice C L u x=C*lambdaSlice L m x:=by
 have he:∀u∈Icc 0 m,r L u*coordinateSlice C L u x=C*sphereSlice L u x:=by
   intro u hu
   have hr:0<r L u:=by linarith [(source_r L hL u hu.1 (hu.2.trans hmL)).1]
   unfold coordinateSlice
   field_simp [hr.ne'] <;> ring
 rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul]
 simp [coordinateSlice,r,lambdaSlice,mul_add]
theorem source_component (L:ℕ)(hL:0<L)(u x:ℝ):
 Real.exp (((L:ℝ)^2)*x^2)*sphereSlice L u x=g L u (Real.sqrt L*x):=by
 have hLp:0<(L:ℝ):=by exact_mod_cast hL
 have hS:=Real.sq_sqrt hLp.le
 unfold g sphereSlice
 rw [mul_pow,hS]
 congr 2
 · ring
 · have hh:(L:ℝ)*x^2/((L:ℝ)*(r L u)^2)=x^2/(r L u)^2:=by
     rw [mul_div_assoc,show (L:ℝ)*(x^2/((L:ℝ)*(r L u)^2))=x^2/(r L u)^2 by
       by_cases h:r L u=0
       · simp [h]
       · field_simp [hLp.ne',h] <;> ring]
   rw [hh]
theorem source_density (L:ℕ)(hL:0<L)(m x:ℝ):
 Real.exp (((L:ℝ)^2)*x^2)*lambdaSlice L m x=density L m (Real.sqrt L*x):=by
 unfold lambdaSlice density
 rw [mul_add,←integral_const_mul,source_component L hL 0 x]
 congr 1
 apply integral_congr_ae
 exact ae_of_all _ (fun u=>source_component L hL u x)
theorem source_change (L:ℕ)(hL:0<L)(m:ℝ)(φ:ℝ→ℝ):
 (∫x:ℝ,φ (Real.sqrt L*x)*Real.exp (((L:ℝ)^2)*x^2)*lambdaSlice L m x)=
  (1/Real.sqrt L)*(∫y:ℝ,φ y*density L m y):=by
 have hS:0<Real.sqrt L:=Real.sqrt_pos.2 (by exact_mod_cast hL)
 simp_rw [mul_assoc,source_density L hL]
 have H:=Measure.integral_comp_mul_left (fun y:ℝ=>φ y*density L m y) (Real.sqrt L)
 simpa [one_div,abs_of_nonneg (inv_nonneg.mpr hS.le),smul_eq_mul] using H
theorem source_interaction_cancel (L:ℕ)(c:ℝ)(xnorm xfirst:ℝ):
 Real.exp ((L:ℝ)^2*xfirst^2-c*xnorm^2)*Real.exp (c*xnorm^2)=Real.exp ((L:ℝ)^2*xfirst^2):=by rw [←Real.exp_add];congr 1;ring
#print axioms source_weight_cancel
#print axioms source_change
#print axioms source_interaction_cancel
end
end LeeYangShellTiltBridge
