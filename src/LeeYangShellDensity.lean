import LeeYangShellLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace LeeYangShellDensity
noncomputable section
def r (L:ℕ)(u:ℝ):ℝ:=1-u/L
def g (L:ℕ)(u y:ℝ):ℝ:=Real.exp ((L:ℝ)*y^2)*(max 0 (1-y^2/((L:ℝ)*(r L u)^2)))^(L^2)
theorem source_r (L:ℕ)(hL:0<L)(u:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10):
 9/10≤r L u∧r L u≤1:=by
 have hLp:0<(L:ℝ):=by exact_mod_cast hL
 unfold r
 constructor
 · have h: u/(L:ℝ)≤1/10:=(div_le_iff₀ hLp).mpr (by linarith)
   linarith
 · linarith [div_nonneg hu hLp.le]
theorem source_r_gap (L:ℕ)(hL:0<L)(u:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10):
 2*u≤(L:ℝ)*((r L u)⁻¹^2-1)∧(L:ℝ)*((r L u)⁻¹^2-1)≤3*u:=by
 obtain ⟨hr,hr1⟩:=source_r L hL u hu huL
 have hR:0<r L u:=by linarith
 have hLp:0<(L:ℝ):=by exact_mod_cast hL
 have hE:(L:ℝ)*((r L u)⁻¹^2-1)=u*(1+r L u)/(r L u)^2:=by
   field_simp [hR.ne']
   have he:(L:ℝ)*(1-r L u)=u:=by unfold r;field_simp <;> ring
   nlinarith [congrArg (fun x:ℝ=>x*(1+r L u)) he]
 rw [hE]
 constructor
 · apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
   have H:2*(r L u)^2≤1+r L u:=by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hr1)]
   nlinarith [mul_le_mul_of_nonneg_left H hu]
 · apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
   have H:1+r L u≤3*(r L u)^2:=by nlinarith [sq_nonneg (r L u-9/10)]
   nlinarith [mul_le_mul_of_nonneg_left H hu]
theorem source_nonneg (L:ℕ)(u y:ℝ):0≤g L u y:=by unfold g;positivity
theorem source_eq (L:ℕ)(hL:0<L)(u y:ℝ)(hv:y^2/((L:ℝ)*(r L u)^2)<1):
 g L u y=Real.exp ((L:ℝ)*y^2+((L:ℝ)^2)*Real.log (1-y^2/((L:ℝ)*(r L u)^2))) :=by
 unfold g
 rw [max_eq_right (by linarith),Real.exp_add]
 congr 1
 rw [show (L:ℝ)^2=((L^2:ℕ):ℝ) by push_cast;rfl,Real.exp_nat_mul,Real.exp_log (by linarith)]
theorem source_upper (L:ℕ)(hL:0<L)(u y:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10):
 g L u y≤Real.exp (-2*u*y^2-y^4/2):=by
 obtain ⟨hr,hr1⟩:=source_r L hL u hu huL
 have hR:0<r L u:=by linarith
 have hLp:0<(L:ℝ):=by exact_mod_cast hL
 let v:=y^2/((L:ℝ)*(r L u)^2)
 by_cases hv:v<1
 · rw [source_eq L hL u y hv]
   apply Real.exp_le_exp.mpr
   have hLog:=LeeYangShellLog.source_upper v (by unfold v;positivity) hv
   have he:(L:ℝ)*y^2+(L:ℝ)^2*(-v-v^2/2)=-(L:ℝ)*((r L u)⁻¹^2-1)*y^2-y^4/(2*(r L u)^4):=by unfold v;field_simp [hLp.ne',hR.ne'] <;> ring
   have hR4:(r L u)^4≤1:=by simpa using pow_le_pow_left₀ hR.le hr1 4
   have hF:y^4/2≤y^4/(2*(r L u)^4):=div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
   have hGap:2*u*y^2≤(L:ℝ)*((r L u)⁻¹^2-1)*y^2:=mul_le_mul_of_nonneg_right (source_r_gap L hL u hu huL).1 (sq_nonneg y)
   have H:=mul_le_mul_of_nonneg_left hLog (sq_nonneg (L:ℝ))
   change (L:ℝ)*y^2+(L:ℝ)^2*Real.log (1-v)≤_
   calc
     _≤(L:ℝ)*y^2+(L:ℝ)^2*(-v-v^2/2):=by linarith
     _=_:=he
     _≤_:=by linarith
 · unfold g
   change Real.exp ((L:ℝ)*y^2)*(max 0 (1-v))^(L^2)≤_
   rw [max_eq_left (by linarith),zero_pow (by positivity),mul_zero]
   positivity
theorem source_lower (L:ℕ)(hL:4≤L)(u y:ℝ)(hu:0≤u)(huL:u≤(L:ℝ)/10)(hy:|y|≤1):
 Real.exp (-3*u*y^2-y^4/(r L u)^4)≤g L u y:=by
 have hL0:0<L:=by omega
 obtain ⟨hr,hr1⟩:=source_r L hL0 u hu huL
 have hR:0<r L u:=by linarith
 have hLp:0<(L:ℝ):=by exact_mod_cast hL0
 let v:=y^2/((L:ℝ)*(r L u)^2)
 have hy2:y^2≤1:=(sq_le_one_iff_abs_le_one y).2 hy
 have hv:v≤1/2:=by
   unfold v
   apply (div_le_iff₀ (by positivity)).mpr
   have hL':4≤(L:ℝ):=by exact_mod_cast hL
   have hRs:(9/10:ℝ)^2≤(r L u)^2:=pow_le_pow_left₀ (by norm_num) hr 2
   nlinarith [mul_le_mul_of_nonneg_right hL' (sq_nonneg (r L u))]
 rw [source_eq L hL0 u y (by linarith)]
 apply Real.exp_le_exp.mpr
 have hLog:=LeeYangShellLog.source_lower v (by unfold v;positivity) hv
 have he:(L:ℝ)*y^2+(L:ℝ)^2*(-v-v^2)=-(L:ℝ)*((r L u)⁻¹^2-1)*y^2-y^4/(r L u)^4:=by unfold v;field_simp [hLp.ne',hR.ne'] <;> ring
 have H:=mul_le_mul_of_nonneg_left hLog (sq_nonneg (L:ℝ))
 have hGap:(L:ℝ)*((r L u)⁻¹^2-1)*y^2≤3*u*y^2:=mul_le_mul_of_nonneg_right (source_r_gap L hL0 u hu huL).2 (sq_nonneg y)
 change _≤(L:ℝ)*y^2+(L:ℝ)^2*Real.log (1-v)
 calc
   _≤ -(L:ℝ)*((r L u)⁻¹^2-1)*y^2-y^4/(r L u)^4:=by linarith
   _=_:=he.symm
   _≤_:=by linarith
#print axioms source_upper
#print axioms source_lower
end
end LeeYangShellDensity
