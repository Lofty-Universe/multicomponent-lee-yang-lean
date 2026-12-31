import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
namespace LeeYangShellNumeric
noncomputable section
theorem source_near_a (m a L:ℝ)(hm:1≤m)(ha:0≤a)(hL:1≤L)
    (h:a≤4*m+Real.sqrt a*(L^(-(1/3:ℝ)))):a≤9*m:=by
  have hpow : L^(-(1/3:ℝ))≤1:=Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hs:=Real.sq_sqrt ha
  have h1:Real.sqrt a*L^(-(1/3:ℝ))≤Real.sqrt a:=by
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hpow)]
  nlinarith [sq_nonneg (Real.sqrt a-1)]
theorem source_end (m:ℝ)(hm:1000000≤m):
    Real.exp (2*m^2)*((9*m)^(3/4:ℝ)+4)*(10^((12:ℝ)*m^2))^(-(1/6:ℝ))<1:=by
  have hm1:1≤9*m:=by linarith
  have hpoly:(9*m)^(3/4:ℝ)≤9*m:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hm1 (show (3/4:ℝ)≤1 by norm_num)
  have hpe: (9*m)^(3/4:ℝ)+4≤Real.exp (m^2):=by
    have h1:=Real.add_one_le_exp (m^2)
    nlinarith
  have hx:Real.exp (2:ℝ)<10:=by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have h:=Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have hlog:2<Real.log 10:=(Real.lt_log_iff_exp_lt (by norm_num)).mpr hx
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤10)]
  have heq: (12:ℝ)*m^2*(-(1/6:ℝ))= -2*m^2:=by ring
  rw [heq,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)]
  calc
    _ ≤ Real.exp (2*m^2)*Real.exp (m^2)*Real.exp (Real.log 10*(-2*m^2)):=by gcongr
    _ = Real.exp (2*m^2+m^2+Real.log 10*(-2*m^2)):=by rw [←Real.exp_add,←Real.exp_add]
    _ < 1:=by rw [←Real.exp_zero]; apply Real.exp_lt_exp.mpr; nlinarith [mul_pos (sub_pos.mpr hlog) (show 0<m^2 by positivity)]
#print axioms source_near_a
#print axioms source_end
end
end LeeYangShellNumeric
