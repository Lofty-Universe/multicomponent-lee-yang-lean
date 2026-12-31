import LeeYangHadamardProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Set Filter Finset
open scoped BigOperators Topology
namespace LeeYangHadamardFactorLower
open LeeYangHadamardProduct
noncomputable section
theorem source_small_log (g:Bool)(w:ℂ)(hw:‖w‖≤1/2):
    -2*‖w‖^(degree g)≤Real.log ‖factor g w‖:=by
  have hne:1-w≠0:=by intro he;have h:w=1:=(sub_eq_zero.mp he).symm;rw [h,norm_one] at hw;norm_num at hw
  have hlog:Real.log ‖1-w‖=(Complex.log (1-w)).re:=(Complex.log_re _).symm
  cases g
  · simp only [factor,degree,Bool.false_eq_true,if_false,pow_one]
    rw [hlog]
    have H:=Complex.norm_log_one_add_half_le_self (z:=-w) (by simpa using hw)
    rw [norm_neg,←sub_eq_add_neg] at H
    linarith [Complex.abs_re_le_norm (Complex.log (1-w)),neg_abs_le (Complex.log (1-w)).re,norm_nonneg w]
  · simp only [factor,degree,if_true,norm_mul,Complex.norm_exp]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hne) (Real.exp_ne_zero _),Real.log_exp,hlog]
    have H:=Complex.norm_log_one_add_sub_self_le (z:=-w) (by rw [norm_neg];linarith)
    rw [norm_neg,←sub_eq_add_neg,sub_neg_eq_add] at H
    have H':‖w‖^2*(1-‖w‖)⁻¹/2≤2*‖w‖^2:=by
      rw [←div_eq_mul_inv,div_div]
      apply (div_le_iff₀ (show 0<(1-‖w‖)*2 by linarith)).mpr
      nlinarith [mul_nonneg (sq_nonneg ‖w‖) (show 0≤1-2*‖w‖ by linarith)]
    have H2:‖Complex.log (1-w)+w‖≤2*‖w‖^2:=H.trans H'
    have H3:-(2*‖w‖^2)≤(Complex.log (1-w)+w).re:=by linarith [Complex.abs_re_le_norm (Complex.log (1-w)+w),neg_abs_le ((Complex.log (1-w)+w).re)]
    simpa only [Complex.add_re,neg_mul] using H3
theorem source_large_log (g:Bool)(w:ℂ)(q L:ℝ)(hq:0<q)(hguard:g=true→1≤q)(hL:0≤L)
    (hw:1/2≤‖w‖)(hb:Real.exp (-L)≤‖1-w‖):
    -(2^q*(L+1))*‖w‖^q≤Real.log ‖factor g w‖:=by
  have hw0:0<‖w‖:=by linarith
  have hB:0<‖1-w‖:=(Real.exp_pos _).trans_le hb
  have H:=Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at H
  have hP:1≤(2:ℝ)^q*‖w‖^q:=by
    rw [←Real.mul_rpow (by norm_num) hw0.le]
    exact Real.one_le_rpow (by linarith) hq.le
  have hC:0≤(2:ℝ)^q:=by positivity
  have hA:L≤(2:ℝ)^q*L*‖w‖^q:=by
    have :=mul_le_mul_of_nonneg_left hP hL
    nlinarith
  cases hg:g
  · simp [factor,hg]
    linarith [mul_nonneg hC (Real.rpow_nonneg hw0.le q),hA]
  · simp [factor,hg,norm_mul,Complex.norm_exp]
    rw [Real.log_mul hB.ne' (Real.exp_ne_zero _),Real.log_exp]
    have hq1:1≤q:=hguard hg
    have hW:‖w‖≤(2:ℝ)^q*‖w‖^q:=by
      calc
        _≤2*‖w‖:=by linarith
        _=(2*‖w‖)^(1:ℝ):=by rw [Real.rpow_one]
        _≤(2*‖w‖)^q:=Real.rpow_le_rpow_of_exponent_le (by linarith) hq1
        _=_:=Real.mul_rpow (by norm_num) hw0.le
    linarith [Complex.abs_re_le_norm w,neg_abs_le w.re,hA]
#print axioms source_small_log
#print axioms source_large_log
end
end LeeYangHadamardFactorLower