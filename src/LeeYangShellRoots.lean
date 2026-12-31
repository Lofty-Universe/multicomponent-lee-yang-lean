import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open BigOperators Finset
namespace LeeYangShellRoots
noncomputable section
theorem source_left_factor (z:ℂ)(hz:z.re≤0)(r ξ:ℝ)(hr:0≤r)(hr1:r≤1)(hξ:0<ξ):
    ‖1-(r^2:ℝ)*z/ξ‖≤‖1-z/ξ‖:=by
  have hh:0≤1-r^2:=by nlinarith
  have hX:0≤Complex.normSq (z/ξ):=Complex.normSq_nonneg _
  have hRe:(z/ξ).re≤0:=by rw [Complex.div_ofReal_re];exact div_nonpos_of_nonpos_of_nonneg hz hξ.le
  have hEq:Complex.normSq (1-(r^2:ℝ)*z/ξ)=1-2*r^2*(z/ξ).re+r^4*Complex.normSq (z/ξ):=by
    rw [mul_div_assoc]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    ring
  have hEq':Complex.normSq (1-z/ξ)=1-2*(z/ξ).re+Complex.normSq (z/ξ):=by
    simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have hR:0≤1-r^4:=by nlinarith [sq_nonneg (r^2),mul_nonneg hh (show 0≤1+r^2 by positivity)]
  have hD:Complex.normSq (1-(r^2:ℝ)*z/ξ)≤Complex.normSq (1-z/ξ):=by
    rw [hEq,hEq']
    nlinarith [mul_nonneg hh (neg_nonneg.mpr hRe),mul_nonneg hR hX]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [Complex.sq_norm] using hD)
theorem source_pair_large (a:ℂ)(ha:a≠0)(ξ:ℝ)(hξ:0<ξ):
    Filter.Tendsto (fun t:ℝ=>‖1+(t:ℂ)/a‖^2/(1+t/ξ)) Filter.atTop Filter.atTop:=by
  have hc:0<Complex.normSq a:=Complex.normSq_pos.mpr ha
  have hEq(t:ℝ):‖1+(t:ℂ)/a‖^2=1+2*t*(a⁻¹).re+t^2*Complex.normSq a⁻¹:=by
    rw [Complex.sq_norm,div_eq_mul_inv]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    ring
  have hpos:0<Complex.normSq a⁻¹:=Complex.normSq_pos.mpr (inv_ne_zero ha)
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [Filter.eventually_ge_atTop (max 1 (max (4*|(a⁻¹).re|/(Complex.normSq a⁻¹)) (2*(|b|+1)*(1+ξ⁻¹)/(Complex.normSq a⁻¹))))] with t ht
  have ht1:1≤t:=le_trans (le_max_left _ _) ht
  have ht2:4*|(a⁻¹).re|/(Complex.normSq a⁻¹)≤t:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht3:2*(|b|+1)*(1+ξ⁻¹)/(Complex.normSq a⁻¹)≤t:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hD:0<1+t/ξ:=by positivity
  rw [hEq,le_div_iff₀ hD,div_eq_mul_inv]
  rw [div_le_iff₀ hpos] at ht2 ht3
  have ht0:0≤t:=by linarith
  have hn:0≤ξ⁻¹:=by positivity
  have hL:2*t*(a⁻¹).re≥ -(2*t*|(a⁻¹).re|):=by nlinarith [mul_nonneg ht0 (show 0≤(a⁻¹).re+|(a⁻¹).re| by linarith [neg_abs_le (a⁻¹).re])]
  have hQ:4*t*|(a⁻¹).re|≤t^2*Complex.normSq a⁻¹:=by nlinarith [mul_nonneg ht0 (show 0≤t*Complex.normSq a⁻¹-4*|(a⁻¹).re| by linarith)]
  have hB:2*t*(|b|+1)*(1+ξ⁻¹)≤ t^2*Complex.normSq a⁻¹:=by nlinarith [mul_nonneg ht0 (show 0≤t*Complex.normSq a⁻¹-2*(|b|+1)*(1+ξ⁻¹) by linarith)]
  have h3:b*(1+t*ξ⁻¹)≤t*(|b|+1)*(1+ξ⁻¹):=by
    calc
      b*(1+t*ξ⁻¹)≤ |b| * (1+t*ξ⁻¹):=mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
      _≤ |b| * (t+t*ξ⁻¹):=mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
      _≤t*(|b|+1)*(1+ξ⁻¹):=by
        have hp:0≤t*(1+ξ⁻¹):=by positivity
        nlinarith
  linarith
#print axioms source_left_factor
#print axioms source_pair_large
end
end LeeYangShellRoots
