import Mathlib.Analysis.Calculus.SmoothSeries
import LeeYangBoundedPSeries
open Set Filter
namespace LeeYangEntirePowerDerivative
noncomputable section
def series (a:ℕ→ℂ)(z:ℂ):ℂ:=∑'j,a j*z^j
def DA (a:ℕ→ℂ)(j:ℕ):ℂ:=(j+1:ℕ)*a (j+1)
def Good(a:ℕ→ℂ):Prop:=∀R:ℝ,0≤R→Summable (fun j=>‖a j‖*R^j)
theorem source_summable (a:ℕ→ℂ)(h:Good a)(z:ℂ):Summable (fun j=>a j*z^j):=by
  apply Summable.of_norm
  simpa only [norm_mul,norm_pow] using h ‖z‖ (norm_nonneg _)
theorem source_nat_le (j:ℕ):(j:ℝ)≤2^j:=by
  induction j with
  | zero=>norm_num
  | succ j ih=>
    rw [Nat.cast_succ,pow_succ]
    have H:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
    linarith
theorem source_Dgood (a:ℕ→ℂ)(h:Good a):Good (DA a):=by
  intro R hR
  let B:=max 1 R
  have hB:1≤B:=le_max_left _ _
  have hB':R≤B:=le_max_right _ _
  have H:=h (2*B) (by positivity)
  have H':Summable (fun j=>‖a (j+1)‖*(2*B)^(j+1)):=(summable_nat_add_iff 1).2 H
  apply H'.of_nonneg_of_le (fun j=>by positivity)
  intro j
  unfold DA
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ ((2:ℝ)^(j+1))*‖a (j+1)‖*B^(j+1):=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (source_nat_le _) (norm_nonneg _)
      · exact (pow_le_pow_left₀ hR hB' _).trans (by rw [pow_succ];nlinarith [pow_nonneg (show 0≤B by linarith) j])
      · positivity
      · positivity
    _ = _:=by rw [mul_pow];ring
theorem source_deriv (a:ℕ→ℂ)(h:Good a)(z:ℂ):HasDerivAt (series a) (series (DA a) z) z:=by
  let B:=max 1 (‖z‖+1)
  have hB:1≤B:=le_max_left _ _
  have hD:Good (DA a):=source_Dgood a h
  let g:ℕ→ℂ→ℂ:=fun j w=>a j*w^j
  let gp:ℕ→ℂ→ℂ:=fun j w=>a j*(j:ℂ)*w^(j-1)
  have hu:=h (2*B) (by positivity)
  have hbound:∀ j w,w∈Metric.ball z 1→‖gp j w‖≤‖a j‖*(2*B)^j:=by
    intro j w hw
    have hw':‖w‖≤B:=by
      have hh:‖w-z‖<1:=by simpa [Metric.mem_ball,dist_eq_norm] using hw
      have ht:=norm_add_le (w-z) z
      rw [sub_add_cancel] at ht
      exact (show ‖w‖≤‖z‖+1 by linarith).trans (le_max_right _ _)
    unfold gp
    simp only [norm_mul,Complex.norm_natCast,norm_pow]
    rw [mul_pow]
    have hp:‖w‖^(j-1)≤B^j:=by
      refine (pow_le_pow_left₀ (norm_nonneg _) hw' _).trans ?_
      exact pow_le_pow_right₀ hB (Nat.sub_le _ _)
    have hJ:=source_nat_le j
    calc
      _ ≤ ‖a j‖*(2:ℝ)^j*B^j:=by gcongr
      _ = _:=by ring
  have hterm (j:ℕ)(w:ℂ):HasDerivAt (g j) (gp j w) w:=by
    unfold g gp
    convert! (((hasDerivAt_id w).pow j).const_mul (a j)) using 1 <;> simp [id_eq] <;> ring
  have H:=hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball z 1).isPreconnected
    (fun j w _=>hterm j w) hbound (Metric.mem_ball_self one_pos) (source_summable a h z) (Metric.mem_ball_self one_pos)
  have he:(∑'j,gp j z)=series (DA a) z:=by
    have hSum:Summable (fun j=>gp j z):=hu.of_norm_bounded (f:=fun j=>gp j z) (fun j=>hbound j z (Metric.mem_ball_self one_pos))
    rw [hSum.tsum_eq_zero_add]
    simp only [gp,Nat.cast_zero,mul_zero,zero_mul,zero_add]
    unfold series DA
    apply tsum_congr
    intro j
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  rw [he] at H
  exact H
#print axioms source_Dgood
#print axioms source_deriv
end
end LeeYangEntirePowerDerivative
