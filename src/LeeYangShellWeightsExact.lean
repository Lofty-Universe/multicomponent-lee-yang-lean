import LeeYangShellNumeric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set
namespace LeeYangShellWeightsExact
noncomputable section
def r (L u:ℝ):ℝ:=1-u/L
-- Write explicitly to avoid parsing inverse of the natural exponent.
def D (L u:ℝ):ℝ:=(1+1/L^2)*L*(((r L u)^2)⁻¹-1)
def DD (L u:ℝ):ℝ:=2*(1+1/L^2)/(r L u)^3
def logf(L u:ℝ):ℝ:= -(L^2)*Real.log (r L u)-((L^2-1)/2-L)*(1-(r L u)^2)
def logf' (L u:ℝ):ℝ:=(L^2*(1-(r L u)^2)+(1+2*L)*(r L u)^2)/(L*r L u)
def f (L u:ℝ):ℝ:=Real.exp (logf L u)
theorem rDeriv (L u:ℝ):HasDerivAt (r L) (-1/L) u:=by
  convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).div_const L) using 1 <;> first | rfl | simp [r,Pi.sub_apply,div_eq_mul_inv]
theorem source_dDeriv (L u:ℝ)(hL:0<L)(hu:u<L):
    HasDerivAt (D L) (DD L u) u:=by
  have hr:0<r L u:=by unfold r; apply sub_pos.mpr; exact (div_lt_one hL).mpr hu
  have hR:=((rDeriv L u).pow 2).inv (pow_ne_zero 2 hr.ne')
  convert ((hR.sub_const 1).const_mul ((1+1/L^2)*L)) using 1
  all_goals first | rfl | (funext v; rfl) | (simp only [DD, Nat.cast_ofNat,pow_one,Pi.pow_apply,Pi.inv_apply]; field_simp; ring)
theorem source_DD_lower (L u:ℝ)(hL:0<L)(hu0:0≤u)(hu:u<L):2≤DD L u:=by
  have hr:0<r L u:=by unfold r; apply sub_pos.mpr; exact (div_lt_one hL).mpr hu
  have hr1:r L u≤1:=by unfold r; linarith [div_nonneg hu0 hL.le]
  unfold DD
  apply (le_div_iff₀ (by positivity : 0<(r L u)^3)).mpr
  have h3:(r L u)^3≤1:=by simpa using pow_le_pow_left₀ hr.le hr1 3
  linarith [show 0≤1/L^2 by positivity]
theorem source_DD_upper (L u:ℝ)(hL:10≤L)(hu0:0≤u)(hu:u≤L/10):DD L u≤4:=by
  have hLp:0<L:=by linarith
  have hr:9/10≤r L u:=by
    unfold r
    have hh:u/L≤1/10:=(div_le_iff₀ hLp).mpr (by linarith)
    linarith
  have h3:(9/10:ℝ)^3≤(r L u)^3:=pow_le_pow_left₀ (by norm_num) hr 3
  have hinv:1/L^2≤1/100:=by
    apply (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).mpr
    nlinarith
  unfold DD
  apply (div_le_iff₀ (by positivity : 0<(r L u)^3)).mpr
  linarith
theorem source_d_bound (L m:ℝ)(hL:10≤L)(hm:0≤m)(hmL:m≤L/10):D L m≤4*m:=by
  have hLp:0<L:=by linarith
  have hlt:m<L:=by linarith
  have hd:ContinuousOn (D L) (Icc 0 m):=by
    intro u hu
    exact (source_dDeriv L u hLp (hu.2.trans_lt hlt)).continuousAt.continuousWithinAt
  have hh:∀u∈interior (Icc (0:ℝ) m),deriv (D L) u≤4:=by
    rw [interior_Icc]; intro u hu
    rw [(source_dDeriv L u hLp (hu.2.trans hlt)).deriv]
    exact source_DD_upper L u hL hu.1.le (hu.2.le.trans hmL)
  have h:= (convex_Icc (0:ℝ) m).image_sub_le_mul_sub_of_deriv_le hd
    (fun u hu=>(source_dDeriv L u hLp ((interior_subset hu).2.trans_lt hlt)).differentiableAt.differentiableWithinAt)
    hh 0 (show 0∈Icc 0 m from ⟨le_rfl,hm⟩) m (show m∈Icc 0 m from ⟨hm,le_rfl⟩) hm
  simpa [D,r] using h
theorem source_logfDeriv (L u:ℝ)(hL:0<L)(hu:u<L):
    HasDerivAt (logf L) (logf' L u) u:=by
  have hr:0<r L u:=by unfold r; apply sub_pos.mpr; exact (div_lt_one hL).mpr hu
  have h1:=((rDeriv L u).log hr.ne').const_mul (-(L^2))
  have h2:=((hasDerivAt_const u (1:ℝ)).sub ((rDeriv L u).pow 2)).const_mul ((L^2-1)/2-L)
  convert h1.sub h2 using 1
  all_goals first | rfl | (funext v; rfl) | (simp only [logf',Nat.cast_ofNat,pow_one,Pi.pow_apply]; field_simp; ring)
#print axioms source_dDeriv
#print axioms source_DD_lower
#print axioms source_DD_upper
#print axioms source_d_bound
#print axioms source_logfDeriv
end
end LeeYangShellWeightsExact
