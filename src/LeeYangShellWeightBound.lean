import LeeYangShellWeightsExact
open Set
namespace LeeYangShellWeightBound
noncomputable section
open LeeYangShellWeightsExact
theorem source_log_bounds (L u:ℝ)(hL:10≤L)(hu:0≤u)(huL:u≤L/10):
    0<logf' L u ∧ logf' L u≤3*u+3:=by
  have hLp:0<L:=by linarith
  have hr:9/10≤r L u:=by
    unfold r
    have hh:u/L≤1/10:=(div_le_iff₀ hLp).mpr (by linarith)
    linarith
  have hrp:0<r L u:=by linarith
  have hr1:r L u≤1:=by unfold r; linarith [div_nonneg hu hLp.le]
  have he:logf' L u=u*(1+r L u)/(r L u)+(2+1/L)*r L u:=by unfold logf' r; field_simp; ring
  have hterm:u*(1+r L u)/(r L u)≤3*u:=by
    apply (div_le_iff₀ hrp).mpr
    nlinarith [mul_nonneg hu (show 0≤2*r L u-1 by linarith)]
  have hsecond:(2+1/L)*r L u≤3:=by
    have hi:1/L≤1:=by apply (div_le_iff₀ hLp).mpr; linarith
    calc
      _ ≤ (2+1/L)*1:=mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ 3:=by linarith
  constructor
  · rw [he]; positivity
  · rw [he]; linarith
theorem source_f (L m:ℝ)(hL:10≤L)(hm:6≤m)(hmL:m≤L/10):
    ContinuousOn (f L) (Icc 0 m) ∧
    ContinuousOn (fun u=>f L u*logf' L u) (Icc 0 m) ∧
    (∀u∈Ioo 0 m,HasDerivAt (f L) (f L u*logf' L u) u) ∧
    (∀u∈Icc 0 m,0<f L u ∧ 0<f L u*logf' L u) ∧
    (∀u∈Icc 0 m,f L u≤f L m) ∧ f L m≤Real.exp (2*m^2):=by
  have hp:0<L:=by linarith
  have hm0:0≤m:=by linarith
  have hlt:m<L:=by linarith
  have hd (u:ℝ)(hu:u∈Icc 0 m):HasDerivAt (f L) (f L u*logf' L u) u:=
    (source_logfDeriv L u hp (hu.2.trans_lt hlt)).exp
  have hc:ContinuousOn (f L) (Icc 0 m):=fun u hu=>(hd u hu).continuousAt.continuousWithinAt
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr (fun u=>(rDeriv L u).continuousAt)
  have hlogc:ContinuousOn (logf' L) (Icc 0 m):=by
    unfold logf'
    apply ContinuousOn.div
    · fun_prop
    · exact (continuous_const.mul hr).continuousOn
    · intro u hu
      apply mul_ne_zero hp.ne'
      unfold r
      exact (sub_pos.mpr ((div_lt_one hp).mpr (hu.2.trans_lt hlt))).ne'
  have hpos (u:ℝ)(hu:u∈Icc 0 m):0<f L u ∧ 0<f L u*logf' L u:=by
    have h1:0<f L u:=Real.exp_pos _
    exact ⟨h1,mul_pos h1 (source_log_bounds L u hL hu.1 (hu.2.trans hmL)).1⟩
  have hmono:MonotoneOn (f L) (Icc 0 m):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m) hc
    · intro u hu; exact (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [(hd u (interior_subset hu)).deriv]; exact (hpos u (interior_subset hu)).2.le
  refine ⟨hc,hc.mul hlogc,fun u hu=>hd u (Ioo_subset_Icc_self hu),hpos,
    fun u hu=>hmono hu ⟨hm0,le_rfl⟩ hu.2,?_⟩
  let H:ℝ→ℝ:=fun u=>logf L u-(3/2*u^2+3*u)
  have hHd(u:ℝ)(hu:u∈Icc 0 m):HasDerivAt H (logf' L u-(3*u+3)) u:=by
    have hpoly := (((hasDerivAt_id u).pow 2).const_mul (3/2:ℝ)).add ((hasDerivAt_id u).const_mul (3:ℝ))
    convert (source_logfDeriv L u hp (hu.2.trans_lt hlt)).sub hpoly using 1
    all_goals first | rfl | (funext x; rfl) | (norm_num; ring)
  have hanti:AntitoneOn H (Icc 0 m):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 m)
    · exact fun u hu=>(hHd u hu).continuousAt.continuousWithinAt
    · exact fun u hu=>(hHd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu':=interior_subset hu
      rw [(hHd u hu').deriv]
      exact sub_nonpos.mpr (source_log_bounds L u hL hu'.1 (hu'.2.trans hmL)).2
  have hh:=hanti (show 0∈Icc 0 m from ⟨le_rfl,hm0⟩) (show m∈Icc 0 m from ⟨hm0,le_rfl⟩) hm0
  have hH0:H 0=0:=by simp [H,logf,r]
  rw [hH0] at hh
  dsimp [H] at hh
  unfold f
  apply Real.exp_le_exp.mpr
  nlinarith
#print axioms source_log_bounds
#print axioms source_f
end
end LeeYangShellWeightBound
