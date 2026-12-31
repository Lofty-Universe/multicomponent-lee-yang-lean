import LeeYangShellRatio
open Set MeasureTheory
namespace LeeYangShellMass
noncomputable section
open LeeYangShellWeightsExact LeeYangShellRatio
def cShell (L:ℝ):ℝ:=(L^2-1)/2-L
def e(L u:ℝ):ℝ:=Real.exp (-(cShell L)*(1-(r L u)^2))
theorem source_eDeriv (L u:ℝ):HasDerivAt (e L) (-(2*cShell L/L)*p L u) u:=by
  have hd:=(((hasDerivAt_const u (1:ℝ)).sub ((rDeriv L u).pow 2)).const_mul (-(cShell L))).exp
  convert hd using 1
  all_goals first | rfl | (funext v; rfl) | (simp only [p,cShell,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,pow_one]; ring_nf)
theorem source_mass (L m:ℝ)(hL:10≤L)(hm:0≤m)(hmL:m<L):
    0≤(∫u in 0..m,p L u) ∧ (∫u in 0..m,p L u)≤L/(2*cShell L) ∧ L/(2*cShell L)<1:=by
  have hLp:0<L:=by linarith
  have hC:0<cShell L:=by unfold cShell; nlinarith
  have hC1:L<2*cShell L:=by unfold cShell; nlinarith
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr (fun u=>(rDeriv L u).continuousAt)
  have hpc:Continuous (p L):=by unfold p; fun_prop
  have hec:Continuous (e L):=continuous_iff_continuousAt.mpr fun u=>(source_eDeriv L u).continuousAt
  have heq:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _=>source_eDeriv L u) ((continuous_const.mul hpc).intervalIntegrable 0 m)
  have he0:e L 0=1:=by simp [e,r]
  rw [intervalIntegral.integral_const_mul,he0] at heq
  have hpos:0≤∫u in 0..m,p L u:=intervalIntegral.integral_nonneg hm (fun u hu=>by
    unfold p
    have hru:0<r L u:=by unfold r; exact sub_pos.mpr ((div_lt_one hLp).mpr (hu.2.trans_lt hmL))
    positivity)
  have hE0:0<e L m:=Real.exp_pos _
  have hnum:-(2*cShell L/L)*(∫u in 0..m,p L u)=e L m-1:=heq
  have hh: (2*cShell L)*(∫u in 0..m,p L u)≤L:=by
    have hh:=congrArg (fun x:ℝ=>L*x) hnum
    field_simp [hLp.ne'] at hh
    nlinarith [mul_pos hLp hE0]
  exact ⟨hpos,(le_div_iff₀ (by positivity)).mpr (by nlinarith),(div_lt_one (by positivity)).mpr hC1⟩
#print axioms source_eDeriv
#print axioms source_mass
end
end LeeYangShellMass
