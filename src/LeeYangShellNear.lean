import LeeYangShellEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set MeasureTheory Filter
namespace LeeYangShellNear
noncomputable section
theorem source_cauchy (s t:ℝ)(h:ℝ→ℝ)(hst:s≤t)(hc:Continuous h):
    (∫u in s..t,h u)^2≤(t-s)*(∫u in s..t,h u^2):=by
  rcases hst.eq_or_lt with rfl|hst'
  · simp
  let A:=∫u in s..t,h u
  let c:=A/(t-s)
  have hnon : 0≤∫u in s..t,(h u-c)^2:=intervalIntegral.integral_nonneg_of_forall hst (fun u=>sq_nonneg _)
  have heq : (fun u=>(h u-c)^2)=(fun u=>h u^2 - 2*c*h u + c^2):=by funext u; ring
  have hi:IntervalIntegrable (fun u=>h u^2) volume s t:=(hc.pow 2).intervalIntegrable _ _
  have hi2:IntervalIntegrable (fun u=>2*c*h u) volume s t:=(continuous_const.mul hc).intervalIntegrable _ _
  rw [heq,intervalIntegral.integral_add (hi.sub hi2) (intervalIntegrable_const),intervalIntegral.integral_sub hi hi2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hnon
  simp only [smul_eq_mul] at hnon
  dsimp [c,A] at hnon
  have hp:0<t-s:=sub_pos.mpr hst'
  have hmul:=mul_nonneg hp.le hnon
  field_simp [hp.ne'] at hmul
  nlinarith
theorem source_near (s t L a δ:ℝ)(h:ℝ→ℝ)(hs:0≤s)(hst:s≤t)(ht:t≤L)
    (hc:Continuous h)(hδ:0≤δ)(hlen:t-s≤δ)(ha:0≤a)
    (hE:2*(∫u in 0..L,h u^2)≤a):
    |∫u in s..t,h u|≤Real.sqrt (δ*a/2):=by
  have hi:=intervalIntegral.integral_mono_interval (μ:=volume) hs hst ht
    (Eventually.of_forall (fun u=>sq_nonneg (h u))) ((hc.pow 2).intervalIntegrable _ _)
  have hn:0≤∫u in s..t,h u^2:=intervalIntegral.integral_nonneg_of_forall hst (fun u=>sq_nonneg _)
  have hcs:=source_cauchy s t h hst hc
  have hb: (t-s)*(∫u in s..t,h u^2)≤δ*a/2:=by
    calc
      _ ≤ δ*(∫u in s..t,h u^2):=mul_le_mul_of_nonneg_right hlen hn
      _ ≤ δ*(a/2):=mul_le_mul_of_nonneg_left (by linarith) hδ
      _ = _:=by ring
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  exact hcs.trans hb
#print axioms source_cauchy
#print axioms source_near
end
end LeeYangShellNear
