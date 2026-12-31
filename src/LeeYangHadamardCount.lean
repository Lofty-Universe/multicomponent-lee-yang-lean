import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.CauchyIntegral
open Set Filter Metric Finset
open scoped BigOperators Topology
namespace LeeYangHadamardCount
noncomputable section
def mult (f:ℂ→ℂ)(z:ℂ):ℕ:=analyticOrderNatAt f z
theorem source_analytic (f:ℂ→ℂ)(hf:Differentiable ℂ f):AnalyticOnNhd ℂ f Set.univ:=fun z _=>hf.analyticAt z
theorem source_order_finite (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(z:ℂ):
    analyticOrderAt f z≠⊤ := by
  have hA:=source_analytic f hf
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ (0:ℂ)) (Set.mem_univ z) (by rw [(hA 0 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr h0];simp)
theorem source_mult (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(z:ℂ):
    0<mult f z ↔ f z=0:=by
  have hfinite:=source_order_finite f hf h0 z
  have hA:=source_analytic f hf
  have H:= (hA z (Set.mem_univ _)).analyticOrderAt_ne_zero
  have he:((mult f z:ℕ):ℕ∞)=analyticOrderAt f z:=Nat.cast_analyticOrderNatAt hfinite
  rw [←he] at H
  simpa [Nat.pos_iff_ne_zero] using H
theorem source_divisor (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(r:ℝ)(z:ℂ)(hz:‖z‖≤r):
    MeromorphicOn.divisor f (closedBall (0:ℂ) r) z = (mult f z:ℤ):=by
  have hA:AnalyticOnNhd ℂ f (closedBall (0:ℂ) r):=(source_analytic f hf).mono (Set.subset_univ _)
  have hZ:z∈closedBall (0:ℂ) r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hZ,←Nat.cast_analyticOrderNatAt (source_order_finite f hf h0 z)]
  simp [mult]
theorem source_ball_count (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(r M:ℝ)(hr:0<r)(hM:1≤M)
    (hB:∀z:ℂ,‖z‖=2*r→‖f z‖≤M)(s:Finset ℂ)(hs:∀z∈s,‖z‖≤r):
    (∑z∈s,(mult f z:ℝ))≤Real.log (M/‖f 0‖)/Real.log 2:=by
  classical
  have hA:AnalyticOnNhd ℂ f (closedBall (0:ℂ) |2*r|):=(source_analytic f hf).mono (Set.subset_univ _)
  have H:=hA.sum_divisor_le (r:=r) (M:=M) (by simpa [abs_of_pos hr] using hr) (by rw [abs_of_pos hr,abs_of_pos (by positivity)];linarith) hM h0 (by intro z hz; apply hB; simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos (show 0<2*r by positivity)] using hz)
  rw [abs_of_pos hr,show 2*r/r=2 by field_simp] at H
  let D:=MeromorphicOn.divisor f (closedBall (0:ℂ) r)
  have hFin:D.support.Finite:=D.finiteSupport (isCompact_closedBall ..)
  have hn:∀z,0≤D z:=fun z=>MeromorphicOn.AnalyticOnNhd.divisor_nonneg ((source_analytic f hf).mono (Set.subset_univ (closedBall (0:ℂ) r))) z
  have hSum:(∑z∈s,(D z:ℝ))≤(∑ᶠ z,D z:ℤ):=by
    rw [show (∑ᶠ z,D z:ℤ)=∑z∈s∪hFin.toFinset,D z from finsum_eq_sum_of_support_subset _ (fun z hz=>Finset.mem_union_right _ (hFin.mem_toFinset.mpr hz)),Int.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _=>by exact_mod_cast hn z)
  have hSum':(∑z∈s,(mult f z:ℝ))=(∑z∈s,(D z:ℝ)):=by
    apply Finset.sum_congr rfl
    intro z hz
    have he:=source_divisor f hf h0 r z (hs z hz)
    change D z=(mult f z:ℤ) at he
    rw [he,Int.cast_natCast]
  exact hSum'.trans_le (hSum.trans H)
theorem source_growth_count (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)
    (α K B:ℝ)(hα:0<α)(hK:0<K)(hB:0<B)
    (hGrowth:∀z:ℂ,‖f z‖≤K*Real.exp (B*‖z‖^α)):
    ∃C:ℝ,0<C∧∀r≥1,∀s:Finset ℂ,(∀z∈s,‖z‖≤r)→(∑z∈s,(mult f z:ℝ))≤C*r^α:=by
  let K':=max 1 K
  let C:ℝ:=(|Real.log (K'/‖f 0‖)|+B*(2:ℝ)^α)/Real.log 2
  have hK':0<K':=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h0':0<‖f 0‖:=norm_pos_iff.mpr h0
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro r hr s hs
  let M:=K'*Real.exp (B*(2*r)^α)
  have hM:1≤M:=one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by positivity))
  have H:=source_ball_count f hf h0 r M (by linarith) hM (fun z hz=>by have H:=hGrowth z;rw [hz] at H;exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)) s hs
  apply H.trans
  unfold M C
  rw [Real.log_div (mul_ne_zero hK'.ne' (Real.exp_pos _).ne') h0'.ne',Real.log_mul hK'.ne' (Real.exp_pos _).ne',Real.log_exp,Real.mul_rpow (by norm_num) (by linarith)]
  have hp:1≤r^α:=Real.one_le_rpow hr hα.le
  have hl:Real.log K'-Real.log ‖f 0‖=Real.log (K'/‖f 0‖):=(Real.log_div hK'.ne' h0'.ne').symm
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (Real.log (K'/‖f 0‖))),le_abs_self (Real.log (K'/‖f 0‖))]
#print axioms source_mult
#print axioms source_divisor
#print axioms source_growth_count
end
end LeeYangHadamardCount