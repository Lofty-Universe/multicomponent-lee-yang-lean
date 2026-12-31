import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set MeasureTheory Filter
namespace LeeYangShellEnergy
noncomputable section
def E (L a:ℝ)(h hp d:ℝ→ℝ)(u:ℝ):ℝ := hp u^2/L+(a-d u)*h u^2
theorem source_deriv (L a:ℝ)(h hp d:ℝ→ℝ)(u dd:ℝ)(hL:0<L)
    (hh:HasDerivAt h (hp u) u)(hhp:HasDerivAt hp (-L*(a-d u)*h u) u)
    (hd:HasDerivAt d dd u):
    HasDerivAt (E L a h hp d) (-dd*h u^2) u := by
  unfold E
  convert ((hhp.pow 2).div_const L).add (((hasDerivAt_const u a).sub hd).mul (hh.pow 2)) using 1
  all_goals try rfl
  all_goals try field_simp
  all_goals simp only [Pi.pow_apply,Pi.sub_apply]
  all_goals ring
theorem source_energy (L a:ℝ)(h hp d dd:ℝ→ℝ)(hL:0<L)
    (hc:Continuous h)(hcp:Continuous hp)(he:ContinuousOn (E L a h hp d) (Icc 0 L))
    (h0:h 0=1)(hp0:hp 0=0)(d0:d 0=0)(hL0:h L=0)(hpL:hp L=0)
    (hh:∀u∈Ioo 0 L,HasDerivAt h (hp u) u)
    (hhp:∀u∈Ioo 0 L,HasDerivAt hp (-L*(a-d u)*h u) u)
    (hd:∀u∈Ioo 0 L,HasDerivAt d (dd u) u)
    (hd2:∀u∈Ioo 0 L,2≤dd u):
    0<2*(∫u in 0..L,h u^2) ∧ 2*(∫u in 0..L,h u^2)≤a ∧
    ∀u∈Icc 0 L,|hp u|≤Real.sqrt (L*a) := by
  let H:ℝ→ℝ:=fun u=>E L a h hp d u + 2*(∫v in 0..u,h v^2)
  have hcs:Continuous (fun v=>h v^2):=hc.pow 2
  have hi (u:ℝ):HasDerivAt (fun u=>∫v in 0..u,h v^2) (h u^2) u:=
    intervalIntegral.integral_hasDerivAt_right (hcs.intervalIntegrable _ _)
      hcs.aestronglyMeasurable.stronglyMeasurableAtFilter hcs.continuousAt
  have hH (u:ℝ)(hu:u∈Ioo 0 L):HasDerivAt H ((2-dd u)*h u^2) u:=by
    convert (source_deriv L a h hp d u (dd u) hL (hh u hu) (hhp u hu) (hd u hu)).add ((hi u).const_mul 2) using 1
    all_goals try rfl
    all_goals ring
  have hanti:AntitoneOn H (Icc 0 L):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
    · exact he.add ((continuous_const.mul (show Continuous (fun u=>∫v in 0..u,h v^2) from continuous_iff_continuousAt.mpr (fun u=>(hi u).continuousAt))).continuousOn)
    · rw [interior_Icc]
      exact fun u hu=>(hH u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hH u hu).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd2 u hu)) (sq_nonneg _)
  have hz:0∈Icc (0:ℝ) L:=⟨le_rfl,hL.le⟩
  have hl:L∈Icc (0:ℝ) L:=⟨hL.le,le_rfl⟩
  have ha0:H 0=a:=by simp [H,E,h0,hp0,d0]
  have haL:H L=2*(∫u in 0..L,h u^2):=by simp [H,E,hL0,hpL]
  have hbound:=hanti hz hl hL.le
  rw [ha0,haL] at hbound
  have hpos:0<∫u in 0..L,h u^2:=intervalIntegral.integral_pos hL hcs.continuousOn
    (fun u _=>sq_nonneg _) ⟨0,hz,by simp [h0]⟩
  have ha:0<a:=by linarith
  have hE (u:ℝ)(hu:u∈Icc 0 L):E L a h hp d u≤a:=by
    have hh:=hanti hz hu hu.1
    rw [ha0] at hh
    have hn:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) hu.1 (fun v=>sq_nonneg (h v))
    dsimp [H] at hh
    linarith
  refine ⟨by linarith,hbound,?_⟩
  obtain ⟨v,hv,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ (hcp.pow 2).continuousOn
  intro u hu
  have hm:hp u^2≤hp v^2:=hmax hu
  have hs:hp v^2≤L*a:=by
    by_cases hvzero:hp v=0
    · rw [hvzero]; simpa using (mul_nonneg hL.le ha.le)
    have hvi:v∈Ioo 0 L:=by
      constructor
      · by_contra! hbad
        have heq : v=0 := le_antisymm hbad hv.1
        exact hvzero (by simpa [heq] using hp0)
      · by_contra! hbad
        have heq : v=L := le_antisymm hv.2 hbad
        exact hvzero (by simpa [heq] using hpL)
    have hm' : IsLocalMax (fun u=>hp u^2) v:=hmax.isLocalMax (Icc_mem_nhds hvi.1 hvi.2)
    have hcrit:=hm'.hasDerivAt_eq_zero ((hhp v hvi).pow 2)
    have hterm:(a-d v)*h v=0:=by
      have hcrit' : (2*hp v*(-L))*((a-d v)*h v)=0:=by
        convert hcrit using 1 <;> ring
      exact (mul_eq_zero.mp hcrit').resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hvzero) (neg_ne_zero.mpr hL.ne'))
    have heq:(a-d v)*h v^2=0:=by linear_combination h v*hterm
    have he:=hE v hv
    rw [E,heq,add_zero,div_le_iff₀ hL] at he
    simpa [mul_comm] using he
  have hsq:=hm.trans hs
  have hroot:=Real.sq_sqrt (show 0≤L*a by positivity)
  have hAbs:=sq_abs (hp u)
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hAbs,hroot]; exact hsq)
#print axioms source_deriv
#print axioms source_energy
end
end LeeYangShellEnergy
