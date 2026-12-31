import LeeYangShellEnergy
import LeeYangShellSplit
import LeeYangShellAway
import LeeYangShellNear
import LeeYangShellScale
import LeeYangShellWeightBound
open Set MeasureTheory
namespace LeeYangShellOscillatory
noncomputable section
open LeeYangShellWeightsExact
theorem source_uniform (L m a:ℝ)(h hp hpp:ℝ→ℝ)
    (hL:10≤L)(hm:6≤m)(hmL:m≤L/10)(ha:0<a)
    (hc:Continuous h)(hcp:Continuous hp)(hcpp:Continuous hpp)
    (hder:∀u∈Ioo 0 L,HasDerivAt hp (hpp u) u)
    (hODE:∀u∈Ioo 0 L,hpp u= -L*(a-D L u)*h u)
    (hE:2*(∫u in 0..L,h u^2)≤a)
    (hB:∀u∈Icc 0 L,|hp u|≤Real.sqrt (L*a)):
    ∀s∈Icc 0 m,∀t∈Icc 0 m,s≤t→
    |∫u in s..t,h u|≤((9*m)^(3/4:ℝ)+4)*L^(-(1/6:ℝ)):=by
  let δ:=Real.sqrt a*L^(-(1/3:ℝ))
  let B:=Real.sqrt (L*a)
  have hLp:0<L:=by linarith
  have hlt:m<L:=by linarith
  have hm0:0≤m:=by linarith
  have hsc:=LeeYangShellScale.source_scale L a m (by linarith) ha (by linarith)
  change 0<δ ∧ 2*B/(L*δ)=2*L^(-(1/6:ℝ)) ∧ _ at hsc
  have hDc:ContinuousOn (D L) (Icc 0 m):=fun u hu=>(source_dDeriv L u hLp (hu.2.trans_lt hlt)).continuousAt.continuousWithinAt
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
  have hDDc:ContinuousOn (DD L) (Icc 0 m):=by
    unfold DD
    apply continuousOn_const.div (hr.pow 3).continuousOn
    intro u hu
    apply pow_ne_zero
    unfold r
    exact (sub_pos.mpr ((div_lt_one hLp).mpr (hu.2.trans_lt hlt))).ne'
  have hsl:∀s∈Icc 0 m,∀t∈Icc 0 m,s≤t→2*(t-s)≤D L t-D L s:=by
    intro s hs t ht hst
    apply (convex_Icc 0 m).mul_sub_le_image_sub_of_le_deriv hDc
      (fun u hu=>(source_dDeriv L u hLp ((interior_subset hu).2.trans_lt hlt)).differentiableAt.differentiableWithinAt)
      _ s hs t ht hst
    intro u hu
    have h:=interior_subset hu
    rw [(source_dDeriv L u hLp (h.2.trans_lt hlt)).deriv]
    exact source_DD_lower L u hLp h.1 (h.2.trans_lt hlt)
  have hDm:=source_d_bound L m hL hm0 hmL
  have hAway(s t:ℝ)(hs:0≤s)(hst:s≤t)(ht:t≤m)
      (haw:(∀u∈Icc s t,δ≤a-D L u)∨∀u∈Icc s t,δ≤D L u-a):
      |∫u in s..t,h u|≤2*L^(-(1/6:ℝ)):=by
    rw [←hsc.2.1]
    have hsub:Icc s t⊆Icc 0 m:=fun u hu=>⟨hs.trans hu.1,hu.2.trans ht⟩
    exact LeeYangShellAway.source_away s t L a δ B h hp hpp (D L) (DD L)
      hst hLp hsc.1 (by positivity) hc hcp hcpp (hDc.mono hsub) (hDDc.mono hsub)
      (fun u hu=>hder u ⟨hs.trans_lt hu.1,hu.2.trans_le (ht.trans hlt.le)⟩)
      (fun u hu=>source_dDeriv L u hLp (lt_trans (lt_of_lt_of_le hu.2 ht) hlt))
      (fun u hu=>le_trans (by norm_num) (source_DD_lower L u hLp (hs.trans hu.1.le) (lt_trans (lt_of_lt_of_le hu.2 ht) hlt)))
      (fun u hu=>hB u ⟨hs.trans hu.1,hu.2.trans (ht.trans hlt.le)⟩)
      (fun u hu=>hODE u ⟨hs.trans_lt hu.1,hu.2.trans_le (ht.trans hlt.le)⟩) haw
  intro s hs t ht hst
  have hsub:Icc s t⊆Icc 0 m:=fun u hu=>⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
  obtain ⟨c,hcs,e,hes,hce,hleft,hright,hnear⟩:=LeeYangShellSplit.source_split s t a δ (D L) hst hsc.1.le
    (hDc.mono hsub) (fun u hu v hv huv=>hsl u (hsub hu) v (hsub hv) huv)
  have hpow:0≤L^(-(1/6:ℝ)):=Real.rpow_nonneg hLp.le _
  have hl:|∫u in s..c,h u|≤2*L^(-(1/6:ℝ)):=by
    rcases hcs.1.eq_or_lt with he|he
    · rw [←he]; simp; positivity
    · apply hAway s c hs.1 hcs.1 (hsub hcs).2
      exact Or.inl (fun u hu=>by linarith [hleft he u hu])
  have hr':|∫u in e..t,h u|≤2*L^(-(1/6:ℝ)):=by
    rcases hes.2.eq_or_lt with he|he
    · rw [he]; simp; positivity
    · apply hAway e t (hsub hes).1 hes.2 ht.2
      exact Or.inr (fun u hu=>by linarith [hright he u hu])
  have hn:|∫u in c..e,h u|≤(9*m)^(3/4:ℝ)*L^(-(1/6:ℝ)):=by
    rcases hce.eq_or_lt with he|he
    · rw [he]; simp; positivity
    obtain ⟨hlen,haD⟩:=hnear he
    have hcD:D L c≤D L m:=by
      have hcM: c≤m:=(hsub hcs).2
      linarith [hsl c (hsub hcs) m ⟨hm0,le_rfl⟩ hcM]
    have ha9:=LeeYangShellNumeric.source_near_a m a L (by linarith) ha.le (by linarith)
      (show a≤4*m+Real.sqrt a*L^(-(1/3:ℝ)) by change a≤4*m+δ; linarith)
    exact (LeeYangShellNear.source_near c e L a δ h (hsub hcs).1 hce
      ((hsub hes).2.trans hlt.le) hc hsc.1.le hlen ha.le hE).trans (hsc.2.2 ha9)
  have h1:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable s c) (hc.intervalIntegrable c e)
  have h2:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable s e) (hc.intervalIntegrable e t)
  rw [←h2,←h1]
  calc
    _ ≤ |(∫u in s..c,h u)+(∫u in c..e,h u)|+|∫u in e..t,h u|:=abs_add_le _ _
    _ ≤ |∫u in s..c,h u|+|∫u in c..e,h u|+|∫u in e..t,h u|:=by gcongr; exact abs_add_le _ _
    _ ≤ _:=by nlinarith
theorem source_weighted (L m a:ℝ)(h hp hpp:ℝ→ℝ)
    (hL:10≤L)(hm:6≤m)(hmL:m≤L/10)(ha:0<a)
    (hc:Continuous h)(hcp:Continuous hp)(hcpp:Continuous hpp)
    (hder:∀u∈Ioo 0 L,HasDerivAt hp (hpp u) u)
    (hODE:∀u∈Ioo 0 L,hpp u= -L*(a-D L u)*h u)
    (hE:2*(∫u in 0..L,h u^2)≤a)(hB:∀u∈Icc 0 L,|hp u|≤Real.sqrt (L*a)):
    |∫u in 0..m,f L u*h u|≤Real.exp (2*m^2)*((9*m)^(3/4:ℝ)+4)*L^(-(1/6:ℝ)):=by
  have hm0:0≤m:=by linarith
  obtain ⟨hf,hfc,hfd,hfp,hfm,hfB⟩:=LeeYangShellWeightBound.source_f L m hL hm hmL
  have hM:0≤((9*m)^(3/4:ℝ)+4)*L^(-(1/6:ℝ)):=by positivity
  have h:=LeeYangShellWeighted.source_monotone 0 m _ h (f L) (fun u=>f L u*logf' L u)
    hm0 hM hc hf hfc hfd (fun u hu=>(hfp u (Ioo_subset_Icc_self hu)).2.le)
    (source_uniform L m a h hp hpp hL hm hmL ha hc hcp hcpp hder hODE hE hB)
    (Or.inl ((hfp 0 ⟨le_rfl,hm0⟩).1.le))
  have h0:0≤f L 0:=(hfp 0 ⟨le_rfl,hm0⟩).1.le
  have hm':0≤f L m:=(hfp m ⟨hm0,le_rfl⟩).1.le
  rw [abs_of_nonneg h0,abs_of_nonneg hm',max_eq_right (hfm 0 ⟨le_rfl,hm0⟩)] at h
  calc
    _ ≤ _:=h
    _ ≤ Real.exp (2*m^2)*(((9*m)^(3/4:ℝ)+4)*L^(-(1/6:ℝ))):=mul_le_mul_of_nonneg_right hfB hM
    _ = _:=by ring
#print axioms source_uniform
#print axioms source_weighted
end
end LeeYangShellOscillatory
