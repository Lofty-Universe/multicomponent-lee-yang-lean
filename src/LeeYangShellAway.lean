import LeeYangShellWeighted
import Mathlib.Analysis.Calculus.Deriv.Inv
open Set MeasureTheory
namespace LeeYangShellAway
noncomputable section
theorem source_away (s t L a δ B:ℝ)(h hp hpp d dd:ℝ→ℝ)
    (hst:s≤t)(hL:0<L)(hδ:0<δ)(hB:0≤B)
    (hc:Continuous h)(hcp:Continuous hp)(hcpp:Continuous hpp)
    (hd:ContinuousOn d (Icc s t))(hdd:ContinuousOn dd (Icc s t))
    (hder:∀u∈Ioo s t,HasDerivAt hp (hpp u) u)
    (hdder:∀u∈Ioo s t,HasDerivAt d (dd u) u)
    (hdd0:∀u∈Ioo s t,0≤dd u)
    (hBnd:∀u∈Icc s t,|hp u|≤B)
    (hODE:∀u∈Ioo s t,hpp u= -L*(a-d u)*h u)
    (haway:(∀u∈Icc s t, δ≤a-d u)∨(∀u∈Icc s t,δ≤d u-a)):
    |∫u in s..t,h u|≤2*B/(L*δ):=by
  let q:ℝ→ℝ:=fun u=>(a-d u)⁻¹
  let q':ℝ→ℝ:=fun u=>dd u/(a-d u)^2
  have hsep (u:ℝ)(hu:u∈Icc s t):δ≤|a-d u|:=by
    rcases haway with h|h
    · exact (h u hu).trans (le_abs_self _)
    · linarith [neg_le_abs (a-d u),h u hu]
  have hnz (u:ℝ)(hu:u∈Icc s t):a-d u≠0:=by
    intro hbad
    have hh:=hsep u hu
    rw [hbad,abs_zero] at hh
    linarith
  have hdiff:ContinuousOn (fun u=>a-d u) (Icc s t):=continuousOn_const.sub hd
  have hq:ContinuousOn q (Icc s t):=hdiff.inv₀ hnz
  have hq':ContinuousOn q' (Icc s t):=hdd.div (hdiff.pow 2) (fun u hu=>pow_ne_zero _ (hnz u hu))
  have hqd (u:ℝ)(hu:u∈Ioo s t):HasDerivAt q (q' u) u:=by
    convert ((hasDerivAt_const u a).sub (hdder u hu)).inv (hnz u (Ioo_subset_Icc_self hu)) using 1
    all_goals first | rfl | (funext x; rfl) | simp [q',Pi.sub_apply]
  have hq0 (u:ℝ)(hu:u∈Ioo s t):0≤q' u:=div_nonneg (hdd0 u hu) (sq_nonneg _)
  have hprim (u:ℝ)(hu:u∈Icc s t)(v:ℝ)(hv:v∈Icc s t)(huv:u≤v):
      |∫x in u..v,hpp x|≤2*B:=by
    have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcp.continuousOn
      (fun x hx=>hder x ⟨hu.1.trans_lt hx.1,hx.2.trans_le hv.2⟩)
      (hcpp.intervalIntegrable u v)
    rw [he]
    calc
      _ ≤ |hp v|+|hp u|:=by simpa [sub_eq_add_neg] using abs_add_le (hp v) (-hp u)
      _ ≤ 2*B:=by linarith [hBnd v hv,hBnd u hu]
  have hs:s∈Icc s t:=⟨le_rfl,hst⟩
  have ht:t∈Icc s t:=⟨hst,le_rfl⟩
  have hsign:0≤q s∨q t≤0:=by
    rcases haway with h|h
    · exact Or.inl (inv_nonneg.mpr (hδ.le.trans (h s hs)))
    · exact Or.inr (inv_nonpos.mpr (by linarith [h t ht]))
  have hqB (u:ℝ)(hu:u∈Icc s t):|q u|≤1/δ:=by
    unfold q; rw [abs_inv,←one_div]
    exact one_div_le_one_div_of_le hδ (hsep u hu)
  have hw:=LeeYangShellWeighted.source_monotone s t (2*B) hpp q q' hst (by positivity)
    hcpp hq hq' hqd hq0 hprim hsign
  have hqt:max |q s| |q t|≤1/δ:=max_le (hqB s hs) (hqB t ht)
  have hwi:=hw.trans (mul_le_mul_of_nonneg_right hqt (show 0≤2*B by positivity))
  have heq : (∫u in s..t,q u*hpp u)= -L*(∫u in s..t,h u):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hst
    intro u hu
    change q u*hpp u= -L*h u
    rw [hODE u hu]
    unfold q
    field_simp [hnz u (Ioo_subset_Icc_self hu)]
  rw [heq,abs_mul,abs_neg,abs_of_nonneg hL.le] at hwi
  apply (le_div_iff₀ (by positivity : 0<L*δ)).mpr
  have hh: L * |∫u in s..t,h u| * δ≤((1/δ)*(2*B))*δ:=mul_le_mul_of_nonneg_right hwi hδ.le
  field_simp [hδ.ne'] at hh
  nlinarith
#print axioms source_away
end
end LeeYangShellAway
