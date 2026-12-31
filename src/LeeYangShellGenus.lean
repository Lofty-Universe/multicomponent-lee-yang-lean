import LeeYangShellProduct
open Set Filter Finset
open scoped BigOperators Topology
namespace LeeYangShellGenus
noncomputable section
def genusPartial (q:ℕ→ℂ)(z:ℂ)(n:ℕ):ℂ:=∏i∈range n,(1-z/q i)
def Genus (q:ℕ→ℂ)(F:ℂ→ℂ):Prop:=∀z,Tendsto (genusPartial q z) atTop (𝓝 (F z))
theorem source_factor_gt (z:ℂ)(hz:0<z.re)(t:ℝ)(ht:0<t):1<‖1+(t:ℂ)/z‖:=by
  have hzn:z≠0:=by intro he; rw [he,Complex.zero_re] at hz; linarith
  have hi:0<(z⁻¹).re:=by rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hzn)
  have hn:0≤Complex.normSq z⁻¹:=Complex.normSq_nonneg _
  have hEq:‖1+(t:ℂ)/z‖^2=1+2*t*(z⁻¹).re+t^2*Complex.normSq z⁻¹:=by
    rw [Complex.sq_norm,div_eq_mul_inv]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,zero_add,add_zero]
    ring
  apply (sq_lt_sq₀ (by norm_num : (0:ℝ)≤1) (norm_nonneg _)).mp
  rw [hEq]
  nlinarith [mul_pos ht hi,mul_nonneg (sq_nonneg t) hn]
theorem source_selected (q:ℕ→ℂ)(F:ℂ→ℂ)(hF:Genus q F)(hq:∀i,0<(q i).re)
    (t:ℝ)(ht:0<t)(sel:ℕ→ℕ)(hsel:Function.Injective sel)(n:ℕ):
    (∏j∈range n,‖1+(t:ℂ)/q (sel j)‖)≤‖F (-(t:ℂ))‖:=by
  let E:Finset ℕ:=(range n).image sel
  have hEq:(∏j∈range n,‖1+(t:ℂ)/q (sel j)‖)=(∏i∈E,‖1+(t:ℂ)/q i‖):=by
    unfold E
    rw [Finset.prod_image (fun x _ y _ h=>hsel h)]
  rw [hEq]
  obtain ⟨N,hN⟩:=Finset.exists_nat_subset_range E
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hF (-(t:ℂ))).norm
  filter_upwards [eventually_ge_atTop N] with v hv
  unfold genusPartial
  rw [norm_prod]
  simp only [neg_div,sub_neg_eq_add]
  apply Finset.prod_le_prod_of_subset_of_one_le (hN.trans (range_mono hv))
  · intro i hi; exact norm_nonneg _
  · intro i hi hi'; exact (source_factor_gt (q i) (hq i) t ht).le
theorem source_tailProd (ξ b:ℕ→ℝ)(hξ:∀i,0<ξ i)(hb:∀i,0<b i)
    (hComp:∀i,b i≤ξ (i+1))(t:ℝ)(ht:0<t)(n:ℕ):
    (∏j∈range (n+1),(1+t/ξ j))≤(1+t/ξ 0)*(∏j∈range n,(1+t/b j)):=by
  rw [Finset.prod_range_succ',mul_comm (1+t/ξ 0)]
  apply mul_le_mul_of_nonneg_right
  · apply Finset.prod_le_prod (fun i _=>by have hh:=div_nonneg ht.le (hξ (i+1)).le; linarith)
    intro i _
    have hh:=div_le_div_of_nonneg_left ht.le (hb i) (hComp i)
    linarith
  · have hh:=div_nonneg ht.le (hξ 0).le; linarith
-- Original genus comparison, including all nonreal roots and selected positive roots.
theorem source_no_pair (ξ b:ℕ→ℝ)(q:ℕ→ℂ)(G F:ℂ→ℂ)
    (hξ:∀i,0<ξ i)(hb:∀i,0<b i)(hComp:∀i,b i≤ξ (i+1))
    (hG:LeeYangShellProduct.Product ξ G)(hF:Genus q F)(hq:∀i,0<(q i).re)
    (hCompare:∀t:ℝ,0<t→‖F (-(t:ℂ))‖≤‖G (-(t:ℂ))‖)
    (a:ℂ)(ha:a≠0)(sel:ℕ→ℕ)(hsel:Function.Injective sel)
    (ha0:q (sel 0)=a)(ha1:q (sel 1)=star a)
    (hbs:∀n,q (sel (n+2))=(b n:ℂ)):False:=by
  have hP(t:ℝ)(ht:0<t)(n:ℕ):
      ‖1+(t:ℂ)/a‖^2*(∏j∈range n,(1+t/b j))≤‖F (-(t:ℂ))‖:=by
    have h:=source_selected q F hF hq t ht sel hsel (n+2)
    have hpair:‖1+(t:ℂ)/q (sel 0)‖*‖1+(t:ℂ)/q (sel 1)‖=‖1+(t:ℂ)/a‖^2:=by
      rw [ha0,ha1,pow_two]
      have he:1+(t:ℂ)/star a=star (1+(t:ℂ)/a):=by simp
      rw [he,norm_star]
    have hprod:(∏j∈range (n+2),‖1+(t:ℂ)/q (sel j)‖)=
        ‖1+(t:ℂ)/a‖^2*(∏j∈range n,(1+t/b j)):=by
      rw [Finset.prod_range_succ',Finset.prod_range_succ']
      have he:(∏j∈range n,‖1+(t:ℂ)/q (sel (j+1+1))‖)=(∏j∈range n,(1+t/b j)):=by
        apply Finset.prod_congr rfl
        intro j hj
        rw [show j+1+1=j+2 by omega,hbs]
        have hp:0≤1+t/b j:=add_nonneg (by norm_num) (div_nonneg ht.le (hb j).le)
        rw [←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      rw [he]
      simp only [Nat.zero_add]
      rw [←hpair]
      ring
    rw [hprod] at h
    exact h
  have hdiv(t:ℝ)(ht:0<t):‖1+(t:ℂ)/a‖^2/(1+t/ξ 0)≤1:=by
    have hbound(n:ℕ):‖1+(t:ℂ)/a‖^2*(∏j∈range (n+1),(1+t/ξ j))≤
        (1+t/ξ 0)*‖F (-(t:ℂ))‖:=by
      have h1:=source_tailProd ξ b hξ hb hComp t ht n
      have h2:=hP t ht n
      have hc:0≤1+t/ξ 0:=add_nonneg (by norm_num) (div_nonneg ht.le (hξ 0).le)
      calc
        _ ≤ ‖1+(t:ℂ)/a‖^2*((1+t/ξ 0)*(∏j∈range n,(1+t/b j))):=mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1+t/ξ 0)*(‖1+(t:ℂ)/a‖^2*(∏j∈range n,(1+t/b j))):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left h2 hc
    have hGnorm: Tendsto (fun n=>∏j∈range (n+1),(1+t/ξ j)) atTop (𝓝 ‖G (-(t:ℂ))‖):=by
      have h:=((hG (-(t:ℂ))).norm).comp (tendsto_add_atTop_nat 1)
      convert h using 1
      funext n
      change (∏j∈range (n+1),(1+t/ξ j))=‖∏j∈range (n+1),(1- (-(t:ℂ))/(ξ j:ℂ))‖
      rw [norm_prod]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [neg_div,sub_neg_eq_add]
      rw [←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (by norm_num) (div_nonneg ht.le (hξ j).le))]
    have hh:=le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hGnorm) tendsto_const_nhds hbound
    have hGpos:0<‖G (-(t:ℂ))‖:=by
      have h:=LeeYangShellProduct.source_left_nonzero ξ G hξ hG (-(t:ℂ)) (by simp; linarith)
      linarith
    have hm:‖1+(t:ℂ)/a‖^2*‖G (-(t:ℂ))‖≤(1+t/ξ 0)*‖G (-(t:ℂ))‖:=
      hh.trans (mul_le_mul_of_nonneg_left (hCompare t ht) (add_nonneg (by norm_num) (div_nonneg ht.le (hξ 0).le)))
    have hden:0<1+t/ξ 0:=add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg ht.le (hξ 0).le)
    apply (div_le_iff₀ hden).mpr
    rw [one_mul]
    exact le_of_mul_le_mul_right hm hGpos
  have hlarge:=LeeYangShellRoots.source_pair_large a ha (ξ 0) (hξ 0)
  have hbad:= (tendsto_atTop.mp hlarge) (2:ℝ)
  obtain ⟨t,ht⟩:= (hbad.and (eventually_ge_atTop (1:ℝ))).exists
  linarith [hdiv t (by linarith :0<t)]
#print axioms source_factor_gt
#print axioms source_selected
#print axioms source_tailProd
#print axioms source_no_pair
end
end LeeYangShellGenus
