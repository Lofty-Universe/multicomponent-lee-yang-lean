import LeeYangShellProduct
open Filter Set Finset
open scoped Topology BigOperators
namespace LeeYangShellAlternating
noncomputable section
theorem source_product_sign (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:LeeYangShellProduct.Product ξ G)
    (j:ℕ)(z:ℝ)(hn:∀i<j,ξ i<z)(hp:∀i≥j,z<ξ i)(hNz:G (z:ℂ)≠0):
    0<(-1:ℝ)^j*(G (z:ℂ)).re:=by
  have hpart(n:ℕ): (LeeYangShellProduct.besselPartial ξ (z:ℂ) n).re=(∏i∈range n,(1-z/ξ i)):=by
    have he:LeeYangShellProduct.besselPartial ξ (z:ℂ) n=↑(∏i∈range n,(1-z/ξ i):ℝ):=by unfold LeeYangShellProduct.besselPartial; push_cast; rfl
    rw [he,Complex.ofReal_re]
  have hpre:0<(-1:ℝ)^j*(∏i∈range j,(1-z/ξ i)):=by
    have he:(-1:ℝ)^j*(∏i∈range j,(1-z/ξ i))=∏i∈range j,(z/ξ i-1):=by
      have he1:(∏i∈range j,(-1:ℝ))=(-1:ℝ)^j:=by simp
      rw [←he1,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      ring
    rw [he]
    apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr ((lt_div_iff₀ (hξ i)).mpr (by simpa using hn i (Finset.mem_range.mp hi)))
  have hsign(n:ℕ)(hj:j≤n):0≤(-1:ℝ)^j*(LeeYangShellProduct.besselPartial ξ (z:ℂ) n).re:=by
    rw [hpart,show n=j+(n-j) by omega,Finset.prod_range_add,←mul_assoc]
    apply mul_nonneg hpre.le
    apply Finset.prod_nonneg
    intro i hi
    exact sub_nonneg.mpr ((div_le_iff₀ (hξ (j+i))).mpr (by simpa using (hp (j+i) (by omega)).le))
  have hT: Tendsto (fun n=>(-1:ℝ)^j*(LeeYangShellProduct.besselPartial ξ (z:ℂ) n).re) atTop (𝓝 ((-1:ℝ)^j*(G (z:ℂ)).re)):=
    tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hG (z:ℂ)))
  have h0:0≤(-1:ℝ)^j*(G (z:ℂ)).re:=
    le_of_tendsto_of_tendsto tendsto_const_nhds hT (eventually_ge_atTop j |>.mono (fun n hn=>hsign n hn))
  have hRe:(G (z:ℂ)).re≠0:=by
    intro hbad
    apply hNz
    apply Complex.ext
    · simpa using hbad
    · simpa using LeeYangShellProduct.source_real ξ G hξ hG z
  exact lt_of_le_of_ne h0 (Ne.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) hRe))
#print axioms source_product_sign
end
end LeeYangShellAlternating
