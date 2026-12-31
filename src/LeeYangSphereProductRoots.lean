import LeeYangSphereSharedProduct
open MeasureTheory Set Filter Finset
open scoped Topology
namespace LeeYangSphereProductRoots
open LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangSphereProjectionLaw LeeYangSphereSliceMoments
open LeeYangSpherePositiveSimple LeeYangPAxis LeeYangShellActualAnalytic
noncomputable section
set_option maxHeartbeats 1000000
def active (b:ℕ→ℝ):Set ℕ:={i|0<b i}
def roots (b:ℕ→ℝ):Set ℝ:=(fun i=> (b i)⁻¹) '' active b
theorem source_mult (b:ℕ→ℝ)(hS:Summable b)(z:ℂ):Multipliable (fun i:ℕ=>1-(b i:ℂ)*z):=by
 have H:Summable (fun i:ℕ=>(b i:ℂ)):=Complex.summable_ofReal.mpr hS
 simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable ((H.mul_right z).neg)
theorem source_root_iff (b:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(z:ℂ):
 (∏' i:ℕ,(1-(b i:ℂ)*z))=0↔∃i,0<b i∧z=((b i)⁻¹:ℝ):=by
 constructor
 · intro h
   by_contra! hh
   have H:∀i,(1-(b i:ℂ)*z)≠0:=by
     intro i hi
     have hbi:b i≠0:=by intro he;rw [he,Complex.ofReal_zero,zero_mul,sub_zero] at hi;norm_num at hi
     have hz:z=((b i)⁻¹:ℝ):=by
       apply (mul_left_cancel₀ (show (b i:ℂ)≠0 by exact_mod_cast hbi))
       rw [Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hbi)]
       exact (sub_eq_zero.mp hi).symm
     exact hh i (lt_of_le_of_ne (hb i) (Ne.symm hbi)) hz
   have hs:Summable (fun i:ℕ=> -((b i:ℂ)*z)):=(Complex.summable_ofReal.mpr hS).mul_right z |>.neg
   have H0:=tprod_one_add_ne_zero_of_summable (f:=fun i:ℕ=> -((b i:ℂ)*z)) (fun i=>by simpa [sub_eq_add_neg] using H i) hs.norm
   exact H0 (by simpa [sub_eq_add_neg] using h)
 · rintro ⟨i,hi,rfl⟩
   have H:=source_mult b hS (((b i)⁻¹:ℝ):ℂ)
   have he:∀ᶠ n in atTop,(∏j∈range n,(1-(b j:ℂ)*((b i)⁻¹:ℝ)))=0:=by
     filter_upwards [eventually_gt_atTop i] with n hn
     apply prod_eq_zero (mem_range.mpr hn)
     rw [Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hi.ne'),sub_self]
   have hEq:(fun n:ℕ=>∏j∈range n,(1-(b j:ℂ)*((b i)⁻¹:ℝ))) =ᶠ[atTop] (fun _=>0):=he
   exact tendsto_nhds_unique H.hasProd.tendsto_prod_nat (tendsto_const_nhds.congr' hEq.symm)
theorem source_finite_below (b:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(T:ℝ):
 (roots b∩Iic T).Finite:=by
 by_cases hT:0<T
 · obtain ⟨N,hN⟩:=eventually_atTop.mp (hS.tendsto_atTop_zero.eventually (gt_mem_nhds (inv_pos.mpr hT)))
   refine ((range N).finite_toSet.image (fun i=> (b i)⁻¹)).subset ?_
   rintro x ⟨⟨i,hi,rfl⟩,hX⟩
   refine ⟨i,?_,rfl⟩
   change i∈range N
   rw [Finset.mem_range]
   by_contra! hbad
   have han:=hN i hbad
   change 0<b i at hi
   have hbi:1/T≤b i:=by
     apply (div_le_iff₀ hT).mpr
     have H: (b i)⁻¹≤T:=hX
     have HH: 1≤T*b i:=by exact (inv_le_iff_one_le_mul₀ hi).mp H
     nlinarith
   have H:(b i)<T⁻¹:=han
   rw [one_div] at hbi
   linarith
 · have hE:roots b ∩ Iic T=∅:=by
     apply Set.eq_empty_iff_forall_notMem.mpr
     intro x hx
     obtain ⟨⟨i,hi,rfl⟩,hX⟩:=hx
     exact (not_lt_of_ge (hX.trans (le_of_not_gt hT))) (inv_pos.mpr hi)
   rw [hE]
   exact finite_empty
theorem source_moment_pos (k n:ℕ):0<I k (2*n):=by
 unfold I
 apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
 · intro x hx
   have hx':x∈Icc (-1:ℝ) 1:=⟨hx.1.le,hx.2⟩
   have hS:0≤1-x^2:=sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).2 (abs_le.mpr hx'))
   rw [pow_mul]
   positivity
 · refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
   positivity
theorem source_aa_pos (m n:ℕ):0<aa (unitProjection (k m)) n:=by
 unfold aa
 rw [source_unit_moment]
 exact div_pos (div_pos (source_moment_pos _ _) (source_pos _)) (by positivity)
theorem source_active_inf(m:ℕ)(b:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(hP:∀z:ℂ,G m z=∏'i:ℕ,(1-(b i:ℂ)*z)):
 (active b).Infinite:=by
 by_contra! hf
 let s:=hf.toFinset
 let N:=s.card
 let C:=∏i∈s,(1+b i)
 have hC:0<C:=prod_pos (fun i hi=>by have H:=hb i;positivity)
 let μ:=unitProjection (k m)
 letI:IsProbabilityMeasure μ:=source_unit_prob (k m)
 have hB:∀ᵐ x∂μ,|x|≤1:=(source_unit_support (k m)).mono (fun x hx=>abs_le.mpr hx)
 have hA:0<aa μ (N+1):=source_aa_pos m _
 let u:=1+C/(aa μ (N+1))
 have hu:1≤u:=by unfold u;exact le_add_of_nonneg_right (div_nonneg hC.le hA.le)
 have hU:0<u:=by linarith
 have H0:aa μ (N+1)*u^(N+1)≤(G m (-(u:ℂ))).re:=by
   rw [source_G_P]
   obtain ⟨H,hs⟩:=source_axis μ 1 (by norm_num) hB u
   rw [H,Complex.ofReal_re]
   exact hs.le_tsum _ (fun i _=>mul_nonneg (source_nonneg μ i) (pow_nonneg hU.le _))
 have he:G m (-(u:ℂ))=((∏i∈s,(1+b i*u):ℝ):ℂ):=by
   -- exact support restriction
   have hsub:Function.mulSupport (fun i:ℕ=>1-(b i:ℂ)*(-(u:ℂ)))⊆(s:Set ℕ):=by
     intro i hi
     change i∈s
     by_contra hni
     have hbi:b i=0:=by
       have H:i∉active b:=by simpa [s] using hni
       exact le_antisymm (le_of_not_gt H) (hb i)
     apply hi
     simp [hbi]
   rw [hP,←tprod_subtype_eq_of_mulSupport_subset hsub,Finset.tprod_subtype' s (fun i:ℕ=>1-(b i:ℂ)*(-(u:ℂ)))]
   push_cast
   simp [sub_eq_add_neg]
 have hP2: (∏i∈s,(1+b i*u))≤C*u^N:=by
   unfold C N
   rw [←prod_const,←prod_mul_distrib]
   apply prod_le_prod (fun i hi=>by have H:=hb i;positivity)
   intro i hi
   nlinarith [hb i]
 rw [he,Complex.ofReal_re] at H0
 have H:=H0.trans hP2
 rw [pow_succ] at H
 have H':aa μ (N+1)*u≤C:=by
   apply le_of_mul_le_mul_right _ (pow_pos hU N)
   nlinarith [H]
 unfold u at H'
 field_simp [hA.ne'] at H'
 nlinarith
#print axioms source_root_iff
#print axioms source_finite_below
#print axioms source_active_inf
end
end LeeYangSphereProductRoots
