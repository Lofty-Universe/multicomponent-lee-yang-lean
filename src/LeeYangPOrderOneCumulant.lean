import LeeYangPAxis
import LeeYangPConvexNonneg
import LeeYangHadamardGap
import LeeYangShellActualAnalytic
open MeasureTheory Set Filter Finset
open scoped Topology
namespace LeeYangPOrderOneCumulant
open LeeYangHadamardFinite LeeYangHadamardGap LeeYangPConvexNonneg
open LeeYangBoundedPSeries LeeYangPSecondOrder LeeYangBoundedPMGF LeeYangBoundedPGrowth LeeYangShellActualY LeeYangShellActualAnalytic
open LeeYangShellMomentFinal (L)
noncomputable section
def genR(b u:ℝ):ℝ:=(1+b*u)*Real.exp (-b*u)
def canonR(d:ℝ)(b:ℕ→ℝ)(n:ℕ)(u:ℝ):ℝ:=Real.exp (d*u)*∏i∈range n,genR (b i) u
theorem source_real (d:ℝ)(b:ℕ→ℝ)(n:ℕ)(u:ℝ):
 canon 1 d b n (u:ℂ)=(canonR d b n u:ℂ):=by
 unfold canon canonR gen genR
 push_cast
 simp [Complex.ofReal_exp]
theorem source_gen_mid(b u:ℝ)(hb:0≤b)(hu:0≤u):
 genR b (2*u)≤(genR b u)^2:=by
 unfold genR
 rw [mul_pow,←Real.exp_nat_mul]
 norm_num only [Nat.cast_ofNat]
 rw [show (2:ℝ)*(-b*u)=-b*(2*u) by ring]
 apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
 nlinarith [sq_nonneg (b*u)]
theorem source_midpoint (d:ℝ)(b:ℕ→ℝ)(hb:∀i,0≤b i)(F:ℂ→ℂ)(hlim:TendstoLocallyUniformly (canon 1 d b) F atTop)(u:ℝ)(hu:0≤u):
 0≤(F (u:ℂ)).re∧(F ((2*u:ℝ):ℂ)).re≤((F (u:ℂ)).re)^2:=by
 have hT(v:ℝ):Tendsto (fun n=>canonR d b n v) atTop (𝓝 (F (v:ℂ)).re):=by
   have H:=Complex.continuous_re.continuousAt.tendsto.comp ((tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (mem_univ (v:ℂ)))
   simpa [Function.comp_def,source_real] using H
 have hg(i:ℕ)(v:ℝ)(hv:0≤v):0≤genR (b i) v:=by unfold genR;have H:=hb i;positivity
 constructor
 · apply le_of_tendsto_of_tendsto tendsto_const_nhds (hT u)
   exact Eventually.of_forall (fun n=>by unfold canonR;apply mul_nonneg (Real.exp_nonneg _);exact prod_nonneg (fun i hi=>hg i u hu))
 · apply le_of_tendsto_of_tendsto (hT (2*u)) ((hT u).pow 2)
   exact Eventually.of_forall (fun n=>by
     dsimp only
     unfold canonR
     rw [mul_pow,←Real.exp_nat_mul]
     norm_num only [Nat.cast_ofNat]
     rw [show (2:ℝ)*(d*u)=d*(2*u) by ring,←Finset.prod_pow]
     apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
     exact prod_le_prod (fun i _=>hg i _ (by positivity)) (fun i _=>source_gen_mid _ _ (hb i) hu))
theorem source_cumulant(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)
 (d:ℝ)(c:ℕ→ℝ)(hc:∀i,0≤c i)(hP:TendstoLocallyUniformly (canon 1 d c) (fun z=>P μ (-z)) atTop):
 (∫x:ℝ,x^4∂μ)-3*(∫x:ℝ,x^2∂μ)^2≤0:=by
 have H:=source_algebra_nonneg (a μ) (b μ) (C μ) (source_a_nonneg μ) (source_b_nonneg μ) (source_C_nonneg μ)
   (fun u=>(P μ (-(u:ℂ))).re)
   (fun u hu=>source_remainder μ R hR hB u hu.1 hu.2)
   (fun u hu=>source_midpoint d c hc (fun z=>P μ (-z)) hP u hu)
 unfold a b at H
 nlinarith
theorem source_actual_zero(m:ℕ)(hm:1000000≤m)(hHad:OrderOneFactorization):
 ∃t:ℂ,0<t.re∧mgf (Y m) t=0:=by
 letI:=source_Y_prob m hm
 let f:=fun z:ℂ=>P (Y m) (-z)
 by_contra! hNo
 have hf0:f 0=1:=by simp [f,source_P_zero]
 have han:=source_Y_entire m hm
 have hd0:Differentiable ℂ (P (Y m)):=fun z=>(han z (mem_univ _)).differentiableAt
 have hd:Differentiable ℂ f:=hd0.comp differentiable_neg
 have hz(z:ℂ)(hz:f z=0):z.im=0∧z.re<0:=by
   let t:=LeeYangShellFreeFunction.root z
   have ht:t^2=z:=LeeYangShellFreeFunction.source_root z
   have ht0:t≠0:=by
     intro he
     have h0:z=0:=by rw [←ht,he,zero_pow (by decide)]
     rw [h0,hf0] at hz
     norm_num at hz
   have hM:mgf (Y m) t=0:=by rw [source_Y_mgf m hm,ht];exact hz
   have hN:mgf (Y m) (-t)=0:=by rw [source_Y_mgf m hm,neg_sq,ht];exact hz
   have hre:t.re=0:=by
     by_contra hne
     rcases lt_or_gt_of_ne hne with hp|hp
     · exact hNo (-t) (by rw [Complex.neg_re];linarith) hN
     · exact hNo t hp hM
   have him:t.im≠0:=by intro he;apply ht0;exact Complex.ext hre he
   rw [←ht,pow_two,Complex.mul_re,Complex.mul_im,hre]
   constructor
   · ring
   · nlinarith [sq_pos_of_ne_zero him]
 have hGrowth:∃K B:ℝ,0<K∧0<B∧∀z,‖f z‖≤K*Real.exp (B*‖z‖):=by
   refine ⟨Real.exp ((L m:ℝ)/4),1,Real.exp_pos _,by norm_num,?_⟩
   intro z
   unfold f
   apply (source_Y_growth m hm (-z)).trans
   rw [norm_neg,←Real.exp_add,one_mul]
   apply Real.exp_le_exp.mpr
   nlinarith [Real.sq_sqrt (show 0≤(L m:ℝ) by positivity),Real.sq_sqrt (norm_nonneg z),sq_nonneg (Real.sqrt ‖z‖-Real.sqrt (L m)/2)]
 obtain ⟨d,c,hc,hlim⟩:=hHad f hd (by rw [hf0];norm_num) (by rw [hf0];norm_num) hz (fun u hu=>(LeeYangPAxis.source_axis_pos (Y m) _ (Real.sqrt_nonneg _) (source_Y_bounded m hm) u hu.le).2) hGrowth
 rw [hf0,Complex.one_re] at hlim
 have H:=source_cumulant (Y m) _ (Real.sqrt_nonneg _) (source_Y_bounded m hm) d c hc hlim
 linarith [source_Y_fourth m hm]
#print axioms source_actual_zero
end
end LeeYangPOrderOneCumulant
