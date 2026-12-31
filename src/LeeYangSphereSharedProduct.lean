import LeeYangPAxis
import LeeYangSpherePositiveSimple
import LeeYangHadamardGap
import LeeYangEntireApproxJoin
open MeasureTheory Set Filter
open scoped Topology
namespace LeeYangSphereSharedProduct
open LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangShellActualAnalytic LeeYangSpherePositiveSimple LeeYangSphereProjectionLaw
open LeeYangBoundedPSeries LeeYangBoundedPGrowth LeeYangPAxis
open LeeYangHadamardGap LeeYangEntireApprox
noncomputable section
theorem source_product (m:ℕ)(hm:1000000≤m)(hHad:OrderOneFactorization):
 ∃b:ℕ→ℝ, (∀i,0≤b i)∧Summable b∧∀z:ℂ,G m z=∏'i:ℕ,(1-(b i:ℂ)*z):=by
 let μ:=unitProjection (k m)
 letI:IsProbabilityMeasure μ:=source_unit_prob (k m)
 have hB:∀ᵐ x∂μ,|x|≤1:=(source_unit_support (k m)).mono (fun x hx=>abs_le.mpr hx)
 let f:=fun z:ℂ=>G m (-z)
 have hf0:f 0=1:=by simp [f,source_G0]
 have hd0:Differentiable ℂ (G m):=fun z=>(source_G_entire m z (mem_univ _)).differentiableAt
 have hd:Differentiable ℂ f:=hd0.comp differentiable_neg
 have hZ(z:ℂ)(hz:f z=0):z.im=0∧z.re<0:=by
   have H:=source_positive m hm (-z) hz
   simp only [Complex.neg_re,Complex.neg_im,neg_eq_zero] at H
   exact ⟨H.2,by linarith [H.1]⟩
 have hfP:f=(fun z=>P μ (-z)):=by funext z;exact congrFun (source_G_P m) (-z)
 have hGrowth0(z:ℂ):‖f z‖≤Real.exp (Real.sqrt ‖z‖):=by
   rw [hfP]
   have H:=source_growth μ 1 (by norm_num) hB (-z)
   simpa using H
 have hGrowth:∃K B:ℝ,0<K∧0<B∧∀z,‖f z‖≤K*Real.exp (B*‖z‖):=by
   refine ⟨Real.exp (1/4),1,Real.exp_pos _,by norm_num,?_⟩
   intro z
   apply (hGrowth0 z).trans
   rw [←Real.exp_add,one_mul]
   apply Real.exp_le_exp.mpr
   nlinarith [Real.sq_sqrt (norm_nonneg z),sq_nonneg (Real.sqrt ‖z‖-1/2)]
 have hReal(u:ℝ)(hu:0<u):(f (u:ℂ)).im=0:=by rw [hfP];exact (source_axis_pos μ 1 (by norm_num) hB u hu.le).2
 obtain ⟨d,b,hb,hlim⟩:=hHad f hd (by rw [hf0];norm_num) (by rw [hf0];norm_num) hZ hReal hGrowth
 rw [hf0,Complex.one_re] at hlim
 have hpos(u:ℝ)(hu:0<u):0<(f (u:ℂ)).re:=by
   rw [hfP]
   linarith [(source_axis_pos μ 1 (by norm_num) hB u hu.le).1]
 have hder(u:ℝ)(hu:0<u):0≤(deriv f (u:ℂ)).re:=by rw [hfP];exact source_axis_deriv μ 1 (by norm_num) hB u hu
 obtain ⟨α,hα,hS,hf⟩:=source_limit_class f 1 d b (by norm_num) hb hlim hpos hder hReal
 have hα0:α=0:=by
   by_contra hne
   have hp:0<α:=lt_of_le_of_ne hα (Ne.symm hne)
   let u:ℝ:=(2/α)^2
   have hu:0≤u:=sq_nonneg _
   have hProd:1≤prodR b u:=by simpa using source_prod_ge b hS hb u hu 0
   have hh:Real.exp (α*u)≤‖f (u:ℂ)‖:=by
     rw [hf,LeeYangEntireApproxJoin.source_real 1 α b hS hb,Complex.norm_real,Real.norm_eq_abs,realF,one_mul,abs_of_nonneg (by positivity)]
     exact le_mul_of_one_le_right (Real.exp_nonneg _) hProd
   have H:=Real.exp_le_exp.mp (hh.trans (hGrowth0 (u:ℂ)))
   rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] at H
   unfold u at H
   rw [Real.sqrt_sq (by positivity)] at H
   field_simp [hp.ne'] at H
   linarith
 refine ⟨b,hb,hS,?_⟩
 intro z
 have H:=hf (-z)
 rw [hα0] at H
 unfold f complexF at H
 simpa [zero_mul,Complex.exp_zero,mul_neg,sub_eq_add_neg] using H
#print axioms source_product
end
end LeeYangSphereSharedProduct
