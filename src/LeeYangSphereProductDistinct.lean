import LeeYangSphereProductRoots
import LeeYangEntireUniform
import Mathlib.Analysis.Complex.LocallyUniformLimit
open MeasureTheory Set Filter Finset
open scoped Topology
namespace LeeYangSphereProductDistinct
open LeeYangSphereProductRoots LeeYangShellFreeFunction LeeYangSpherePositiveSimple LeeYangShellActualAnalytic
noncomputable section
def part(b:ℕ→ℝ)(n:ℕ)(z:ℂ):ℂ:=∏i∈range n,(1-(b i:ℂ)*z)
theorem source_local (m:ℕ)(b:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(hP:∀z:ℂ,G m z=∏'i:ℕ,(1-(b i:ℂ)*z)):
 TendstoLocallyUniformly (part b) (G m) atTop:=by
 rw [tendstoLocallyUniformly_iff_forall_isCompact]
 intro K hK
 have H:=LeeYangEntireUniform.source_product b hS hb ((fun z:ℂ=>-z) '' K) (hK.image continuous_neg)
 rw [Metric.tendstoUniformlyOn_iff] at H ⊢
 intro ε he
 filter_upwards [H ε he] with n hn
 intro z hz
 have H0:=hn (-z) (mem_image_of_mem _ hz)
 unfold part
 rw [hP]
 simpa [sub_eq_add_neg,mul_neg] using H0
theorem source_deriv_zero (b:ℕ→ℝ)(i j n:ℕ)(hij:i≠j)(hi:i<n)(hj:j<n)(z:ℂ)(h0:1-(b i:ℂ)*z=0)(h1:1-(b j:ℂ)*z=0):
 deriv (part b n) z=0:=by
 let s:=(range n).erase i
 let t:=s.erase j
 have hj':j∈s:=mem_erase.mpr ⟨Ne.symm hij,mem_range.mpr hj⟩
 have he:part b n=(fun z=>(1-(b i:ℂ)*z)*(1-(b j:ℂ)*z)*(∏r∈t,(1-(b r:ℂ)*z))):=by
   funext z
   unfold part
   rw [←mul_prod_erase (range n) _ (mem_range.mpr hi),←mul_prod_erase s _ hj']
   ring
 have hiDer:HasDerivAt (fun z:ℂ=>1-(b i:ℂ)*z) (-(b i:ℂ)) z:=by
   convert! (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (b i:ℂ)) using 1 <;> norm_num [id_eq]
 have hjDer:HasDerivAt (fun z:ℂ=>1-(b j:ℂ)*z) (-(b j:ℂ)) z:=by
   convert! (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (b j:ℂ)) using 1 <;> norm_num [id_eq]
 have hD:Differentiable ℂ (fun z=>∏r∈t,(1-(b r:ℂ)*z)):=by fun_prop
 have H:= (hiDer.mul hjDer).mul ((hD z).hasDerivAt)
 rw [he]
 have hEq:HasDerivAt (fun z=>(1-(b i:ℂ)*z)*(1-(b j:ℂ)*z)*(∏r∈t,(1-(b r:ℂ)*z))) 0 z:=by
   convert! H using 1
   all_goals first | rfl | (funext x;rfl) | (simp [h0,h1])
 exact hEq.deriv
theorem source_distinct (m:ℕ)(hm:1000000≤m)(b:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(hP:∀z:ℂ,G m z=∏'i:ℕ,(1-(b i:ℂ)*z)):
 ∀i j,0<b i→0<b j→b i=b j→i=j:=by
 intro i j hi hj hbij
 by_contra hij
 let z:ℂ:=((b i)⁻¹:ℝ)
 have hz:G m z=0:=by rw [hP];exact (source_root_iff b hb hS z).2 ⟨i,hi,rfl⟩
 have h0:1-(b i:ℂ)*z=0:=by unfold z;rw [Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hi.ne'),sub_self]
 have h1:1-(b j:ℂ)*z=0:=by rw [←hbij];exact h0
 have hlim:=tendstoLocallyUniformlyOn_univ.mpr (source_local m b hb hS hP)
 have hDL:∀n,(Differentiable ℂ (part b n)):=by intro n;unfold part;fun_prop
 have hd: Tendsto (fun n=>deriv (part b n) z) atTop (𝓝 (deriv (G m) z)):=
   (hlim.deriv (Eventually.of_forall (fun n=>(hDL n).differentiableOn)) isOpen_univ).tendsto_at (mem_univ z)
 have hconst:∀ᶠ n in atTop,deriv (part b n) z=0:=by
   filter_upwards [eventually_gt_atTop (max i j)] with n hn
   exact source_deriv_zero b i j n hij ((le_max_left _ _).trans_lt hn) ((le_max_right _ _).trans_lt hn) z h0 h1
 have heq:(fun n=>deriv (part b n) z)=ᶠ[atTop] (fun _=>0):=hconst
 have hzD:deriv (G m) z=0:=tendsto_nhds_unique hd (tendsto_const_nhds.congr' heq.symm)
 have hG:Differentiable ℂ (G m):=fun x=>(source_G_entire m x (mem_univ _)).differentiableAt
 have hRe:deriv (fun x:ℝ=>(G m (x:ℂ)).re) ((b i)⁻¹)=0:=by
   have hDer:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt ((b i)⁻¹) ((hG z).hasDerivAt.comp_ofReal)
   have H:=hDer.deriv
   change _= (deriv (G m) z).re at H
   rw [hzD,Complex.zero_re] at H
   exact H
 have hr:(G m (((b i)⁻¹:ℝ):ℂ)).re=0:=by rw [hz,Complex.zero_re]
 exact (source_simple m hm _ (inv_pos.mpr hi) hr) hRe
#print axioms source_distinct
end
end LeeYangSphereProductDistinct
