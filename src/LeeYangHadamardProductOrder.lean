import LeeYangHadamardProduct
import Mathlib.Analysis.Analytic.Order
open Set Filter Finset
open scoped BigOperators Topology
namespace LeeYangHadamardProductOrder
set_option maxHeartbeats 100000
open LeeYangHadamardProduct
noncomputable section
variable {ι:Type*}
theorem source_nonzero (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g)))(z:ℂ)(hNo:∀i,a i*z≠1):P g a z≠0:=by
  let F:ι→ℂ:=fun i=>factor g (a i*z)-1
  have hD:Summable (fun i=>‖F i‖):=source_diff_summable g a ha z
  have he:(fun i=>1+F i)=(fun i=>factor g (a i*z)):=by funext i;unfold F;ring
  have hNZ:∀i,1+F i≠0:=fun i=>by rw [congrFun he];exact mt (source_factor_zero g _).mp (hNo i)
  have h:(∏' i, (1+F i))≠0:=tprod_one_add_ne_zero_of_summable hNZ hD
  unfold P
  rw [he] at h
  exact h
theorem split_helper (s:Finset ι)(f:ι→ℂ)(x:ℂ)
 (hQ:HasProd (f ∘ (↑) : {i:ι//i∉s}→ℂ) x) :
 (∏' i : ι, f i)=(∏ i∈s,f i)*x := by
 have hFin : HasProd (f ∘ (↑) : (↑s:Set ι)→ℂ) (∏ i∈s,f i) := s.hasProd f
 have h : HasProd f ((∏ i∈s,f i)*x) :=
   HasProd.mul_compl (s:=(↑s:Set ι)) hFin hQ
 exact h.tprod_eq
theorem source_split (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g)))(z:ℂ)(s:Finset ι):
    P g a z=(∏i∈s,factor g (a i*z))*P g (fun i:{i:ι//i∉s}=>a i.val) z:=by
  have hsub : Summable (fun i:{i:ι//i∉s}=>‖a i.val‖^(degree g)) :=
    ha.comp_injective Subtype.val_injective
  have hQ : HasProd (fun i:{i:ι//i∉s}=>factor g (a i.val*z))
      (P g (fun i:{i:ι//i∉s}=>a i.val) z) :=
    (source_local g (fun i:{i:ι//i∉s}=>a i.val) hsub).hasProd (Set.mem_univ z)
  exact split_helper s (fun i : ι => factor g (a i*z)) _ hQ
theorem source_finite_factor (g:Bool)(a:ι→ℂ)(z:ℂ)(s:Finset ι)(hs:∀i∈s,a i*z=1):
    ∃Lprod:ℂ→ℂ,Differentiable ℂ Lprod∧Lprod z≠0∧∀w,(∏i∈s,factor g (a i*w))=(w-z)^s.card*Lprod w:=by
  classical
  let L:ι→ℂ→ℂ:=fun i w=>if g then -a i*Complex.exp (a i*w) else -a i
  have hLi:∀i,Differentiable ℂ (L i):=fun i=>by cases g<;>unfold L<;>simp<;>fun_prop
  have hLf:∀i∈s,∀w:ℂ,factor g (a i*w)=(w-z)*L i w:=by
    intro i hi w
    have ha':a i*z=1:=hs i hi
    have hLin:1-a i*w=(w-z)*(-a i):=by linear_combination (norm:=ring) -ha'
    cases g <;> simp only [factor,L,Bool.false_eq_true,if_true,if_false]
    · exact hLin
    · rw [hLin];ring
  let Lprod:ℂ→ℂ:=fun w=>∏i∈s,L i w
  have hLprod:Differentiable ℂ Lprod:=Differentiable.fun_finset_prod (fun i _=>hLi i)
  have hLprod0:Lprod z≠0:=by
    unfold Lprod
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h:a i≠0:=by intro he;have H: a i*z=1:=hs i hi;rw [he,zero_mul] at H;norm_num at H
    cases g<;>simp [L,h,Complex.exp_ne_zero]
  have heProd:(fun w=>∏i∈s,factor g (a i*w))=(fun w=>(w-z)^s.card*Lprod w):=by
    funext w
    calc
      _=∏i∈s,(w-z)*L i w:=Finset.prod_congr rfl (fun i hi=>hLf i hi w)
      _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact ⟨Lprod,hLprod,hLprod0,fun w=>congrFun heProd w⟩
theorem source_order (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g)))(z:ℂ)
    (s:Finset ι)(hs:∀i,i∈s↔a i*z=1):
    analyticOrderAt (P g a) z=s.card:=by
  classical
  let Q:ℂ→ℂ:=P g (fun i:{i:ι//i∉s}=>a i.val)
  have hQsum:Summable (fun i:{i:ι//i∉s}=>‖a i.val‖^(degree g)):=ha.comp_injective Subtype.val_injective
  have hQ:Differentiable ℂ Q:=source_entire g _ hQsum
  have hQnz:Q z≠0:=source_nonzero g _ hQsum z (fun i h=>i.property ((hs _).mpr h))
  have hPprod:∀w,P g a w=(∏i∈s,factor g (a i*w))*Q w:=fun w=>source_split g a ha w s
  obtain ⟨Lprod,hL,hL0,hLf⟩:=source_finite_factor g a z s (fun i hi=>(hs i).mp hi)
  have hP:Differentiable ℂ (P g a):=source_entire g a ha
  have hR:Differentiable ℂ (fun w=>Lprod w*Q w):=hL.mul hQ
  exact (hP.analyticAt z).analyticOrderAt_eq_natCast.mpr ⟨fun w=>Lprod w*Q w,hR.analyticAt z,mul_ne_zero hL0 hQnz,Eventually.of_forall (fun w=>by rw [hPprod,hLf,mul_assoc];simp only [smul_eq_mul])⟩
#print axioms source_nonzero
#print axioms source_split
#print axioms source_finite_factor
#print axioms source_order
end
end LeeYangHadamardProductOrder
