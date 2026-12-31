import LeeYangSphereProductRoots
import LeeYangShellProduct
open MeasureTheory Set Filter Finset
open scoped Topology
namespace LeeYangSphereReindex
open LeeYangSphereProductRoots
noncomputable section
set_option maxHeartbeats 400000
theorem source_reindex(b ξ:ℕ→ℝ)(hb:∀i,0≤b i)(hS:Summable b)(e:ℕ≃active b)
 (ha:∀i,ξ i=(b (e i).1)⁻¹):
 LeeYangShellProduct.Product ξ (fun z:ℂ=>∏'i:ℕ,(1-(b i:ℂ)*z)):=by
 intro z
 let g:ℕ→ℕ:=fun i=>(e i).1
 let f:ℕ→ℂ:=fun i=>1-(b i:ℂ)*z
 have hInj:Function.Injective g:=Subtype.val_injective.comp e.injective
 have hCov:Function.mulSupport f⊆Set.range g:=by
   intro i hi
   have hPos:0<b i:=by
     by_contra! h
     have h0:b i=0:=le_antisymm h (hb i)
     apply hi
     simp [f,h0]
   obtain ⟨j,hj⟩:=e.surjective ⟨i,hPos⟩
   exact ⟨j,congrArg Subtype.val hj⟩
 have H:HasProd f (∏'i:ℕ,(1-(b i:ℂ)*z)):= (source_mult b hS z).hasProd
 have hOne:∀i:ℕ,i∉Set.range g→f i=1:=by
   intro i hi
   by_contra hn
   exact hi (hCov hn)
 have H':HasProd (f∘g) (∏'i:ℕ,(1-(b i:ℂ)*z)):=(hInj.hasProd_iff (f:=f) hOne).mpr H
 have he:f∘g=(fun i=>1-z/(ξ i:ℂ)):=by
   funext i
   unfold f g
   rw [ha i,Complex.ofReal_inv,div_eq_mul_inv,inv_inv,mul_comm z]
   rfl
 rw [he] at H'
 exact H'.tendsto_prod_nat
#print axioms source_reindex
end
end LeeYangSphereReindex
