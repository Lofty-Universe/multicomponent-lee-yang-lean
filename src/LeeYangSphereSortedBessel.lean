import LeeYangSphereProductDistinct
import LeeYangIncreasingRoots
import LeeYangSphereReindex
open MeasureTheory Set Filter Finset
open scoped Topology
namespace LeeYangSphereSortedBessel
open LeeYangSphereProductRoots LeeYangSphereProductDistinct LeeYangIncreasingRoots LeeYangShellFreeFunction
open LeeYangSphereSharedProduct LeeYangSpherePositiveSimple
noncomputable section
set_option maxHeartbeats 600000
theorem source_sorted(m:ℕ)(hm:1000000≤m)(hHad:LeeYangHadamardGap.OrderOneFactorization):
 ∃ξ:ℕ→ℝ,(∀i,0<ξ i)∧StrictMono ξ∧LeeYangShellProduct.Product ξ (G m)∧
    (∀i,G m (ξ i:ℂ)=0)∧(∀z:ℝ,G m z=0→∃j,z=ξ j):=by
 obtain ⟨b,hb,hS,hP⟩:=source_product m hm hHad
 have hD:=source_distinct m hm b hb hS hP
 have hInj:Set.InjOn (fun i=> (b i)⁻¹) (active b):=by
   intro i hi j hj he
   apply hD i j hi hj
   exact inv_injective he
 have hGood:Good (roots b):=by
   constructor
   · rintro x ⟨i,hi,rfl⟩
     exact inv_pos.mpr hi
   · exact (source_active_inf m b hb hS hP).image hInj
   · exact source_finite_below b hb hS
 let ξ:=seq (roots b) hGood
 have hx(i:ℕ):ξ i∈roots b:=source_mem _ _ _
 have hmono:StrictMono ξ:=source_mono _ _
 have hcover(z:ℝ)(hz:z∈roots b):∃n,ξ n=z:=source_complete _ _ _ hz
 have hPos(i:ℕ):0<ξ i:=hGood.positive _ (hx i)
 have H(i:ℕ):∃j:active b,(b j.1)⁻¹=ξ i:=by
   obtain ⟨j,hj,hr⟩:=hx i
   exact ⟨⟨j,hj⟩,hr⟩
 let a:ℕ→active b:=fun i=>(H i).choose
 have ha(i:ℕ):(b (a i).1)⁻¹=ξ i:=(H i).choose_spec
 have hBij:Function.Bijective a:=by
   constructor
   · intro i j hij
     apply hmono.injective
     rw [←ha i,←ha j,hij]
   · intro j
     obtain ⟨i,hi⟩:=hcover ((b j.1)⁻¹) ⟨j.1,j.2,rfl⟩
     refine ⟨i,?_⟩
     apply Subtype.ext
     exact hInj (a i).2 j.2 ((ha i).trans hi)
 let e:=Equiv.ofBijective a hBij
 have hProd:LeeYangShellProduct.Product ξ (G m):=by
   have H:=LeeYangSphereReindex.source_reindex b ξ hb hS e (fun i=>(ha i).symm)
   have he:G m=(fun z:ℂ=>∏'i:ℕ,(1-(b i:ℂ)*z)):=funext hP
   rwa [he]
 have hRoots(i:ℕ):G m (ξ i:ℂ)=0:=by
   obtain ⟨j,hj,hjr⟩:=hx i
   rw [hP]
   exact (source_root_iff b hb hS _).2 ⟨j,hj,by exact_mod_cast hjr.symm⟩
 have hAll(z:ℝ)(hz:G m (z:ℂ)=0):∃j,z=ξ j:=by
   rw [hP] at hz
   obtain ⟨i,hi,he⟩:=(source_root_iff b hb hS _).1 hz
   have hh:z=(b i)⁻¹:=by exact_mod_cast he
   obtain ⟨j,hj⟩:=hcover z ⟨i,hi,hh.symm⟩
   exact ⟨j,hj.symm⟩
 exact ⟨ξ,hPos,hmono,hProd,hRoots,hAll⟩
#print axioms source_sorted
end
end LeeYangSphereSortedBessel
