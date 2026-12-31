import LeeYangHadamardRoots
import LeeYangHadamardProduct
open Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangHadamardRootProduct
open LeeYangHadamardCount LeeYangHadamardRoots LeeYangHadamardProduct
noncomputable section
theorem source_root (f:ℂ→ℂ)(h0:f 0≠0)(i:I f)(z:ℂ):a i*z=1↔i.1.val=z:=by
  have hne:i.1.val≠0:=by intro h;have H:=i.1.property;rw [h] at H;exact h0 H
  unfold a
  constructor
  · intro h
    calc
      i.1.val=i.1.val*1:=by ring
      _=i.1.val*(i.1.val⁻¹*z):=by rw [h]
      _=z:=by rw [←mul_assoc,mul_inv_cancel₀ hne,one_mul]
  · intro h
    rw [←h,inv_mul_cancel₀ hne]
theorem source_root_order_of_order (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(g:Bool)
    (ha:Summable (fun i:I f=>‖a i‖^(degree g)))(hProdOrder:∀(z:ℂ)(s:Finset (I f)),(∀i,i∈s↔a i*z=1)→analyticOrderAt (P g (a (f:=f))) z=s.card)(z:ℂ):analyticOrderAt (P g (a (f:=f))) z=analyticOrderAt f z:=by
  classical
  by_cases hz:f z=0
  · obtain ⟨e⟩:=source_fiber f hf h0 z hz
    let S:Set (I f):={i|i.1.val=z}
    letI:Fintype S:=Fintype.ofEquiv (Fin (mult f z)) e.symm
    have hS:S.Finite:=Set.toFinite _
    let s:=hS.toFinset
    have hs:∀i,i∈s↔a i*z=1:=fun i=>hS.mem_toFinset.trans (source_root f h0 i z).symm
    have hc:s.card=mult f z:=by
      rw [←Fintype.card_coe]
      have he:(↑s:Type)≃S:=Equiv.subtypeEquivRight (fun i=>hS.mem_toFinset)
      exact (Fintype.card_congr (he.trans e)).trans (Fintype.card_fin _)
    rw [hProdOrder z s hs,hc]
    exact Nat.cast_analyticOrderNatAt (source_order_finite f hf h0 z)
  · have hs:∀i:I f,i∈(∅:Finset (I f))↔a i*z=1:=by
      intro i
      simp only [Finset.notMem_empty,false_iff]
      intro h
      have he: i.1.val=z:=(source_root f h0 i z).mp h
      exact hz (he ▸ i.1.property)
    rw [hProdOrder z ∅ hs,Finset.card_empty,Nat.cast_zero,(hf.analyticAt z).analyticOrderAt_eq_zero.mpr hz]
theorem source_P0 (f:ℂ→ℂ)(g:Bool):P g (a (f:=f)) 0=1:=by unfold P; simp [source_factor_one]
#print axioms source_root_order_of_order
#print axioms source_P0
end
end LeeYangHadamardRootProduct