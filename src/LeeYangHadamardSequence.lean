import LeeYangHadamardRoots
import LeeYangHadamardProduct
import Mathlib.Logic.Denumerable
open Set Filter Function
open scoped Topology
namespace LeeYangHadamardSequence
open LeeYangHadamardProduct LeeYangHadamardRoots
noncomputable section
theorem source_encode {ι:Type*}[Countable ι](g:Bool)(a:ι→ℂ)
    (ha:Summable (fun i=>‖a i‖^(degree g))):
    ∃t:ℕ→ℂ,(∀ n,t n=0∨∃i,t n=a i)∧Summable (fun n=>‖t n‖^(degree g))∧∀z,P g t z=P g a z:=by
  classical
  letI:Encodable ι:=Encodable.ofCountable _
  let e:ι→ℕ:=Encodable.encode
  have he:Injective e:=Encodable.encode_injective
  let t:ℕ→ℂ:=Function.extend e a 0
  refine ⟨t,?_,?_,?_⟩
  · intro n
    by_cases h:∃i,e i=n
    · obtain ⟨i,rfl⟩:=h
      exact Or.inr ⟨i,he.extend_apply _ _ _⟩
    · exact Or.inl (Function.extend_apply' _ _ _ h)
  · have hEq:(fun n=>‖t n‖^(degree g))=Function.extend e (fun i=>‖a i‖^(degree g)) 0:=by
      funext n
      by_cases h:∃i,e i=n
      · obtain ⟨i,rfl⟩:=h
        unfold t
        rw [he.extend_apply,he.extend_apply]
      · rw [Function.extend_apply' _ _ _ h]
        unfold t
        rw [Function.extend_apply' _ _ _ h]
        change ‖(0:ℂ)‖^(degree g)=(0:ℝ)
        rw [norm_zero]
        cases g <;> simp [degree]
    rw [hEq,summable_extend_zero he]
    exact ha
  · intro z
    have hEq:(fun n=>factor g (t n*z))=Function.extend e (fun i=>factor g (a i*z)) 1:=by
      funext n
      by_cases h:∃i,e i=n
      · obtain ⟨i,rfl⟩:=h
        unfold t
        rw [he.extend_apply,he.extend_apply]
      · rw [Function.extend_apply' _ _ _ h]
        unfold t
        rw [Function.extend_apply' _ _ _ h]
        change factor g ((0:ℂ)*z)=1
        rw [zero_mul,source_factor_one]
    unfold P
    rw [hEq,tprod_extend_one he]
theorem source_infinite_seq (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(hInf:{z|f z=0}.Infinite)
    (hCount:Countable (Z f))(ha:Summable (fun i:I f=>‖a i‖^(degree false))):
    ∃q:ℕ→ℂ,(∀n,f (q n)=0)∧(∀z,f z=0→∃n,q n=z)∧
      ∀z,Tendsto (fun n=>∏i∈Finset.range n,(1-z/q i)) atTop (𝓝 (P false (a (f:=f)) z)):=by
  letI:Countable (Z f):=hCount
  letI:Infinite (I f):=source_infinite f hf h0 hInf
  let e:ℕ≃I f:=Classical.choice (nonempty_equiv_of_countable)
  let q:ℕ→ℂ:=fun n=>(e n).1.val
  refine ⟨q,fun n=>(e n).1.property,?_,?_⟩
  · intro z hz
    let i:I f:=⟨⟨z,hz⟩,⟨0,(LeeYangHadamardCount.source_mult f hf h0 z).mpr hz⟩⟩
    exact ⟨e.symm i,by unfold q;rw [e.apply_symm_apply] <;> rfl⟩
  · intro z
    have hq:Summable (fun n=>‖a (e n)‖^(degree false)):=ha.comp_injective e.injective
    have H:= (source_local false (fun n=>a (e n)) hq).tendstoLocallyUniformlyOn_finsetRange.tendsto_at (mem_univ z)
    have hEq: P false (fun n=>a (e n)) z=P false (a (f:=f)) z:=by unfold P;exact e.tprod_eq (fun i:I f=>factor false (a i*z))
    rw [hEq] at H
    simpa [factor,q,a,div_eq_inv_mul,mul_comm] using H
#print axioms source_encode
#print axioms source_infinite_seq
end
end LeeYangHadamardSequence