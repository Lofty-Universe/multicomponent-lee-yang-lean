import LeeYangHadamardSummable
import Mathlib.Logic.Denumerable
open Set Filter Finset
open scoped BigOperators
namespace LeeYangHadamardRoots
open LeeYangHadamardCount LeeYangHadamardSummable
noncomputable section
def Z (f:ℂ→ℂ):Type:={z:ℂ//f z=0}
abbrev I (f:ℂ→ℂ):Type:=Σ z:Z f,Fin (mult f z.val)
def a {f:ℂ→ℂ}(i:I f):ℂ:=(i.1.val)⁻¹
theorem source_a_ne {f:ℂ→ℂ}(h0:f 0≠0)(i:I f):a i≠0:=by
  unfold a
  apply inv_ne_zero
  intro h
  have H:=i.1.property
  rw [h] at H
  exact h0 H
theorem source_countable (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(p:ℝ)
    (hs:Summable (fun z:ℂ=>(mult f z:ℝ)*‖z‖^(-p))):Countable (Z f):=by
  let F:ℂ→ℝ:=fun z=>(mult f z:ℝ)*‖z‖^(-p)
  apply Set.Countable.to_subtype
  apply hs.countable_support.mono
  intro z hz
  have hZ:f z=0:=hz
  have hzn:z≠0:=by intro h;exact h0 (h ▸ hZ)
  have hm:0<mult f z:=(source_mult f hf h0 z).mpr hZ
  change F z≠0
  exact mul_ne_zero (by exact_mod_cast hm.ne') ((Real.rpow_pos_of_pos (norm_pos_iff.mpr hzn) _).ne')
theorem source_summable (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(p:ℝ)
    (hs:Summable (fun z:ℂ=>(mult f z:ℝ)*‖z‖^(-p))):Summable (fun i:I f=>‖a i‖^p):=by
  classical
  have hZ:Summable (fun z:Z f=>(mult f z.val:ℝ)*‖z.val‖^(-p)):=hs.comp_injective Subtype.val_injective
  apply (summable_sigma_of_nonneg (fun i:I f=>Real.rpow_nonneg (norm_nonneg _) _)).mpr
  refine ⟨fun z=>Summable.of_finite,?_⟩
  have he:(fun z:Z f=>∑' y:Fin (mult f z.val),‖a (⟨z,y⟩:I f)‖^p)=(fun z:Z f=>(mult f z.val:ℝ)*‖z.val‖^(-p)):=by
    funext z
    simp only [a,norm_inv,Real.inv_rpow (norm_nonneg _),←Real.rpow_neg (norm_nonneg _),tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he];exact hZ
theorem source_infinite (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(hInf:{z|f z=0}.Infinite):Infinite (I f):=by
  letI:Infinite (Z f):=hInf.to_subtype
  exact Infinite.of_injective (fun z:Z f=>(⟨z,⟨0,(source_mult f hf h0 z.val).mpr z.property⟩⟩:I f)) (fun x y h=>congrArg Sigma.fst h)
theorem source_fiber (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)(z:ℂ)(hz:f z=0):
    Nonempty ({i:I f|i.1.val=z}≃Fin (mult f z)):=by
  let Zz:Z f:=⟨z,hz⟩
  have H:∀i:{i:I f|i.1.val=z},i.val.1=Zz:=fun i=>Subtype.ext i.property
  refine ⟨⟨(fun i=>Fin.cast (congrArg (fun x : Z f => mult f x.val) (H i)) i.val.2),(fun k=>⟨⟨Zz,k⟩,rfl⟩),?_,?_⟩⟩
  · intro i
    rcases i with ⟨⟨y,k⟩,hy⟩
    have he:y=Zz:=Subtype.ext hy
    subst y
    rfl
  · intro k
    rfl
#print axioms source_countable
#print axioms source_summable
#print axioms source_infinite
#print axioms source_fiber
end
end LeeYangHadamardRoots