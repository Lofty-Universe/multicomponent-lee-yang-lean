import LeeYangSpinPoly
import LeeYangSpinCone
open BigOperators Finset
namespace LeeYangSpinDomain
open LeeYangSpinPoly LeeYangSpinCone LeeYangEdgeDirection
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def D (a0:Fin n):Set (Pos V n→ℂ):={h|∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,((h (i,a)).im)^2)<(h (i,a0)).re}
theorem source_T (a0:Fin n)(x w:Pos V n→ℝ)(hw:w∈K a0):
    T a0 (fun i=>(x i:ℂ)+Complex.I*(w i:ℂ))∈D a0:=by
  intro i
  have hS:∑a∈Finset.univ.erase a0,((T a0 (fun i=>(x i:ℂ)+Complex.I*(w i:ℂ)) (i,a)).im)^2=∑a∈Finset.univ.erase a0,(w (i,a))^2:=by
    apply Finset.sum_congr rfl
    intro a ha
    simp [T,(Finset.mem_erase.mp ha).1,Complex.mul_im]
  rw [hS]
  simpa [T,Complex.mul_re] using hw i
theorem source_rep (a0:Fin n)(h:Pos V n→ℂ)(hh:h∈D a0):
    ∃x w:Pos V n→ℝ,w∈K a0∧T a0 (fun i=>(x i:ℂ)+Complex.I*(w i:ℂ))=h:=by
  let z:=fun i:Pos V n=>(if i.2=a0 then Complex.I else 1)*h i
  refine ⟨fun i=>(z i).re,fun i=>(z i).im,?_,?_⟩
  · intro i
    have hS:∑a∈Finset.univ.erase a0,((z (i,a)).im)^2=∑a∈Finset.univ.erase a0,((h (i,a)).im)^2:=by
      apply Finset.sum_congr rfl
      intro a ha
      simp [z,(Finset.mem_erase.mp ha).1]
    rw [hS]
    simpa [z,Complex.mul_im] using hh i
  · funext i
    have hz:((z i).re:ℂ)+Complex.I*((z i).im:ℂ)=z i:=by rw [mul_comm];exact Complex.re_add_im _
    unfold T
    change (if i.2=a0 then -Complex.I else 1)*(((z i).re:ℂ)+Complex.I*((z i).im:ℂ))=h i
    rw [hz]
    unfold z
    by_cases he:i.2=a0 <;> simp [he,←mul_assoc]
#print axioms source_T
#print axioms source_rep
end
end LeeYangSpinDomain
