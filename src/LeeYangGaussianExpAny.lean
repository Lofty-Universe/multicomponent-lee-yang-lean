import LeeYangExpSum
import LeeYangGaussianExpSeq
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianExpAny
open LeeYangLineDeriv LeeYangComplexLine LeeYangOperator LeeYangExpAlgebra LeeYangExpAdd LeeYangExpSum LeeYangGaussianMGF LeeYangGaussianExpSeq
noncomputable section
variable {ι I:Type}[Fintype ι][DecidableEq ι][Fintype I][DecidableEq I]
theorem source_integral (q:ℕ)(z:ι→ℂ)(c:I→ℂ)(s:I→ℝ)(v:I→ι→ℝ)(hc:∀i,c i^2/2=(s i:ℂ))
    (p:Poly (ι:=ι))(hp:p.totalDegree<2*(q+1)):
    (∫G:I→ℝ,evalC (fun i=>z i+∑j:I,c j*(G j:ℂ)*(v j i:ℂ)) p ∂standard)=evalC z (expFin q 1 (∑j:I,s j•(Dlin (v j))^2) p):=by
  let e:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let E:=MeasurableEquiv.piCongrLeft (fun _:I=>ℝ) e
  have hm:=measurePreserving_piCongrLeft (fun _:I=>gaussianReal 0 1) e
  let f:=fun G:I→ℝ=>evalC (fun i=>z i+∑j:I,c j*(G j:ℂ)*(v j i:ℂ)) p
  let g:=fun G:Fin (Fintype.card I)→ℝ=>evalC (fun i=>z i+∑j:Fin (Fintype.card I),c (e j)*(G j:ℂ)*(v (e j) i:ℂ)) p
  have he:f∘E=g:=by
    funext G
    unfold f g
    simp only [Function.comp_apply]
    apply congrArg (fun x:ι→ℂ=>evalC x p)
    funext i
    congr 1
    rw [←e.sum_comp]
    simp [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  have hi:(∫G:I→ℝ,f G ∂standard)=∫G:Fin (Fintype.card I)→ℝ,g G ∂standard:=by
    change ∫G:I→ℝ,f G ∂(Measure.pi (fun _:I=>gaussianReal 0 1))=∫G:Fin (Fintype.card I)→ℝ,g G ∂(Measure.pi (fun _=>gaussianReal 0 1))
    rw [←hm.integral_comp']
    change (∫G:Fin (Fintype.card I)→ℝ,(f ∘ E) G ∂(Measure.pi (fun _=>gaussianReal 0 1)))=_
    rw [he]
  rw [hi]
  unfold g
  have H:=LeeYangGaussianExpSeq.source_integral q z (c∘e) (s∘e) (v∘e) (fun j=>hc (e j)) p hp
  simp only [Function.comp_apply] at H
  rw [H,LeeYangExpSum.source_seq _ _ _ _ hp]
  have hSum:(∑j:Fin (Fintype.card I),(s∘e) j•(Dlin ((v∘e) j))^2)=∑j:I,s j•(Dlin (v j))^2:=e.sum_comp (fun j:I=>s j•(Dlin (v j))^2)
  rw [hSum]
#print axioms source_integral
end
end LeeYangGaussianExpAny

