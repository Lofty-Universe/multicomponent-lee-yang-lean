import LeeYangGaussianExpAny
import LeeYangEdgeOperator
import LeeYangSpinPoly
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangActualOperator
open LeeYangLineDeriv LeeYangComplexLine LeeYangOperator LeeYangExpAlgebra LeeYangExpSum LeeYangGaussianMGF LeeYangGaussianSource LeeYangEdgeDirection LeeYangEdgeOperator
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def edgeSeq (q:ℕ)(a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:Fin (Fintype.card (V×V))≃V×V)(p:Poly (ι:=Pos V n)):Poly (ι:=Pos V n):=
  opSeq q (Fintype.card (V×V)) (fun j=>(A (e j).1 (e j).2/4)•Ledge a0 A J (e j)) p
theorem source_operator (q:ℕ)(a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(hFirst:∀i j,J i j a0=A i j)
    (e:Fin (Fintype.card (V×V))≃V×V)(p:Poly (ι:=Pos V n))(hp:p.totalDegree<2*(q+1))(z:Pos V n→ℂ):
    (∫G:Idx V n→ℝ,evalC (fun i=>z i+Tinv a0 (fun k=>field A J G k.1 k.2) i) p ∂standard)
      =evalC z (edgeSeq q a0 A J e p):=by
  simp_rw [LeeYangEdgeDirection.source_Tinv a0 A J hFirst]
  rw [LeeYangGaussianExpAny.source_integral q z (c a0 A) (s a0 A) (direction A J) (LeeYangEdgeDirection.source_coeff a0 A hA) p hp]
  unfold edgeSeq
  rw [source_opSeq q _ (fun j=>LeeYangEdgeOperator.source_drop a0 A J (e j)) (fun i j=>LeeYangEdgeOperator.source_comm a0 A J (e i) (e j)) p hp,LeeYangEdgeOperator.source_total]
  have hs:∑j:Fin (Fintype.card (V×V)),(A (e j).1 (e j).2/4)•Ledge a0 A J (e j)=∑j:V×V,(A j.1 j.2/4)•Ledge a0 A J j:=e.sum_comp (fun j=> (A j.1 j.2/4)•Ledge a0 A J j)
  rw [hs]
theorem source_operator_original (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(hFirst:∀i j,J i j a0=A i j)
    (e:Fin (Fintype.card (V×V))≃V×V)(p:Poly (ι:=Pos V n))(z:Pos V n→ℂ):
    (∫G:Idx V n→ℝ,evalC (fun i=>z i+Tinv a0 (fun k=>field A J G k.1 k.2) i) p ∂standard)
      =evalC z (edgeSeq (p.totalDegree/2) a0 A J e p):=source_operator _ a0 A J hA hFirst e p (by omega) z
theorem source_spin {I:Type}[Fintype I](q:ℕ)(a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(hFirst:∀i j,J i j a0=A i j)
    (e:Fin (Fintype.card (V×V))≃V×V)(site:I→V)(b:I→ℝ)(C0:ℝ)
    (hp:(LeeYangSpinPoly.P a0 site b C0).totalDegree<2*(q+1))(z:Pos V n→ℂ):
    (∫G:Idx V n→ℝ,LeeYangSpinPoly.f site b C0 (fun i=>LeeYangSpinPoly.T a0 z i+(field A J G i.1 i.2:ℂ)) ∂standard)
      =evalC z (edgeSeq q a0 A J e (LeeYangSpinPoly.P a0 site b C0)):=by
  simp_rw [←LeeYangSpinPoly.source_shift a0 A J,←LeeYangSpinPoly.source_eval]
  exact source_operator q a0 A J hA hFirst e _ hp z
#print axioms source_operator
#print axioms source_operator_original
#print axioms source_spin
end
end LeeYangActualOperator

