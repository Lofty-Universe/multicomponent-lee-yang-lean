import LeeYangLineDeriv
import Mathlib.Tactic.Ring
open BigOperators Finset
namespace LeeYangHeatAlgebra
open LeeYangLineDeriv
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_pderiv_comm (i j:ι)(p:Poly (ι:=ι)):
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p)=MvPolynomial.pderiv j (MvPolynomial.pderiv i p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [MvPolynomial.pderiv_C]
  | add p q hp hq=>simp [map_add,hp,hq]
  | mul_X p k hp=>
    simp only [MvPolynomial.pderiv_mul,map_add,MvPolynomial.pderiv_X]
    have h (a b:ι):MvPolynomial.pderiv a (Pi.single (M:=fun _:ι=>MvPolynomial ι ℝ) b 1 k)=0:=by
      by_cases e:b=k
      · subst b;simp [Pi.single_apply]
      · simp [Pi.single_apply,Ne.symm e]
    rw [h i j,h j i,hp]
    ring
theorem source_D_linear (v:ι→ℝ): D v = fun p:Poly (ι:=ι)=>∑ i,MvPolynomial.C (v i)*MvPolynomial.pderiv i p:=rfl
theorem source_D_smul (v:ι→ℝ)(c:ℝ)(p:Poly (ι:=ι)):
    D v (MvPolynomial.C c*p)=MvPolynomial.C c*D v p:=by
  rw [source_mul,source_C,zero_mul,zero_add]
theorem source_D_sum {α:Type} (s:Finset α)(v:ι→ℝ)(p:α→Poly (ι:=ι)):
    D v (∑a∈s,p a)=∑a∈s,D v (p a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [D]
  | @insert a s ha hs=>simp only [Finset.sum_insert ha,source_add,hs]
theorem source_D_neg (v:ι→ℝ)(p:Poly (ι:=ι)):D v (-p) = -(D v p):=by simp [D,Finset.sum_neg_distrib]
theorem source_D_sub (v:ι→ℝ)(p q:Poly (ι:=ι)):D v (p-q)=D v p-D v q:=by simp [sub_eq_add_neg,source_add,source_D_neg]
theorem source_D_comm(v w:ι→ℝ)(p:Poly (ι:=ι)):D v (D w p)=D w (D v p):=by
  unfold D
  simp_rw [map_sum,MvPolynomial.pderiv_C_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [source_pderiv_comm]
  ring
def L {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):Poly (ι:=ι):=
  (∑j,D (u j) (D (u j) p))-D v (D v p)
theorem source_comm_L {m:ℕ}(v w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    D w (L v u p)=L v u (D w p):=by
  unfold L
  rw [source_D_sub,source_D_sum]
  apply congrArg₂ (·-·)
  · apply Finset.sum_congr rfl
    intro j _
    rw [source_D_comm w (u j),source_D_comm w (u j)]
  · rw [source_D_comm w v,source_D_comm w v]
def E {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):Poly (ι:=ι):=
  ∑j∈range (q+1),MvPolynomial.C (s^j/(j.factorial:ℝ))*((L v u)^[j]) p
theorem source_D_iterate {m:ℕ}(v w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
    D w (((L v u)^[j]) p)=((L v u)^[j]) (D w p):=by
  induction j with
  | zero=>rfl
  | succ j ih=>simpa only [Function.iterate_succ_apply'] using (source_comm_L v w u (((L v u)^[j]) p)).trans (congrArg (L v u) ih)
theorem source_D_E {m:ℕ}(s:ℝ)(q:ℕ)(v w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    D w (E s q v u p)=E s q v u (D w p):=by
  unfold E
  rw [source_D_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [source_D_smul,source_D_iterate]
#print axioms source_pderiv_comm
#print axioms source_D_comm
#print axioms source_D_E
end
end LeeYangHeatAlgebra
