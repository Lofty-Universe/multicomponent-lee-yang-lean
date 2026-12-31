import LeeYangSpinPoly
import LeeYangSpinCone
import LeeYangQuadraticSplit
import LeeYangTopLine
open Polynomial BigOperators Finset
namespace LeeYangSpinLines
open LeeYangSpinCone LeeYangSpinPoly LeeYangQuadraticSplit LeeYangLineDeriv LeeYangTopLine LeeYangEdgeDirection
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def A2(a0:Fin n)(i:V)(b:ℝ)(w:Pos V n→ℝ):ℝ:=b*∑a:Fin n,sign a0 a*(w (i,a))^2
def B2(a0:Fin n)(i:V)(b:ℝ)(x w:Pos V n→ℝ):ℝ:=2*b*∑a:Fin n,sign a0 a*x (i,a)*w (i,a)
def C2(a0:Fin n)(i:V)(b:ℝ)(x:Pos V n→ℝ):ℝ:=1+b*∑a:Fin n,sign a0 a*(x (i,a))^2
theorem source_line (a0:Fin n)(i:V)(b:ℝ)(x w:Pos V n→ℝ):
    line x w (LeeYangSpinPoly.factor a0 i b)=Polynomial.C (A2 a0 i b w)*Polynomial.X^2+Polynomial.C (B2 a0 i b x w)*Polynomial.X+Polynomial.C (C2 a0 i b x):=by
  apply Polynomial.funext
  intro t
  unfold LeeYangSpinPoly.factor Q A2 B2 C2
  simp only [map_add,map_one,map_mul,map_sum,map_pow,source_line_C,source_line_X,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_finset_sum]
  have he:(∑a:Fin n,sign a0 a*(x (i,a)+w (i,a)*t)^2)=
      (∑a:Fin n,sign a0 a*(w (i,a))^2)*t^2+2*(∑a:Fin n,sign a0 a*x (i,a)*w (i,a))*t+(∑a:Fin n,sign a0 a*(x (i,a))^2):=by
    simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [he]
  ring
theorem source_Aneg (a0:Fin n)(i:V)(b:ℝ)(hb:0<b)(w:Pos V n→ℝ)(hw:w∈K a0):
    A2 a0 i b w<0:=by
  have hS:0≤∑a∈Finset.univ.erase a0,(w (i,a))^2:=Finset.sum_nonneg (fun a ha=>sq_nonneg _)
  have h0:0<w (i,a0):=(Real.sqrt_nonneg _).trans_lt (hw i)
  have hQ:∑a∈Finset.univ.erase a0,(w (i,a))^2<(w (i,a0))^2:=by
    have hGap:=mul_pos (sub_pos.mpr (hw i)) (add_pos_of_pos_of_nonneg h0 (Real.sqrt_nonneg (∑a∈Finset.univ.erase a0,(w (i,a))^2)))
    nlinarith [Real.sq_sqrt hS]
  unfold A2
  apply mul_neg_of_pos_of_neg hb
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a0)]
  have h:∑a∈Finset.univ.erase a0,sign a0 a*(w (i,a))^2=∑a∈Finset.univ.erase a0,(w (i,a))^2:=by
    apply Finset.sum_congr rfl
    intro a ha
    simp [sign,(Finset.mem_erase.mp ha).1]
  rw [h]
  simp only [sign,if_pos rfl,if_true,neg_one_mul]
  linarith
theorem source_factor (a0:Fin n)(i:V)(b:ℝ)(hb:0<b)(x w:Pos V n→ℝ)(hw:w∈K a0):
    (line x w (LeeYangSpinPoly.factor a0 i b)).Splits∧(line x w (LeeYangSpinPoly.factor a0 i b)).natDegree=2:=by
  have h0:0<w (i,a0):=(Real.sqrt_nonneg _).trans_lt (hw i)
  let t:ℝ:=-(x (i,a0))/(w (i,a0))
  have ht:x (i,a0)+w (i,a0)*t=0:=by unfold t; field_simp [h0.ne'] <;> ring
  have hPos:0<(line x w (LeeYangSpinPoly.factor a0 i b)).eval t:=by
    unfold LeeYangSpinPoly.factor Q
    simp only [map_add,map_mul,map_sum,map_pow,map_one,source_line_C,source_line_X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_finset_sum]
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a0),ht]
    simp only [zero_pow (by decide:2≠0),mul_zero,add_zero]
    have hS:0≤∑a∈Finset.univ.erase a0,sign a0 a*(x (i,a)+w (i,a)*t)^2:=by
      apply Finset.sum_nonneg
      intro a ha
      simp [sign,(Finset.mem_erase.mp ha).1,sq_nonneg]
    have hNN:=mul_nonneg hb.le hS
    rw [Polynomial.eval_one]
    linarith
  rw [source_line]
  have h:=source_Aneg a0 i b hb w hw
  rw [source_line] at hPos
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] at hPos
  exact source_quadratic _ _ _ t h hPos
#print axioms source_line
#print axioms source_Aneg
#print axioms source_factor
end
end LeeYangSpinLines

