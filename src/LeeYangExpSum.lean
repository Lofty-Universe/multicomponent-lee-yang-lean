import LeeYangExpAdd
import LeeYangGaussianExpSeq
open Finset BigOperators
namespace LeeYangExpSum
open LeeYangLineDeriv LeeYangOperator LeeYangExpAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]

theorem source_scale (q:ℕ)(a:ℝ)(T:End (ι:=ι)):
 expFin q 1 (a•T)=expFin q a T:=by
 unfold expFin
 apply Finset.sum_congr rfl
 intro j _
 rw [smul_pow,smul_smul]
 simp only [one_pow]
 congr 1
 ring

def opSeq(q:ℕ):∀n,(Fin n→End (ι:=ι))→Poly (ι:=ι)→Poly (ι:=ι)
  | 0, _, p => p
  | n+1, T, p =>opSeq q n (fun j=>T j.succ) (expFin q 1 (T 0) p)

theorem source_opSeq {n:ℕ}(q:ℕ)(T:Fin n→End (ι:=ι))
    (hT:∀j,Drop2 (T j))(hC:∀i j,Commute (T i) (T j))
    (p:Poly (ι:=ι))(hp:p.totalDegree<2*(q+1)):
    opSeq q n T p=expFin q 1 (∑j:Fin n,T j) p:=by
  classical
  induction n generalizing p with
  | zero=>
    simp only [opSeq,Finset.univ_eq_empty,Finset.sum_empty]
    unfold expFin
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,one_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      simp [zero_pow hj0]
    · simp
  | succ n ih=>
    let S:=∑j:Fin n,T j.succ
    have hS:Drop2 S:=drop_sum _ _ (fun j _=>hT j.succ)
    have hSC:Commute S (T 0):=by
      apply Commute.sum_left
      intro j _
      exact hC j.succ 0
    rw [opSeq,ih (fun j=>T j.succ) (fun j=>hT j.succ) (fun i j=>hC i.succ j.succ)
        _ ((exp_degree q _ (hT 0) p).trans_lt hp)]
    rw [Fin.sum_univ_succ]
    change expFin q 1 S (expFin q 1 (T 0) p)=expFin q 1 (T 0+S) p
    rw [add_comm (T 0) S]
    exact (LeeYangExpAdd.source_add q 1 S (T 0) hSC hS (hT 0) p hp).symm

theorem source_seq_op {n:ℕ}(q:ℕ)(s:Fin n→ℝ)(v:Fin n→ι→ℝ)(p:Poly (ι:=ι)):
    LeeYangGaussianExpSeq.seq q n s v p=opSeq q n (fun j=>s j•(Dlin (v j))^2) p:=by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>
    rw [LeeYangGaussianExpSeq.seq,opSeq,source_scale]
    exact ih _ _ _

theorem source_seq {n:ℕ}(q:ℕ)(s:Fin n→ℝ)(v:Fin n→ι→ℝ)(p:Poly (ι:=ι))
    (hp:p.totalDegree<2*(q+1)):
    LeeYangGaussianExpSeq.seq q n s v p=expFin q 1 (∑j:Fin n,s j•(Dlin (v j))^2) p:=by
  rw [source_seq_op]
  exact source_opSeq q _ (fun j=>drop_smul _ (drop_Dsq _))
    (fun i j=>((source_power_comm (v i) (v j) 2 2).smul_left _).smul_right _) p hp

#print axioms source_scale
#print axioms source_opSeq
#print axioms source_seq_op
#print axioms source_seq
end
end LeeYangExpSum
