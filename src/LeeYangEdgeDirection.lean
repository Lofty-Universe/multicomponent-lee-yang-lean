import LeeYangGaussianSource
import LeeYangOperator
open BigOperators Finset
open scoped Classical
namespace LeeYangEdgeDirection
open LeeYangEdge LeeYangGaussianSource LeeYangOperator LeeYangLineDeriv
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
abbrev Pos(V:Type)(n:ℕ):=V×Fin n
def direction (A:V→V→ℝ)(J:V→V→Fin n→ℝ)(t:Idx V n)(x:Pos V n):ℝ:=
  if x.2=t.2.1 then
    if t.2.2 then (if x.1=t.1.2 then transverse (contract (A t.1.1 t.1.2) (J t.1.1 t.1.2)) x.2 else 0)
    else (if x.1=t.1.1 then 1 else 0)+(if x.1=t.1.2 then contract (A t.1.1 t.1.2) (J t.1.1 t.1.2) x.2 else 0)
  else 0
def special (a0:Fin n)(t:Idx V n):Prop:=t.2.1=a0∧t.2.2=false
def c (a0:Fin n)(A:V→V→ℝ)(t:Idx V n):ℂ:=
  (if special a0 t then Complex.I else 1)*(Real.sqrt (A t.1.1 t.1.2/2):ℂ)
def s (a0:Fin n)(A:V→V→ℝ)(t:Idx V n):ℝ:=
  (if special a0 t then -1 else 1)*(A t.1.1 t.1.2/4)
def Tinv (a0:Fin n)(x:Pos V n→ℝ)(k:Pos V n):ℂ:=(if k.2=a0 then Complex.I else 1)*(x k:ℂ)
theorem source_coeff (a0:Fin n)(A:V→V→ℝ)(hA:∀i j,0≤A i j)(t:Idx V n):
    c a0 A t^2/2=(s a0 A t:ℂ):=by
  unfold c s
  split <;> rename_i h
  · simp only [h,if_true,mul_pow,Complex.I_sq]
    rw [←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (hA _ _) (by norm_num))]
    push_cast
    ring
  · simp only [h,if_false,one_mul]
    rw [←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (hA _ _) (by norm_num))]
    push_cast
    ring
theorem source_Tinv (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hFirst:∀i j,J i j a0=A i j)
    (G:Idx V n→ℝ)(x:Pos V n):
    Tinv a0 (fun k=>field A J G k.1 k.2) x=∑t:Idx V n,c a0 A t*(G t:ℂ)*(direction A J t x:ℂ):=by
  rcases x with ⟨k,a⟩
  unfold Tinv field
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_add]
  simp_rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single a]
  · simp only [Fintype.sum_bool]
    unfold c direction special
    simp only [Prod.fst,Prod.snd,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,and_true,and_false,Complex.ofReal_add]
    by_cases ha:a=a0
    · subst a
      simp only [if_true]
      by_cases hA:A i j=0
      · simp [hA]
      · have hTr:transverse (contract (A i j) (J i j)) a0=0:=by simp [transverse,contract,hFirst,hA]
        simp only [hTr,mul_zero,add_zero]
        split <;> split <;> simp_all <;> ring
    · simp only [ha,if_false,one_mul]
      split <;> split <;> simp_all <;> ring
  · intro b hb hba
    simp [direction,show a≠b from Ne.symm hba]
  · simp
#print axioms source_coeff
#print axioms source_Tinv
end
end LeeYangEdgeDirection

