import LeeYangEdgeDirection
import LeeYangComplexLine
open BigOperators Finset
namespace LeeYangSpinPoly
open LeeYangEdgeDirection LeeYangGaussianSource LeeYangLineDeriv LeeYangComplexLine
noncomputable section
variable {V I:Type}[Fintype V][DecidableEq V][Fintype I]{n:ℕ}

def sign (a0 a:Fin n):ℝ := if a=a0 then -1 else 1
def Q (a0:Fin n)(i:V):Poly (ι:=Pos V n):=
  ∑a:Fin n,MvPolynomial.C (sign a0 a)*(MvPolynomial.X (i,a))^2
def factor (a0:Fin n)(i:V)(b:ℝ):Poly (ι:=Pos V n):=
  1+MvPolynomial.C b*Q a0 i
def P (a0:Fin n)(site:I→V)(b:I→ℝ)(C0:ℝ):Poly (ι:=Pos V n):=
  MvPolynomial.C C0*∏j:I,factor a0 (site j) (b j)
def q (i:V)(z:Pos V n→ℂ):ℂ:=∑a:Fin n,(z (i,a))^2
def f (site:I→V)(b:I→ℝ)(C0:ℝ)(z:Pos V n→ℂ):ℂ:=
  (C0:ℂ)*∏j:I,(1+(b j:ℂ)*q (site j) z)
def T (a0:Fin n)(z:Pos V n→ℂ)(i:Pos V n):ℂ:=
  (if i.2=a0 then -Complex.I else 1)*z i

theorem source_q_eval (a0:Fin n)(i:V)(z:Pos V n→ℂ):
    evalC z (Q a0 i)=q i (T a0 z):=by
  unfold Q q
  simp only [map_sum,map_mul,map_pow,source_eval_C,source_eval_X]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:a=a0
  · simp [sign,T,ha,mul_pow,Complex.I_sq]
  · simp [sign,T,ha]
theorem source_eval (a0:Fin n)(site:I→V)(b:I→ℝ)(C0:ℝ)(z:Pos V n→ℂ):
    evalC z (P a0 site b C0)=f site b C0 (T a0 z):=by
  unfold P f factor
  simp only [map_mul,map_prod,map_add,map_one,source_eval_C,source_q_eval]
theorem source_shift (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(G:Idx V n→ℝ)(z:Pos V n→ℂ):
    T a0 (fun i=>z i+Tinv a0 (fun k=>field A J G k.1 k.2) i)=
      (fun i=>T a0 z i+(field A J G i.1 i.2:ℂ)):=by
  funext i
  unfold T Tinv
  by_cases hi : i.2=a0
  · simp only [hi,if_true,mul_add,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  · simp [hi]
#print axioms source_eval
#print axioms source_shift
end
end LeeYangSpinPoly
