import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open BigOperators Finset
namespace LeeYangEdge
noncomputable section
/-- The source diagonal contraction C=J/A on an ordered edge. -/
def contract {n:ℕ}(A:ℝ)(J:Fin n→ℝ):Fin n→ℝ:=fun a=>J a/A
def transverse {n:ℕ}(C:Fin n→ℝ)(a:Fin n):ℝ:=Real.sqrt (1-C a^2)
def P {n:ℕ}(u:(Fin n→ℝ)×(Fin n→ℝ)):Fin n→ℝ:=u.1
def Q {n:ℕ}(C:Fin n→ℝ)(u:(Fin n→ℝ)×(Fin n→ℝ)):Fin n→ℝ:=fun a=>C a*u.1 a+transverse C a*u.2 a
def dot {n:ℕ}(u v:Fin n→ℝ):ℝ:=∑a,u a*v a
theorem source_contraction {n:ℕ}(A:ℝ)(J:Fin n→ℝ)(hA:0<A)(hJ:∀a,|J a|≤A):
    ∀a,|contract A J a|≤1:=by
  intro a
  unfold contract
  rw [abs_div,abs_of_pos hA]
  exact (div_le_one hA).mpr (hJ a)
theorem source_sq {n:ℕ}(C:Fin n→ℝ)(hC:∀a,|C a|≤1)(a:Fin n):
    C a^2+(transverse C a)^2=1:=by
  have h2:C a^2≤1:=by nlinarith [(abs_le.mp (hC a)).1,(abs_le.mp (hC a)).2,sq_nonneg (C a),sq_nonneg (|C a|),abs_mul_self (C a)]
  unfold transverse
  rw [Real.sq_sqrt (by linarith)]
  ring
theorem source_first {n:ℕ}(a0:Fin n)(C:Fin n→ℝ)(h0:C a0=1)(u:(Fin n→ℝ)×(Fin n→ℝ)):
    P u a0=u.1 a0∧Q C u a0=u.1 a0:=by simp [P,Q,transverse,h0]
theorem source_norm {n:ℕ}(C:Fin n→ℝ)(hC:∀a,|C a|≤1)(u:(Fin n→ℝ)×(Fin n→ℝ)):
    dot (Q C u) (Q C u)≤dot u.1 u.1+dot u.2 u.2:=by
  unfold dot
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h:=source_sq C hC a
  change (C a*u.1 a+transverse C a*u.2 a)*(C a*u.1 a+transverse C a*u.2 a)≤u.1 a*u.1 a+u.2 a*u.2 a
  have hEq:(C a*u.1 a+transverse C a*u.2 a)^2+(transverse C a*u.1 a-C a*u.2 a)^2=(C a^2+(transverse C a)^2)*(u.1 a^2+u.2 a^2):=by ring
  rw [h,one_mul] at hEq
  nlinarith [sq_nonneg (transverse C a*u.1 a-C a*u.2 a)]
theorem source_edge_covariance {n:ℕ}(C:Fin n→ℝ)(hC:∀a,|C a|≤1)(x y:Fin n→ℝ):
    dot (fun a=>x a+C a*y a) (fun a=>x a+C a*y a)+dot (fun a=>transverse C a*y a) (fun a=>transverse C a*y a)
    =dot x x+dot y y+2*∑a,C a*x a*y a:=by
  unfold dot
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h:=source_sq C hC a
  calc
    _=x a*x a+(C a^2+(transverse C a)^2)*(y a*y a)+2*(C a*x a*y a):=by ring
    _=_:=by rw [h,one_mul]
#print axioms source_contraction
#print axioms source_sq
#print axioms source_first
#print axioms source_norm
#print axioms source_edge_covariance
end
end LeeYangEdge
