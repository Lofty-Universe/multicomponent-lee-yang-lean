import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Ring
open BigOperators Finset Polynomial
namespace LeeYangRootsSign
noncomputable section
theorem source_positive_product {d:ℕ}(lam:Fin d→ℝ)(h:∀i,0<lam i):
    (∏i:Fin d,(X+C (lam i))).eval 0=∏i,lam i:=by simp [Polynomial.eval_prod]
theorem source_log_derivative {d:ℕ}(lam:Fin d→ℝ)(h:∀i,0<lam i):
    (derivative (∏i:Fin d,(X+C (lam i)))).eval 0/(∏i:Fin d,(X+C (lam i))).eval 0=∑i:Fin d,(lam i)⁻¹:=by
  rw [derivative_prod_finset,source_positive_product lam h]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.derivative_add,Polynomial.derivative_X,Polynomial.derivative_C,add_zero,Polynomial.eval_one,one_mul,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add]
  simp only [mul_one, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp:(∏j∈univ.erase i,lam j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>(h j).ne')
  rw [←Finset.mul_prod_erase _ _ hi]
  field_simp
theorem source_positive_derivative {d:ℕ}(hd:0<d)(lam:Fin d→ℝ)(h:∀i,0<lam i):
    0<(derivative (∏i:Fin d,(X+C (lam i)))).eval 0:=by
  have hp:0<(∏i:Fin d,(X+C (lam i))).eval 0:=by rw [source_positive_product lam h];exact Finset.prod_pos (fun i _=>h i)
  have hs:0<∑i:Fin d,(lam i)⁻¹:=Finset.sum_pos (fun i _=>inv_pos.mpr (h i)) ⟨⟨0,hd⟩,mem_univ _⟩
  have he:=source_log_derivative lam h
  have H:0<(derivative (∏i:Fin d,(X+C (lam i)))).eval 0/(∏i:Fin d,(X+C (lam i))).eval 0:=he ▸ hs
  exact (div_pos_iff_of_pos_right hp).mp H
#print axioms source_log_derivative
#print axioms source_positive_derivative
end
end LeeYangRootsSign
