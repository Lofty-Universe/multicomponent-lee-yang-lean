import LeeYangRootsSign
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
open Polynomial Finset BigOperators
namespace LeeYangCriticalSign
noncomputable section
theorem source_deriv_root {n:ℕ}(ρ:Fin n→ℝ)(k:Fin n):
    (derivative (∏j:Fin n,(X-C (ρ j)))).eval (ρ k)=∏j∈univ.erase k,(ρ k-ρ j):=by
  rw [derivative_prod_finset]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,sub_zero,Polynomial.eval_one,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,mul_one]
  rw [Finset.sum_eq_single k]
  · intro j hj hne
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩)
    simp
  · simp
theorem source_root_sign {n:ℕ}(ρ:Fin n→ℝ)(h:StrictMono ρ)(k:Fin n):
    let z:=∏j∈univ.erase k,(ρ k-ρ j)
    z≠0∧z=(-1:ℝ)^(#{j∈univ|k<j})*|z|:=by
  classical
  dsimp
  have hn:∀j∈(univ.erase k:Finset (Fin n)),ρ k-ρ j≠0:=by
    intro j hj
    exact sub_ne_zero.mpr (fun he=>(Finset.mem_erase.mp hj).1 (h.injective he.symm))
  constructor
  · exact Finset.prod_ne_zero_iff.mpr hn
  · rw [Finset.abs_prod]
    have hsign(j:Fin n)(hj:j∈univ.erase k):ρ k-ρ j=(if k<j then -1 else 1)*|ρ k-ρ j|:=by
      by_cases hlt:k<j
      · rw [if_pos hlt,abs_of_neg (sub_neg.mpr (h hlt))];ring
      · have hgt:j<k:=lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hj).1
        rw [if_neg hlt,abs_of_pos (sub_pos.mpr (h hgt)),one_mul]
    calc
      (∏j∈univ.erase k,(ρ k-ρ j))=(∏j∈univ.erase k,(if k<j then (-1:ℝ) else 1)*|ρ k-ρ j|):=Finset.prod_congr rfl hsign
      _=(∏j∈univ.erase k,(if k<j then (-1:ℝ) else 1))*(∏j∈univ.erase k,|ρ k-ρ j|):=Finset.prod_mul_distrib
      _=(-1:ℝ)^(#{j∈univ|k<j})*(∏j∈univ.erase k,|ρ k-ρ j|):=by
        congr 1
        rw [←Finset.prod_filter]
        rw [Finset.prod_const]
        congr 1
        congr 1
        apply Finset.ext
        intro j
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
        exact ⟨fun h=>h.2,fun hj=>⟨ne_of_gt hj,hj⟩⟩
#print axioms source_deriv_root
#print axioms source_root_sign
end
end LeeYangCriticalSign
