import LeeYangLineDeriv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
open Polynomial Finset
open scoped Classical BigOperators
namespace LeeYangTopLine
noncomputable section
set_option maxHeartbeats 500000
open LeeYangLineDeriv
variable {ι:Type}[Fintype ι][DecidableEq ι]
def top(p:Poly (ι:=ι)):Poly (ι:=ι):=MvPolynomial.homogeneousComponent p.totalDegree p
theorem source_linear_degree (a b:ℝ): (C a+C b*X:Polynomial ℝ).natDegree≤1:=by
 exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
theorem source_linear_coeff (a b:ℝ):(C a+C b*X:Polynomial ℝ).coeff 1=b:=by simp [coeff_add,coeff_C_mul]
theorem source_prod_coeff {I:Type}(s:Finset I)(f:I→Polynomial ℝ)(n:I→ℕ)(h:∀i∈s,(f i).natDegree≤n i):
 (∏i∈s,f i).coeff (∑i∈s,n i)=∏i∈s,(f i).coeff (n i):=by
 classical
 induction s using Finset.induction_on with
 |empty=>simp
 |@insert i s hi ih=>
   have hs:∀j∈s,(f j).natDegree≤n j:=fun j hj=>h j (Finset.mem_insert_of_mem hj)
   rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,←ih hs]
   exact coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self _ _)) ((natDegree_prod_le _ _).trans (Finset.sum_le_sum hs))
theorem source_monomial_line (x v:ι→ℝ)(a:ι→₀ℕ)(b:ℝ):
 line x v (MvPolynomial.monomial a b)=C b*∏i∈a.support,(C (x i)+C (v i)*X)^(a i):=by
 unfold line
 rw [MvPolynomial.eval₂Hom_monomial]
 rfl
theorem source_monomial_degree (x v:ι→ℝ)(a:ι→₀ℕ)(b:ℝ):
 (line x v (MvPolynomial.monomial a b)).natDegree≤a.degree:=by
 rw [source_monomial_line]
 refine (natDegree_mul_le.trans ?_)
 rw [natDegree_C,zero_add]
 exact (natDegree_prod_le _ _).trans (by unfold Finsupp.degree;apply Finset.sum_le_sum;intro i hi;simpa using natDegree_pow_le_of_le (a i) (source_linear_degree (x i) (v i)))
theorem source_monomial_coeff (x v:ι→ℝ)(a:ι→₀ℕ)(b:ℝ):
 (line x v (MvPolynomial.monomial a b)).coeff a.degree=MvPolynomial.eval v (MvPolynomial.monomial a b):=by
 rw [source_monomial_line,coeff_C_mul,MvPolynomial.eval_monomial]
 unfold Finsupp.degree
 change b*(∏ i∈a.support,(C (x i)+C (v i)*X)^(a i)).coeff (∑i∈a.support,a i)=b*(∏i∈a.support,v i^(a i))
 rw [source_prod_coeff]
 · congr 1
   apply Finset.prod_congr rfl
   intro i hi
   have h:=coeff_pow_of_natDegree_le (m:=a i) (source_linear_degree (x i) (v i))
   simpa only [mul_one,source_linear_coeff] using h
 · intro i hi
   exact natDegree_pow_le.trans (by have H:=source_linear_degree (x i) (v i);nlinarith)
theorem source_line_degree (x v:ι→ℝ)(p:Poly (ι:=ι)):
 (line x v p).natDegree≤p.totalDegree:=by
 conv_lhs => rw [p.as_sum,map_sum]
 apply natDegree_sum_le_of_forall_le
 intro a ha
 exact (source_monomial_degree x v a _).trans (MvPolynomial.le_totalDegree ha)
theorem source_top_coeff (x v:ι→ℝ)(p:Poly (ι:=ι)):
 (line x v p).coeff p.totalDegree=MvPolynomial.eval v (top p):=by
 unfold top
 have hSum:line x v p=∑a∈p.support,line x v (MvPolynomial.monomial a (p.coeff a)):=calc
   _=line x v (∑a∈p.support,MvPolynomial.monomial a (p.coeff a)):=congrArg (line x v) p.as_sum
   _=_:=map_sum _ _ _
 rw [hSum,Polynomial.finset_sum_coeff]
 rw [MvPolynomial.homogeneousComponent_apply,map_sum]
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro a ha
 by_cases h:a.degree=p.totalDegree
 · rw [if_pos h,←h,source_monomial_coeff]
 · rw [if_neg h]
   apply coeff_eq_zero_of_natDegree_lt
   exact (source_monomial_degree x v a _).trans_lt (lt_of_le_of_ne (MvPolynomial.le_totalDegree ha) h)
theorem source_degree_exact (x v:ι→ℝ)(p:Poly (ι:=ι))(h:MvPolynomial.eval v (top p)≠0):
 (line x v p).natDegree=p.totalDegree:=by
 apply le_antisymm (source_line_degree x v p)
 exact le_natDegree_of_ne_zero (by rwa [source_top_coeff])
#print axioms source_top_coeff
#print axioms source_degree_exact
end
end LeeYangTopLine


