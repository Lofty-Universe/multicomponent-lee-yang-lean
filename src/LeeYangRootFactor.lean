import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
open Polynomial Finset
open scoped BigOperators Classical
namespace LeeYangRootFactor
noncomputable section
def poly {d:ℕ}(r:Fin d→ℝ):Polynomial ℝ:=∏ i : Fin d, (X-C (r i))
theorem source_roots {d:ℕ}(r:Fin d→ℝ):(poly r).roots=↑(List.ofFn r):=by
 unfold poly
 rw [←List.prod_ofFn]
 change (((↑(List.ofFn ((fun a:ℝ=>X-C a) ∘ r)):Multiset (Polynomial ℝ))).prod).roots=_
 rw [←List.map_ofFn]
 simpa only [Multiset.map_coe] using roots_multiset_prod_X_sub_C (↑(List.ofFn r):Multiset ℝ)
theorem source_inj {d:ℕ}(r s:Fin d→ℝ)(hr:Monotone r)(hs:Monotone s)(h:poly r=poly s):r=s:=by
 have he:=congrArg Polynomial.roots h
 rw [source_roots,source_roots] at he
 have hp:List.Perm (List.ofFn r) (List.ofFn s):=Multiset.coe_eq_coe.mp he
 exact List.ofFn_injective (hp.eq_of_sortedLE hr.sortedLE_ofFn hs.sortedLE_ofFn)
theorem source_factor (p:Polynomial ℝ)(hm:p.Monic)(hS:p.Splits)(d:ℕ)(hd:p.natDegree=d):
 ∃r:Fin d→ℝ,Monotone r∧poly r=p:=by
 let L:=p.roots.sort (·≤·)
 have hlen:L.length=d:=by rw [Multiset.length_sort,←hS.natDegree_eq_card_roots,hd]
 let r:Fin d→ℝ:=fun i=>L.get ⟨i.val,by rw [hlen];exact i.isLt⟩
 have hList:List.ofFn r=L:=by
   apply List.ext_getElem
   · simpa using hlen.symm
   · intro i hi hj
     simp [r]
 have hr:Monotone r:=List.sortedLE_ofFn_iff.mp (by rw [hList];exact (Multiset.pairwise_sort _ _).sortedLE)
 refine ⟨r,hr,?_⟩
 unfold poly
 rw [←List.prod_ofFn]
 change (List.ofFn ((fun a:ℝ=>X-C a) ∘ r)).prod=p
 rw [←List.map_ofFn,hList]
 rw [hS.eq_prod_roots_of_monic hm]
 change ((↑(L.map (fun a=>X-C a)):Multiset (Polynomial ℝ))).prod=_
 rw [←Multiset.map_coe]
 congr 2
 exact Multiset.sort_eq _ _
theorem source_monic {d:ℕ}(r:Fin d→ℝ):(poly r).Monic:=by unfold poly;exact monic_prod_X_sub_C r _
theorem source_degree {d:ℕ}(r:Fin d→ℝ):(poly r).natDegree=d:=by
 unfold poly
 rw [natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero _)]
 simp
theorem source_eval {d:ℕ}(r:Fin d→ℝ)(t:ℝ):(poly r).eval t=∏ i : Fin d, (t-r i):=by simp [poly,eval_prod]
#print axioms source_factor
#print axioms source_inj
#print axioms source_eval
end
end LeeYangRootFactor


