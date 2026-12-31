import LeeYangRootFactor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open Polynomial Finset LeeYangRootFactor
open scoped Classical BigOperators
namespace LeeYangInterlaceSign
noncomputable section
theorem source_cut {n:ℕ}(r:Fin n→ℝ)(z:ℝ)(k:ℕ)(hk:k≤n)
 (hL:∀ i:Fin n, i.val < k → r i ≤ z)(hR:∀ i:Fin n, k ≤ i.val → z ≤ r i):
 0≤(-1:ℝ)^(n-k)*(poly r).eval z:=by
 let f:ℕ→ℝ:=fun j=>if h:j<n then z-r ⟨j,h⟩ else 0
 have he:(poly r).eval z=∏j∈range n,f j:=by
   rw [source_eval,Finset.prod_range]
   apply Finset.prod_congr rfl;intro i _;simp [f,i.isLt]
 have hsplit:∏j∈range n,f j=(∏j∈range k,f j)*(∏j∈range (n-k),f (k+j)):=by
   simpa only [Nat.add_sub_of_le hk] using (Finset.prod_range_add f k (n-k))
 have hl:0≤∏j∈range k,f j:=Finset.prod_nonneg (by
   intro j hj
   have hj':j<k:=Finset.mem_range.mp hj
   have H:j<n:=lt_of_lt_of_le hj' hk
   simp only [f,dif_pos H]
   exact sub_nonneg.mpr (hL ⟨j,H⟩ hj'))
 have hR':0≤∏j∈range (n-k),-f (k+j):=Finset.prod_nonneg (by
   intro j hj
   have hj':j<n-k:=Finset.mem_range.mp hj
   have H:k+j<n:=by omega
   simp only [f,dif_pos H,neg_nonneg]
   exact sub_nonpos.mpr (hR ⟨k+j,H⟩ (show k≤k+j by omega)))
 have hneg:∏j∈range (n-k),-f (k+j)=(-1:ℝ)^(n-k)*(∏j∈range (n-k),f (k+j)):=by rw [Finset.prod_neg,Finset.card_range]
 rw [hneg] at hR'
 rw [he,hsplit]
 nlinarith [mul_nonneg hl hR']
theorem source_interlace_sign {d:ℕ}(r:Fin (d+1)→ℝ)(hr:Monotone r)(s:Fin d→ℝ)
 (hI:∀i,r i.castSucc≤s i∧s i≤r i.succ)(i:Fin d):
 0≤(-1:ℝ)^(d-i.val)*(poly r).eval (s i):=by
 have H:=source_cut r (s i) (i.val+1) (by omega)
   (fun j hj=>(hr (show j ≤ i.castSucc by change j.val ≤ i.val; omega)).trans (hI i).1)
   (fun j hj=>(hI i).2.trans (hr (show i.succ ≤ j by change i.val+1≤j.val; exact hj)))
 simpa only [show d+1-(i.val+1)=d-i.val by omega] using H
#print axioms source_interlace_sign
end
end LeeYangInterlaceSign


