import LeeYangRootLimit
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Group.Continuity
open Filter Set Polynomial Finset
open scoped Classical BigOperators Topology NNReal
namespace LeeYangRootCoeff
noncomputable section
theorem source_bound {α:Type}{d:ℕ}(l:Filter α)(r:α→Fin d→ℝ)(p:Polynomial ℝ)
 (hCoeff:∀k:ℕ,k<d→Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).coeff k) l (𝓝 (p.coeff k))):
 ∃M:ℝ,∀ᶠ x in l,∀i,|r x i|≤M:=by
 let M:ℝ≥0:=(Finset.range d).sup (fun k=>‖p.coeff k‖₊)+1
 have hK:∀ᶠx in l,∀k∈Finset.range d,‖(LeeYangRootFactor.poly (r x)).coeff k‖₊≤M:=by
   apply (eventually_all_finset _).mpr
   intro k hk
   have hs:‖p.coeff k‖₊≤(Finset.range d).sup (fun k=>‖p.coeff k‖₊):=Finset.le_sup (f:=fun k=>‖p.coeff k‖₊) hk
   have ht:‖p.coeff k‖₊<M:=hs.trans_lt (by dsimp [M];exact lt_add_of_pos_right _ (by norm_num))
   exact (hCoeff k (Finset.mem_range.mp hk)).nnnorm.eventually_le_const ht
 refine ⟨(M:ℝ)+1,?_⟩
 filter_upwards [hK] with x hx i
 let q:=LeeYangRootFactor.poly (r x)
 have hq:q.Monic:=LeeYangRootFactor.source_monic _
 have hd:q.natDegree=d:=LeeYangRootFactor.source_degree _
 have hRoot:q.IsRoot (r x i):=by
   change q.eval (r x i)=0
   rw [LeeYangRootFactor.source_eval]
   exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
 have hR:=hRoot.norm_lt_cauchyBound hq.ne_zero
 have hC:q.cauchyBound≤M+1:=by
   unfold Polynomial.cauchyBound
   rw [hq.leadingCoeff,nnnorm_one,div_one,hd]
   exact add_le_add_left (Finset.sup_le fun k hk=>hx k hk) _
 have hR':(‖r x i‖₊:ℝ)≤((M+1:ℝ≥0):ℝ):=by exact_mod_cast hR.le.trans hC
 simpa [Real.norm_eq_abs] using hR'
theorem source_eval_limit {α:Type}{d:ℕ}(l:Filter α)(r:α→Fin d→ℝ)(p:Polynomial ℝ)(hd:p.natDegree≤d)
 (hCoeff:∀k:ℕ,k≤d→Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).coeff k) l (𝓝 (p.coeff k))):
 ∀t:ℝ,Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).eval t) l (𝓝 (p.eval t)):=by
 intro t
 have H:=tendsto_finset_sum (Finset.range (d+1)) (fun k hk=>(hCoeff k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).mul (tendsto_const_nhds (x:=t^k)))
 have he:∀x,(LeeYangRootFactor.poly (r x)).eval t=∑k∈Finset.range (d+1),(LeeYangRootFactor.poly (r x)).coeff k*t^k:=by
   intro x
   rw [Polynomial.eval_eq_sum_range' (n:=d+1) (by rw [LeeYangRootFactor.source_degree];omega)]
 rw [←Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)] at H
 exact H.congr fun x=>(he x).symm
theorem source_limit {α:Type}{d:ℕ}(l:Filter α)[NeBot l](r:α→Fin d→ℝ)(p:Polynomial ℝ)(hd:p.natDegree≤d)
 (hMono:∀ᶠx in l,Monotone (r x))
 (hCoeff:∀k:ℕ,k≤d→Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).coeff k) l (𝓝 (p.coeff k))):
 ∃a:Fin d→ℝ,Monotone a∧LeeYangRootFactor.poly a=p∧Tendsto r l (𝓝 a):=by
 obtain ⟨M,hM⟩:=source_bound l r p (fun k hk=>hCoeff k hk.le)
 exact LeeYangRootLimit.source_limit l r p M hM hMono (source_eval_limit l r p hd hCoeff)
#print axioms source_bound
#print axioms source_limit
end
end LeeYangRootCoeff


