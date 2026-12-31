import LeeYangRootFactor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
open Filter Set Polynomial
open scoped Classical BigOperators Topology
namespace LeeYangRootLimit
noncomputable section
theorem source_eval_cont {d:ℕ}(t:ℝ):Continuous (fun r:Fin d→ℝ=>(LeeYangRootFactor.poly r).eval t):=by
 simp only [LeeYangRootFactor.source_eval]
 exact continuous_finset_prod _ (fun i _=>continuous_const.sub (continuous_apply i))
theorem source_cluster {α:Type}{d:ℕ}(l:Filter α)(r:α→Fin d→ℝ)(p:Polynomial ℝ)
 (hMono:∀ᶠx in l,Monotone (r x))
 (hEval:∀t:ℝ,Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).eval t) l (𝓝 (p.eval t)))
 (a:Fin d→ℝ)(ha:MapClusterPt a l r):
 Monotone a∧LeeYangRootFactor.poly a=p:=by
 have hm:Monotone a:=isClosed_monotone.mem_of_mapClusterPt ha hMono
 refine ⟨hm,?_⟩
 apply Polynomial.eq_of_infinite_eval_eq
 have he:∀t:ℝ,(LeeYangRootFactor.poly a).eval t=p.eval t:=by
   intro t
   have H:=ha.continuousAt_comp (source_eval_cont (d:=d) t).continuousAt
   exact eq_of_nhds_neBot (H.clusterPt.mono (hEval t))
 have hset:{t:ℝ|(LeeYangRootFactor.poly a).eval t=p.eval t}=Set.univ:=Set.eq_univ_of_forall he
 rw [hset]
 exact Set.infinite_univ
theorem source_limit {α:Type}{d:ℕ}(l:Filter α)[NeBot l](r:α→Fin d→ℝ)(p:Polynomial ℝ)(M:ℝ)
 (hBound:∀ᶠx in l,∀i,|r x i|≤M)
 (hMono:∀ᶠx in l,Monotone (r x))
 (hEval:∀t:ℝ,Tendsto (fun x=>(LeeYangRootFactor.poly (r x)).eval t) l (𝓝 (p.eval t))):
 ∃a:Fin d→ℝ,Monotone a∧LeeYangRootFactor.poly a=p∧Tendsto r l (𝓝 a):=by
 let B:Set (Fin d→ℝ):=Icc (fun _=>-M) (fun _=>M)
 have hB:IsCompact B:=isCompact_Icc
 have hb:∀ᶠx in l,r x∈B:=hBound.mono fun x hx=>⟨fun i=>(abs_le.mp (hx i)).1,fun i=>(abs_le.mp (hx i)).2⟩
 obtain ⟨a,ha,hAC⟩:=hB.exists_mapClusterPt_of_frequently hb.frequently
 obtain ⟨hm,hp⟩:=source_cluster l r p hMono hEval a hAC
 refine ⟨a,hm,hp,hB.tendsto_nhds_of_unique_mapClusterPt hb ?_⟩
 intro b hb hbc
 obtain ⟨hmb,hpb⟩:=source_cluster l r p hMono hEval b hbc
 exact LeeYangRootFactor.source_inj b a hmb hm (hpb.trans hp.symm)
#print axioms source_limit
end
end LeeYangRootLimit


