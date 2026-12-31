import LeeYangEndSigns
import LeeYangRolleStrict
open Polynomial Filter Set Finset LeeYangRootFactor
open scoped Classical Topology
namespace LeeYangCriticalCross
noncomputable section
theorem source_between (p:Polynomial ℝ)(l u:ℝ)(hlu:l<u)(a:ℝ)(ha:a≠0)
 (hl:0<a*p.eval l)(hu:0<(-a)*p.eval u):
 ∃t:ℝ,l<t∧t<u∧p.eval t=0:=by
 let f:=fun t=>a*p.eval t
 have hCont:Continuous f:=continuous_const.mul p.continuous
 have hL:0<f l:=hl
 have hU:f u<0:=by dsimp [f]; linarith [hu]
 obtain ⟨t,ht,hz⟩:=intermediate_value_Icc' hlu.le hCont.continuousOn (show (0:ℝ)∈Icc (f u) (f l) from ⟨hU.le,hL.le⟩)
 have hlt:l<t:=lt_of_le_of_ne ht.1 (by intro h; rw [←h] at hz; linarith)
 have htu:t<u:=lt_of_le_of_ne ht.2 (by intro h; rw [h] at hz; linarith)
 exact ⟨t,hlt,htu,(mul_eq_zero.mp hz).resolve_left ha⟩
theorem source_cross {d:ℕ}(p:Polynomial ℝ)(hp:p.Monic)(hd:p.natDegree=d+1)(r:Fin d→ℝ)
 (hr:StrictMono r)(hSign:∀i,0<(-1:ℝ)^(d-i.val)*p.eval (r i)):
 ∃z:Fin (d+1)→ℝ,StrictMono z∧poly z=p:=by
 have hlEvent:=LeeYangEndSigns.source_left p hp (d+1) hd
 have huEvent:=LeeYangEndSigns.source_right p hp (d+1) hd
 let M:ℝ:=1+∑i:Fin d,|r i|
 have hM:∀i:Fin d,|r i|<M:=by
   intro i
   dsimp [M]
   have h:=Finset.single_le_sum (f:=fun j:Fin d=>|r j|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
   linarith
 have hMp:0<M:=by dsimp [M]; positivity
 obtain ⟨l,hl,hlM⟩:= (hlEvent.and (eventually_lt_atBot (-M))).exists
 obtain ⟨u,hu,huM⟩:= (huEvent.and (eventually_gt_atTop M)).exists
 have hL:∀i:Fin d,l<r i:=by intro i; linarith [neg_abs_le (r i),hM i]
 have hU:∀i:Fin d,r i<u:=by intro i; linarith [le_abs_self (r i),hM i]
 let a:Fin (d+1)→ℝ:=fun i=>if h:0 < i.val then r ⟨i.val-1,by omega⟩ else l
 let b:Fin (d+1)→ℝ:=fun i=>if h:i.val < d then r ⟨i.val,h⟩ else u
 have hab:∀i,a i<b i:=by
   intro i
   dsimp [a,b]
   split <;> split
   · rename_i h₁ h₂
     apply hr
     change i.val-1 < i.val
     omega
   · exact hU _
   · exact hL _
   · linarith
 have haSign:∀i:Fin (d+1),0<(-1:ℝ)^(d+1-i.val)*p.eval (a i):=by
   intro i
   unfold a
   split
   · rename_i h
     have hEq:d+1-i.val=d-(i.val-1):=by omega
     rw [hEq]
     exact hSign ⟨i.val-1,by omega⟩
   · rename_i h
     have hEq:i.val=0:=by omega
     simpa [hEq] using hl
 have hbSign:∀i:Fin (d+1),0<(-(-1:ℝ)^(d+1-i.val))*p.eval (b i):=by
   intro i
   have hExp:d+1-i.val=(d-i.val)+1:=by omega
   rw [hExp,pow_succ]
   have heq:-((-1:ℝ)^(d-i.val)*(-1))=(-1:ℝ)^(d-i.val):=by ring
   rw [heq]
   unfold b
   split
   · exact hSign ⟨i.val,by assumption⟩
   · rename_i h
     have hEq:d-i.val=0:=by omega
     simpa [hEq] using hu
 have hExist:∀i:Fin (d+1),∃t:ℝ,a i<t∧t<b i∧p.eval t=0:=fun i=>source_between p _ _ (hab i) _ (pow_ne_zero _ (by norm_num)) (haSign i) (hbSign i)
 choose z hz using hExist
 have hmono:StrictMono z:=by
   intro i j hij
   have hle:b i≤a j:=by
     unfold b a
     have hi:i.val < d:=by omega
     have hj:0 < j.val:=by omega
     rw [dif_pos hi,dif_pos hj]
     exact hr.monotone (by change i.val≤j.val-1;omega)
   exact (hz i).2.1.trans (hle.trans_lt (hz j).1)
 exact ⟨z,hmono,LeeYangRolleStrict.source_factor_of_roots p hp hd z hmono.injective (fun i=>(hz i).2.2)⟩
theorem source_simple {d:ℕ}(p:Polynomial ℝ)(hp:p.Monic)(hd:p.natDegree=d+1)(r:Fin d→ℝ)
 (hr:StrictMono r)(hSign:∀i,0<(-1:ℝ)^(d-i.val)*p.eval (r i)):p.Splits∧p.roots.Nodup:=by
 obtain ⟨z,hz,hEq⟩:=source_cross p hp hd r hr hSign
 rw [←hEq]
 refine ⟨Polynomial.splits_iff_card_roots.mpr ?_,?_⟩
 · rw [LeeYangRootFactor.source_roots,LeeYangRootFactor.source_degree]
   simp
 · rw [LeeYangRootFactor.source_roots]
   exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hz.injective)
#print axioms source_simple
end
end LeeYangCriticalCross

