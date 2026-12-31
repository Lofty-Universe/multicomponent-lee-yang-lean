import LeeYangCriticalFinish
import LeeYangCriticalInitial
import LeeYangChangeDirection
import LeeYangHeatFlow
import LeeYangRolleSplit
import LeeYangGaussianWeight
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatSmooth LeeYangSpatialEval LeeYangTopLine LeeYangCriticalPoly LeeYangRootFactor LeeYangChangeDirection LeeYangHeatTruncation LeeYangHeatTop LeeYangGaussianWeight Polynomial Set
open scoped Classical BigOperators
namespace LeeYangHeatInduction
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
def PosGate (K:Set (ι→ℝ))(v:ι→ℝ){m:ℕ}(u:Fin m→ι→ℝ):Prop:=
 ∀(p:Poly (ι:=ι))(q d:ℕ)(x:ι→ℝ)(ρ:Param m→Fin d→ℝ),
 p.totalDegree=d+1→ p.totalDegree<2*(q+1)→
 (∀b:Fin m→ℝ,normSq b≤1→v+(fun i=>∑j,b j*u j i)∈K)→
 (∀s:ℝ,0 < s→∀z w,w∈K→
   (line z w (D v (E s q v u p)))≠0∧(line z w (D v (E s q v u p))).roots.Nodup)→
 ContinuousOn ρ {a|0≤a.1}→
 (∀i,ContDiffOn ℝ ⊤ (fun a=>ρ a i) {a|0 < a.1})→
 (∀a:Param m,0≤a.1→∀i,Ft q x v u p a.1 a.2 (ρ a i)=0)→
 (∀a:Param m,0 < a.1→∀i,(-1:ℝ)^(d-i.val)*(-Ftt q x v u p a.1 a.2 (ρ a i))=|Ftt q x v u p a.1 a.2 (ρ a i)| ∧ 0 < |Ftt q x v u p a.1 a.2 (ρ a i)|)→
 (∀y:Fin m→ℝ,∀i:Fin d,0≤(-1:ℝ)^(d-i.val)*F q x v u p 0 y (ρ (0,y) i))→
 ∀a:Param m,0 < a.1→∀i,0 < (-1:ℝ)^(d-i.val)*F q x v u p a.1 a.2 (ρ a i)
theorem source_E_smul {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(a:ℝ)(p:Poly (ι:=ι)):
 E s q v u (MvPolynomial.C a*p)=MvPolynomial.C a*E s q v u p:=by
 have hi:∀j:ℕ,((L v u)^[j]) (MvPolynomial.C a*p)=MvPolynomial.C a*((L v u)^[j]) p:=by
   intro j
   induction j with
   | zero=>rfl
   | succ j ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,LeeYangHeatFlow.source_L_smul]
 unfold E
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 rw [hi]
 ring
theorem source_base {m:ℕ}(p:Poly (ι:=ι))(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(K:Set (ι→ℝ))(hK:Cone K)(hv:v∈K)
 (hTop:∀w∈K,MvPolynomial.eval w (top p)≠0)(hSplit:∀x,(line x v p).Splits)(hSmall:p.totalDegree<2):
 ∀s:ℝ,0 < s→∀x w,w∈K→(line x w (E s q v u p)).Splits∧(line x w (E s q v u p)).roots.Nodup∧(line x w (E s q v u p)).natDegree=p.totalDegree:=by
 intro s hs
 rw [source_E_small s q v u p hSmall]
 apply (source_change K hK p v hv hTop hSplit).2
 intro x
 apply Multiset.nodup_iff_count_le_one.mpr
 intro a
 exact (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans ((source_line_degree x v p).trans (by omega)))
theorem source_conditional {m:ℕ}(K:Set (ι→ℝ))(hK:Cone K)(v:ι→ℝ)(hv:v∈K)(u:Fin m→ι→ℝ)
 (hBall:∀b:Fin m→ℝ,normSq b≤1→v+(fun i=>∑j,b j*u j i)∈K)(hGate:PosGate K v u):
 ∀(p:Poly (ι:=ι))(q:ℕ),p.totalDegree<2*(q+1)→
 (∀w∈K,MvPolynomial.eval w (top p)≠0)→ (∀x,(line x v p).Splits)→
 ∀s:ℝ,0 < s→∀x w,w∈K→(line x w (E s q v u p)).Splits∧(line x w (E s q v u p)).roots.Nodup∧(line x w (E s q v u p)).natDegree=p.totalDegree:=by
 let P:=fun n:ℕ=>∀(p:Poly (ι:=ι))(q:ℕ),p.totalDegree=n→p.totalDegree<2*(q+1)→
   (∀w∈K,MvPolynomial.eval w (top p)≠0)→ (∀x,(line x v p).Splits)→
   ∀s:ℝ,0 < s→∀x w,w∈K→(line x w (E s q v u p)).Splits∧(line x w (E s q v u p)).roots.Nodup∧(line x w (E s q v u p)).natDegree=p.totalDegree
 have hP:∀n,P n:=by
   intro n
   induction n using Nat.strong_induction_on with
   | h n ih=>
     intro p q hn hcut hTop hSplit
     by_cases hSmall:p.totalDegree<2
     · exact source_base p q v u K hK hv hTop hSplit hSmall
     let c:=MvPolynomial.eval v (top p)
     have hc:c≠0:=hTop v hv
     let pp:=normalize p v
     have hpDegree:pp.totalDegree=n:=(source_normalize_degree p v hc).trans hn
     have hpTop:top pp=MvPolynomial.C c⁻¹*top p:=source_normalize_top p v hc
     have hpNorm:MvPolynomial.eval v (top pp)=1:=by rw [hpTop,map_mul,MvPolynomial.eval_C];exact inv_mul_cancel₀ hc
     have hpNZ:∀w∈K,MvPolynomial.eval w (top pp)≠0:=by
       intro w hw
       rw [hpTop,map_mul,MvPolynomial.eval_C]
       exact mul_ne_zero (inv_ne_zero hc) (hTop w hw)
     have hpSplit:∀x,(line x v pp).Splits:=fun x=>by rw [source_normalize_line];exact (hSplit x).C_mul _
     have hpCut:pp.totalDegree<2*(q+1):=by omega
     have hpPos:0 < pp.totalDegree:=by omega
     have hTD:= (source_change K hK pp v hv hpNZ hpSplit).1 hpPos
     have hTDne:D v (top pp)≠0:=by intro hz;have h:=hTD v hv;rw [hz,map_zero] at h;exact h rfl
     obtain ⟨hd,ht⟩:=source_D_top v pp hpPos hTDne
     have hDerTop:∀w∈K,MvPolynomial.eval w (top (D v pp))≠0:=by rw [ht];exact hTD
     have hDerSplit:∀x,(line x v (D v pp)).Splits:=fun x=>by rw [←source_derivative];exact LeeYangRolleSplit.source_split_derivative _ (hpSplit x)
     have hDerD:(D v pp).totalDegree=n-1:=by omega
     have hDerIH:=ih (n-1) (by omega) (D v pp) q hDerD (by omega) hDerTop hDerSplit
     have hDer:∀s:ℝ,0 < s→∀x w,w∈K→(line x w (D v (E s q v u pp))).Splits∧(line x w (D v (E s q v u pp))).roots.Nodup∧(line x w (D v (E s q v u pp))).natDegree=(D v pp).totalDegree:=by
       intro s hs x w hw
       rw [source_D_E]
       exact hDerIH s hs x w hw
     have hDerSimple:∀s:ℝ,0 < s→∀x w,w∈K→(line x w (D v (E s q v u pp)))≠0∧(line x w (D v (E s q v u pp))).roots.Nodup:=by
       intro s hs x w hw
       obtain ⟨_,hsim,hdeg⟩:=hDer s hs x w hw
       exact ⟨fun e=>by rw [e,natDegree_zero] at hdeg;omega,hsim⟩
     have hAlong:∀s:ℝ,0 < s→∀x,(line x v (E s q v u pp)).Splits∧(line x v (E s q v u pp)).roots.Nodup:=by
       intro s hs x
       let d:=n-1
       have hpD:pp.totalDegree=d+1:=by dsimp [d];omega
       have hS:∀a:Param m,0≤a.1→(LeeYangCriticalPoly.raw q x v u pp a).Splits:=by
         intro a ha
         rcases ha.eq_or_lt with hzero|hpos
         · unfold LeeYangCriticalPoly.raw
           rw [←hzero,source_E_at_zero]
           exact hDerSplit _
         · exact (hDer a.1 hpos (point x v u a.2 0) v hv).1
       have hN:∀a:Param m,0 < a.1→(LeeYangCriticalPoly.raw q x v u pp a).roots.Nodup:=fun a ha=>(hDer a.1 ha (point x v u a.2 0) v hv).2.1
       obtain ⟨ρ,hρ,hCont,hSmooth,hRoot,hSign⟩:=LeeYangCriticalFamily.source_actual q x v u pp d hpD hpNorm hS hN
       have hInitial:=LeeYangCriticalInitial.source_initial q x v u pp d hpD hpNorm hpSplit ρ hρ
       have hPos:=hGate pp q d x ρ hpD hpCut hBall hDerSimple hCont hSmooth hRoot hSign hInitial
       let a:Param m:=(s,0)
       have hf:=LeeYangCriticalFinish.source_finish q x v u pp d hpD hpNorm a (ρ a) (hρ a hs.le).1 (hρ a hs.le).2 (hN a hs) (hPos a hs)
       have hpt:point x v u a.2 0=x:=by funext i;simp [a,point]
       rw [hpt] at hf
       exact hf
     intro s hs x w hw
     have htopP:top pp≠0:=by intro hz;rw [hz,map_zero] at hpNorm;norm_num at hpNorm
     obtain ⟨hEp,hEt⟩:=source_E_top s q v u pp hpPos htopP
     have hTopE:∀w∈K,MvPolynomial.eval w (top (E s q v u pp))≠0:=by rw [hEt];exact hpNZ
     obtain ⟨hSp,hNo,hDeg⟩:=(source_change K hK (E s q v u pp) v hv hTopE (fun x=>(hAlong s hs x).1)).2 (fun x=>(hAlong s hs x).2) x w hw
     have hEq:line x w (E s q v u pp)=C c⁻¹*line x w (E s q v u p):=by
       change line x w (E s q v u (MvPolynomial.C c⁻¹*p))=C c⁻¹*line x w (E s q v u p)
       rw [source_E_smul,map_mul,source_line_C]
     rw [hEq,roots_C_mul _ (inv_ne_zero hc)] at hNo
     rw [hEq,natDegree_C_mul (inv_ne_zero hc)] at hDeg
     have hnz:(line x w (E s q v u p))≠0:=by intro he;rw [he,natDegree_zero] at hDeg;omega
     have hS':(line x w (E s q v u p)).Splits:=by
       apply Polynomial.splits_iff_card_roots.mpr
       have h:=hSp.natDegree_eq_card_roots
       rw [hEq,natDegree_C_mul (inv_ne_zero hc),roots_C_mul _ (inv_ne_zero hc)] at h
       exact h.symm
     exact ⟨hS',hNo,hDeg.trans (hEp.trans (hpDegree.trans hn.symm))⟩
 intro p q hcut hTop hSplit
 exact hP p.totalDegree p q rfl hcut hTop hSplit
theorem source_cut {m:ℕ}(K:Set (ι→ℝ))(hK:Cone K)(v:ι→ℝ)(hv:v∈K)(u:Fin m→ι→ℝ)
 (hBall:∀b:Fin m→ℝ,normSq b≤1→v+(fun i=>∑j,b j*u j i)∈K)(hGate:PosGate K v u)
 (p:Poly (ι:=ι))(hTop:∀w∈K,MvPolynomial.eval w (top p)≠0)(hSplit:∀x,(line x v p).Splits):
 ∀s:ℝ,0 < s→∀x w,w∈K→(line x w (E s (p.totalDegree/2) v u p)).Splits∧(line x w (E s (p.totalDegree/2) v u p)).roots.Nodup∧(line x w (E s (p.totalDegree/2) v u p)).natDegree=p.totalDegree:=
 source_conditional K hK v hv u hBall hGate p (p.totalDegree/2) (by omega) hTop hSplit
#print axioms source_conditional
#print axioms source_cut
end
end LeeYangHeatInduction

