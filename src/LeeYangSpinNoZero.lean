import LeeYangActualOperator
import LeeYangEdgePreserve
import LeeYangSpinTop
import LeeYangSpinDomain
open Polynomial Finset MeasureTheory
open scoped Classical BigOperators
namespace LeeYangSpinNoZero
open LeeYangLineDeriv LeeYangTopLine LeeYangComplexLine LeeYangSpinPoly LeeYangSpinCone LeeYangSpinDomain LeeYangEdgeDirection LeeYangEdgeOperator LeeYangOperator LeeYangExpSum LeeYangEdgePreserve LeeYangActualOperator LeeYangGaussianSource LeeYangGaussianMGF
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {V I:Type}[Fintype V][DecidableEq V][Fintype I]{n:ℕ}

theorem source_seq (q:ℕ)(a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)
 (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)(hFirst:∀i j,J i j a0=A i j)
 (N:ℕ)(e:Fin N→V×V)(p:Poly (ι:=Pos V n))
 (hcut:p.totalDegree<2*(q+1))(hTop:∀w∈K a0,MvPolynomial.eval w (top p)≠0)
 (hSplit:∀x w,w∈K a0→(line x w p).Splits):
 let p':=opSeq q N (fun j=>(A (e j).1 (e j).2/4)•Ledge a0 A J (e j)) p
 (∀x w,w∈K a0→(line x w p').Splits)∧p'.totalDegree=p.totalDegree∧top p'=top p:=by
 induction N generalizing p with
 | zero=>exact ⟨hSplit,rfl,rfl⟩
 | succ N ih=>
   let p1:=expFin q 1 ((A (e 0).1 (e 0).2/4)•Ledge a0 A J (e 0)) p
   have hp1:(∀x w,w∈K a0→(line x w p1).Splits)∧p1.totalDegree=p.totalDegree∧top p1=top p:=
     source_edge a0 A J (e 0) q p (hA _ _) (hJ _ _) (hFirst _ _) hcut hTop hSplit
   obtain ⟨hS,hD,hT⟩:=ih (fun j:Fin N=>e j.succ) p1 (by rw [hp1.2.1];exact hcut)
     (fun w hw=>by rw [hp1.2.2];exact hTop w hw) hp1.1
   exact ⟨hS,hD.trans hp1.2.1,hT.trans hp1.2.2⟩

theorem source_line_map {ι:Type}[Fintype ι][DecidableEq ι](x w:ι→ℝ)(p:Poly (ι:=ι)):
 lineC (fun i=>(x i:ℂ)) w p=(line x w p).map Complex.ofRealHom:=by
 induction p using MvPolynomial.induction_on with
 | C a=>simp [LeeYangComplexLine.source_C,LeeYangLineDeriv.source_line_C]
 | add p q hp hq=>rw [map_add,map_add,Polynomial.map_add,hp,hq]
 | mul_X p i hp=>rw [map_mul,map_mul,Polynomial.map_mul,hp,LeeYangComplexLine.source_X,LeeYangLineDeriv.source_line_X];simp

theorem source_eval_nonzero {ι:Type}[Fintype ι][DecidableEq ι](x w:ι→ℝ)(p:Poly (ι:=ι))
 (hS:(line x w p).Splits)(hTop:MvPolynomial.eval w (top p)≠0):
 evalC (fun i=>(x i:ℂ)+Complex.I*(w i:ℂ)) p≠0:=by
 rw [←LeeYangComplexLine.source_eval (fun i=>(x i:ℂ)) w p Complex.I,source_line_map]
 let P:=line x w p
 have hp:P≠0:=by
   intro hZ
   have h:=source_top_coeff x w p
   change P.coeff p.totalDegree = _ at h
   rw [hZ,coeff_zero] at h
   exact hTop h.symm
 have hpMap:P.map Complex.ofRealHom≠0:=(Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
 intro h
 have hRoot:Complex.I∈(P.map Complex.ofRealHom).roots:=
   (Polynomial.mem_roots hpMap).mpr h
 rw [hS.roots_map_of_injective Complex.ofReal_injective,Multiset.mem_map] at hRoot
 obtain ⟨r,_,hr⟩:=hRoot
 have hIm:=congrArg Complex.im hr
 simp at hIm

theorem source_nozero (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)
 (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)(hFirst:∀i j,J i j a0=A i j)
 (site:I→V)(b:I→ℝ)(hb:∀j,0≤b j)(C0:ℝ)(hC:0<C0)(h:Pos V n→ℂ)(hh:h∈LeeYangSpinDomain.D a0):
    (∫G:Idx V n→ℝ,f site b C0 (fun i=>h i+(field A J G i.1 i.2:ℂ)) ∂standard)≠0:=by
  let p:=P a0 site b C0
  let q:=p.totalDegree/2
  let e:Fin (Fintype.card (V×V))≃V×V:=(Fintype.equivFin (V×V)).symm
  have hTop:∀w∈K a0,MvPolynomial.eval w (top p)≠0:=LeeYangSpinTop.source_top a0 site b hb C0 hC
  have hSplit:∀x w,w∈K a0→(line x w p).Splits:=fun x w hw=>(LeeYangSpinAllLines.source_lines a0 site b hb C0 hC x w hw).1
  have hcut:p.totalDegree<2*(q+1):=by omega
  let p':=edgeSeq q a0 A J e p
  have hSeq:(∀x w,w∈K a0→(line x w p').Splits)∧p'.totalDegree=p.totalDegree∧top p'=top p:=
    source_seq q a0 A J hA hJ hFirst _ e p hcut hTop hSplit
  obtain ⟨x,w,hw,hRep⟩:=LeeYangSpinDomain.source_rep a0 h hh
  rw [←hRep,LeeYangActualOperator.source_spin q a0 A J hA hFirst e site b C0 hcut]
  exact source_eval_nonzero x w p' (hSeq.1 x w hw) (by rw [hSeq.2.2];exact hTop w hw)

#print axioms source_seq
#print axioms source_eval_nonzero
#print axioms source_nozero
end
end LeeYangSpinNoZero
