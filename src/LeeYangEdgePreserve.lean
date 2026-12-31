import LeeYangEdgeBall
import LeeYangPerturb
import LeeYangBoundaryPreserve
import LeeYangHeatOriginal
import LeeYangOperator
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatTop LeeYangHeatTruncation LeeYangTopLine LeeYangPerturb LeeYangSpinCone LeeYangSpinConeGeometry LeeYangEdgeBall LeeYangEdgeDirection LeeYangEdgeOperator LeeYangOperator LeeYangGaussianWeight Polynomial Finset
open scoped Classical BigOperators
namespace LeeYangEdgePreserve
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
theorem source_scale {ι:Type}[Fintype ι][DecidableEq ι](q:ℕ)(a:ℝ)(T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι)):
 expFin q 1 (a•T)=expFin q a T:=by
 unfold expFin
 apply Finset.sum_congr rfl
 intro j _
 rw [smul_pow,smul_smul]
 simp only [one_pow]
 congr 1
 ring
theorem source_E_edge (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V)(q:ℕ)(p:Poly (ι:=Pos V n)):
 expFin q 1 ((A e.1 e.2/4)•Ledge a0 A J e) p=E (A e.1 e.2/4) q (vdir a0 A J e) (udir a0 A J e) p:=by
 rw [source_scale]
 exact source_E_eq _ _ _ _ _
theorem source_edge (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V)(q:ℕ)(p:Poly (ι:=Pos V n))
 (hA:0≤A e.1 e.2)(hJ:∀a,|J e.1 e.2 a|≤A e.1 e.2)(hFirst:J e.1 e.2 a0=A e.1 e.2)
 (hcut:p.totalDegree<2*(q+1))
 (hTop:∀w∈K a0,MvPolynomial.eval w (top p)≠0)
 (hSplit:∀x w,w∈K a0→(line x w p).Splits):
 (∀x w,w∈K a0→(line x w (expFin q 1 ((A e.1 e.2/4)•Ledge a0 A J e) p)).Splits)∧
 (expFin q 1 ((A e.1 e.2/4)•Ledge a0 A J e) p).totalDegree=p.totalDegree∧
 top (expFin q 1 ((A e.1 e.2/4)•Ledge a0 A J e) p)=top p:=by
 rw [source_E_edge]
 by_cases hzero:A e.1 e.2=0
 · rw [hzero,zero_div,source_E_at_zero]
   exact ⟨hSplit,rfl,rfl⟩
 by_cases hp:0 < p.totalDegree
 · let v:=vdir a0 A J e
   let u:=udir a0 A J e
   let w0:=axis (V:=V) a0
   let s:=A e.1 e.2/4
   have hApos:0 < A e.1 e.2:=lt_of_le_of_ne hA (Ne.symm hzero)
   have hs:0 < s:=by dsimp [s];positivity
   have hw0:w0∈K a0:=source_axis a0
   have hBall:∀b:Fin (Fintype.card (Other a0))→ℝ,normSq b≤1→v+(fun k=>∑j,b j*u j k)∈closure (K a0):=fun b hb=>source_edge_ball a0 A J e hApos hJ hFirst b hb
   have hPerturb:∀ε:ℝ,0 < ε→∀b:Fin (Fintype.card (Other a0))→ℝ,normSq b≤1→LeeYangPerturb.direction v w0 ε+(fun k=>∑j,b j*u j k)∈K a0:=
     fun ε he=>source_ball (K a0) (source_cone a0) (source_open a0) v w0 u hw0 hBall ε he
   have hV:∀ε:ℝ,0 < ε→LeeYangPerturb.direction v w0 ε∈K a0:=by
     intro ε he
     have h:=hPerturb ε he (fun _=>0) (by simp [normSq,LeeYangEdge.dot])
     have hZ:(fun k:Pos V n=>∑j,(0:ℝ)*u j k)=0:=by funext k;simp
     rw [hZ,add_zero] at h
     exact h
   have hH:∀ε:ℝ,0 < ε→∀x w,w∈K a0→(line x w (E s q (LeeYangPerturb.direction v w0 ε) u p)).Splits:=by
     intro ε he x w hw
     have H:=LeeYangHeatOriginal.source_heat (K a0) (source_cone a0) (LeeYangPerturb.direction v w0 ε) (hV ε he) u (hPerturb ε he) p hTop (fun x=>hSplit x _ (hV ε he)) s hs x w hw
     rw [source_E_extend s (p.totalDegree/2) q _ u p (by omega) (by omega)] at H
     exact H.1
   have hS:∀x w,w∈K a0→(line x w (E s q v u p)).Splits:=by
     intro x w hw
     exact (LeeYangBoundaryPreserve.source_preserve s q v w0 x w u p (hTop w hw) (fun ε he=>hH ε he x w hw)).1
   have hTN:top p≠0:=by intro h;have H:=hTop w0 hw0;rw [h,map_zero] at H;exact H rfl
   exact ⟨hS,source_E_top s q v u p hp hTN⟩
 · rw [source_E_small _ _ _ _ _ (by omega)]
   exact ⟨hSplit,rfl,rfl⟩
#print axioms source_edge
end
end LeeYangEdgePreserve
