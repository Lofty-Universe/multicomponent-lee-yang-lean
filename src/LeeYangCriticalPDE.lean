import LeeYangCriticalCoordinate
import LeeYangSlope
open BigOperators Finset
namespace LeeYangCriticalPDE
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangCriticalModel LeeYangCriticalCoordinate LeeYangHeatInterpolation LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
theorem source_PDE (q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(grad:ℝ→(Fin m→ℝ)→Fin m→ℝ)(r:ℝ)(y:Fin m→ℝ)
    (hSign:-sign*MvPolynomial.eval (rootPoint x v u ρ r y) (D v (D v (E r q v u p)))=
      |MvPolynomial.eval (rootPoint x v u ρ r y) (D v (D v (E r q v u p)))|)
    (hg:normSq (grad r y)<1)
    (hFtt:MvPolynomial.eval (rootPoint x v u ρ r y) (D v (D v (E r q v u p)))≠0):
    0<Mr q x v u p sign ρ r y-∑i,Myy q x v u p sign ρ grad i r y:=by
  let tt:=MvPolynomial.eval (rootPoint x v u ρ r y) (D v (D v (E r q v u p)))
  let a:=fun i:Fin m=>MvPolynomial.eval (rootPoint x v u ρ r y) (D (u i) (D (u i) (E r q v u p)))
  have he:Mr q x v u p sign ρ r y-∑i,Myy q x v u p sign ρ grad i r y=(1-normSq (grad r y))*|tt|:=by
    unfold Mr Myy L
    simp only [map_sub,map_sum]
    change sign*((∑i,a i)-tt)-∑i,sign*(a i-(grad r y i)^2*tt)=_
    rw [←Finset.mul_sum,LeeYangCriticalSecond.source_sum]
    calc
      sign*((∑i,a i)-tt)-sign*((∑i,a i)-normSq (grad r y)*tt)=(1-normSq (grad r y))*(-sign*tt):=by ring
      _=_:=by rw [hSign]
  rw [he]
  exact mul_pos (sub_pos.mpr hg) (abs_pos.mpr hFtt)
theorem source_shift_move {n:ℕ}(S r:ℝ)(y:Fin (n+1)→ℝ)(i:Fin (n+1))(z:Fin n→ℝ)(a:ℝ):
    shift S r y (i.insertNth a z)=move (shift S r y (i.insertNth 0 z)) i (sigma S r*a):=by
  funext k
  by_cases h:k=i
  · subst k
    simp [shift,move,Fin.insertNth_apply_same]
  · obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq h
    simp [shift,move,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]
theorem source_coord_gauss {n:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin (n+1)→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)
    (ρ:ℝ→(Fin (n+1)→ℝ)→ℝ)(grad:ℝ→(Fin (n+1)→ℝ)→Fin (n+1)→ℝ)
    (S r:ℝ)(y:Fin (n+1)→ℝ)(i:Fin (n+1))(z:Fin n→ℝ)(t:ℝ)
    (hρ:∀w a,HasDerivAt (fun b=>ρ r (move w i b)) (grad r (move w i a) i) a)
    (h0:∀w,MvPolynomial.eval (rootPoint x v u ρ r w) (D v (E r q v u p))=0):
    HasDerivAt (fun b=>My q x v u p sign ρ i r (shift S r y (i.insertNth b z)))
      (sigma S r*Myy q x v u p sign ρ grad i r (shift S r y (i.insertNth t z))) t:=by
  let w:=shift S r y (i.insertNth 0 z)
  have hh:=source_My_derivative q x v u p sign ρ grad r w i (sigma S r*t) (hρ w) (fun _=>h0 _)
  have ht:HasDerivAt (fun b:ℝ=>sigma S r*b) (sigma S r) t:=by
    simpa using (hasDerivAt_id t).const_mul (sigma S r)
  have hD:=hh.comp t ht
  have hEq:Myy q x v u p sign ρ grad i r (move w i (sigma S r*t))=Myy q x v u p sign ρ grad i r (shift S r y (i.insertNth t z)):=by rw [source_shift_move]
  rw [hEq,mul_comm] at hD
  exact hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b=>by change My q x v u p sign ρ i r (shift S r y (i.insertNth b z))=My q x v u p sign ρ i r (move w i (sigma S r*b));rw [source_shift_move])
#print axioms source_PDE
#print axioms source_shift_move
#print axioms source_coord_gauss
end
end LeeYangCriticalPDE
