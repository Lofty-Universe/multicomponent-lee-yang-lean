import LeeYangSpinConeGeometry
import LeeYangEdgeOperator
import LeeYangGaussianWeight
open LeeYangSpinCone LeeYangSpinConeGeometry LeeYangEdgeDirection LeeYangEdgeOperator LeeYangEdge LeeYangGaussianWeight Finset Set
open scoped Classical BigOperators
namespace LeeYangEdgeBall
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def extend (a0:Fin n)(b:Fin (Fintype.card (Other a0))→ℝ)(t:Fin n×Bool):ℝ:=
 if h:t≠(a0,false) then b ((rest a0).symm ⟨t,h⟩) else 1
theorem source_extend_first (a0:Fin n)(b:Fin (Fintype.card (Other a0))→ℝ):
 extend a0 b (a0,false)=1:=by simp [extend]
theorem source_extend_other (a0:Fin n)(b:Fin (Fintype.card (Other a0))→ℝ)(j:Fin (Fintype.card (Other a0))):
 extend a0 b (rest a0 j).val=b j:=by simp [extend,(rest a0 j).property]
theorem source_extend_sum (a0:Fin n)(b:Fin (Fintype.card (Other a0))→ℝ)(f:Fin n×Bool→ℝ):
 (∑j,b j*f (rest a0 j).val)+f (a0,false)=∑t,extend a0 b t*f t:=by
 rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (a0,false)),source_extend_first,one_mul]
 congr 1
 have he:(∑j,b j*f (rest a0 j).val)=∑j:Other a0,b ((rest a0).symm j)*f j.val:=by
   rw [←(rest a0).sum_comp (fun j:Other a0=>b ((rest a0).symm j)*f j.val)]
   simp
 rw [he]
 calc
   _=∑j:Other a0,extend a0 b j.val*f j.val:=by
     apply Finset.sum_congr rfl
     intro j _
     rw [extend,dif_pos j.property]
   _=_:=(Finset.sum_subtype (Finset.univ.erase (a0,false)) (fun t=>by simp) (fun t=>extend a0 b t*f t)).symm
theorem source_extend_sq (a0:Fin n)(b:Fin (Fintype.card (Other a0))→ℝ):
 (∑a∈Finset.univ.erase a0,((extend a0 b (a,false))^2+(extend a0 b (a,true))^2))≤normSq b:=by
 let g:=extend a0 b
 have he:=source_extend_sum a0 b g
 have htot:(∑t:Fin n×Bool,(g t)^2)=normSq b+1:=by
   simp only [g,source_extend_first,source_extend_other] at he
   simpa only [normSq,LeeYangEdge.dot,pow_two,g] using he.symm
 have hsum:(∑t:Fin n×Bool,(g t)^2)=(∑a:Fin n,((g (a,false))^2+(g (a,true))^2)):=by rw [Fintype.sum_prod_type];simp [Fintype.sum_bool,add_comm]
 rw [hsum,←Finset.sum_erase_add _ _ (Finset.mem_univ a0)] at htot
 have h0:g (a0,false)=1:=source_extend_first a0 b
 rw [h0,one_pow] at htot
 change (∑a∈Finset.univ.erase a0,((g (a,false))^2+(g (a,true))^2))≤normSq b
 linarith [sq_nonneg (g (a0,true))]
theorem source_dir_eq (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V)(b:Fin (Fintype.card (Other a0))→ℝ)(i:V)(a:Fin n):
 (vdir a0 A J e+(fun k=>∑j,b j*udir a0 A J e j k)) (i,a)=
 (if i=e.1 then extend a0 b (a,false) else 0)+(if i=e.2 then Q (contract (A e.1 e.2) (J e.1 e.2)) ((fun α=>extend a0 b (α,false)),(fun α=>extend a0 b (α,true))) a else 0):=by
 dsimp [vdir,udir]
 rw [add_comm,source_extend_sum a0 b (fun t=>direction A J (e,t) (i,a))]
 rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
 · rw [Fintype.sum_bool]
   simp only [direction,if_true,Q]
   split_ifs <;> first | contradiction | ring
 · intro α hα hne
   rw [Fintype.sum_bool]
   simp [direction,Ne.symm hne]
 · simp
theorem source_closed_add (a0:Fin n)(x y:Pos V n→ℝ)
 (hx:∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2)≤x (i,a0))
 (hy:∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(y (i,a))^2)≤y (i,a0)):
 ∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,((x+y) (i,a))^2)≤(x+y) (i,a0):=by
 intro i
 rw [←LeeYangSpinConeGeometry.source_norm,LeeYangSpinConeGeometry.source_add]
 exact (norm_add_le _ _).trans (add_le_add (by rw [LeeYangSpinConeGeometry.source_norm];exact hx i) (by rw [LeeYangSpinConeGeometry.source_norm];exact hy i))
theorem source_edge_ball (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V)
 (hA:0 < A e.1 e.2)(hJ:∀a,|J e.1 e.2 a|≤A e.1 e.2)(hFirst:J e.1 e.2 a0=A e.1 e.2)
 (b:Fin (Fintype.card (Other a0))→ℝ)(hb:normSq b≤1):
 vdir a0 A J e+(fun k=>∑j,b j*udir a0 A J e j k)∈closure (K a0):=by
 let g:=extend a0 b
 let C:=contract (A e.1 e.2) (J e.1 e.2)
 let x:Pos V n→ℝ:=fun k=>if k.1=e.1 then g (k.2,false) else 0
 let y:Pos V n→ℝ:=fun k=>if k.1=e.2 then Q C ((fun α=>g (α,false)),(fun α=>g (α,true))) k.2 else 0
 have hp:∀a,|C a|≤1:=source_contraction _ _ hA hJ
 have hC0:C a0=1:=by simp [C,contract,hFirst,hA.ne']
 have hP0:g (a0,false)=1:=source_extend_first a0 b
 have hQ0:Q C ((fun α=>g (α,false)),(fun α=>g (α,true))) a0=1:=by rw [(source_first a0 C hC0 _).2];exact hP0
 have hmass: (∑a∈Finset.univ.erase a0,((g (a,false))^2+(g (a,true))^2))≤1:=(source_extend_sq a0 b).trans hb
 have hP:∑a∈Finset.univ.erase a0,(g (a,false))^2≤1:=by
   apply le_trans _ hmass
   exact Finset.sum_le_sum (fun a _=>le_add_of_nonneg_right (sq_nonneg _))
 have hQ:∑a∈Finset.univ.erase a0,(Q C ((fun α=>g (α,false)),(fun α=>g (α,true))) a)^2≤1:=by
   apply le_trans _ hmass
   apply Finset.sum_le_sum
   intro a _
   have h:=source_sq C hp a
   unfold Q
   have he:(C a*g (a,false)+transverse C a*g (a,true))^2+
       (transverse C a*g (a,false)-C a*g (a,true))^2=(C a^2+(transverse C a)^2)*((g (a,false))^2+(g (a,true))^2):=by ring
   rw [h,one_mul] at he
   nlinarith [sq_nonneg (transverse C a*g (a,false)-C a*g (a,true))]
 have hx:∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2)≤x (i,a0):=by
   intro i
   by_cases hi:i=e.1
   · simp only [x,hi,if_true,hP0]
     exact Real.sqrt_le_one.mpr hP
   · simp [x,hi]
 have hy:∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(y (i,a))^2)≤y (i,a0):=by
   intro i
   by_cases hi:i=e.2
   · simp only [y,hi,if_true,hQ0]
     exact Real.sqrt_le_one.mpr hQ
   · simp [y,hi]
 have he:vdir a0 A J e+(fun k=>∑j,b j*udir a0 A J e j k)=x+y:=by
   funext k
   rcases k with ⟨i,a⟩
   exact source_dir_eq a0 A J e b i a
 rw [he]
 exact source_closed_mem a0 _ (source_closed_add a0 x y hx hy)
#print axioms source_edge_ball
end
end LeeYangEdgeBall
