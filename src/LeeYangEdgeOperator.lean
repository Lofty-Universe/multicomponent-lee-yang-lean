import LeeYangEdgeDirection
import LeeYangExpAlgebra
open BigOperators Finset
namespace LeeYangEdgeOperator
open LeeYangEdgeDirection LeeYangOperator LeeYangExpAlgebra LeeYangLineDeriv LeeYangGaussianSource
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
abbrev Other (a0:Fin n):= {t:Fin n×Bool // t≠(a0,false)}
def rest (a0:Fin n):Fin (Fintype.card (Other a0))≃Other a0:=(Fintype.equivFin (Other a0)).symm
def vdir (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V):Pos V n→ℝ:=direction A J (e,a0,false)
def udir (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V)(j:Fin (Fintype.card (Other a0))):Pos V n→ℝ:=direction A J (e,(rest a0 j).val)
def Ledge (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V):End (ι:=Pos V n):=Llin (vdir a0 A J e) (udir a0 A J e)
theorem source_edge_sum (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V):
    ∑t:Fin n×Bool,s a0 A (e,t)•(Dlin (direction A J (e,t)))^2=(A e.1 e.2/4)•Ledge a0 A J e:=by
  classical
  let f:=fun t:Fin n×Bool=>(Dlin (direction A J (e,t)))^2
  have he:∑t:Fin n×Bool,s a0 A (e,t)•f t=(A e.1 e.2/4)•(∑t:Fin n×Bool,if t=(a0,false) then -f t else f t):=by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hSp:special a0 (e,t)↔t=(a0,false):=by rcases t; simp [special,Prod.ext_iff]
    unfold s
    rw [if_congr hSp rfl rfl]
    split
    · simp only [neg_one_mul]; rw [neg_smul (A e.1 e.2/4) (f t),smul_neg]
    · simp
  rw [he]
  congr 1
  have hOther:∑j:Fin (Fintype.card (Other a0)),f ((rest a0 j).val)=∑t∈(Finset.univ.erase (a0,false)),f t:=by
    have h:∑j:Fin (Fintype.card (Other a0)),f ((rest a0 j).val)=∑j:Other a0,f j.val:=(rest a0).sum_comp (fun j:Other a0=>f j.val)
    rw [h]
    symm
    exact Finset.sum_subtype (Finset.univ.erase (a0,false)) (fun t=>by simp) f
  have hSplit:(∑t:Fin n×Bool,if t=(a0,false) then -f t else f t)=(∑t∈Finset.univ.erase (a0,false),f t)-f (a0,false):=by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (a0,false))]
    rw [if_pos rfl,sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [if_neg (Finset.mem_erase.mp ht).1]
  rw [hSplit,←hOther]
  rfl
theorem source_total (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ):
    ∑t:Idx V n,s a0 A t•(Dlin (direction A J t))^2=∑e:V×V,(A e.1 e.2/4)•Ledge a0 A J e:=by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun e _=>source_edge_sum a0 A J e)
theorem source_drop (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e:V×V):
    Drop2 ((A e.1 e.2/4)•Ledge a0 A J e):=by
  rw [←source_edge_sum]
  exact drop_sum _ _ (fun t _=>drop_smul _ (drop_Dsq _))
theorem source_comm (a0:Fin n)(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(e e':V×V):
    Commute ((A e.1 e.2/4)•Ledge a0 A J e) ((A e'.1 e'.2/4)•Ledge a0 A J e'):=by
  rw [←source_edge_sum,←source_edge_sum]
  apply Commute.sum_left
  intro t ht
  apply Commute.sum_right
  intro t' ht'
  exact (((LeeYangOperator.source_power_comm (direction A J (e,t)) (direction A J (e',t')) 2 2).smul_left _).smul_right _)
#print axioms source_edge_sum
#print axioms source_total
#print axioms source_drop
#print axioms source_comm
end
end LeeYangEdgeOperator

