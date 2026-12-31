import LeeYangHeatEval
import LeeYangTopLine
open BigOperators Finset MvPolynomial
namespace LeeYangHeatTop
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangDegree LeeYangHeatEval LeeYangTopLine
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_term_degree {m:ℕ}(s:ℝ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
    (MvPolynomial.C (s^j/(j.factorial:ℝ))*((L v u)^[j]) p).totalDegree≤p.totalDegree-2*j:=by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using source_iter_degree v u p j)
theorem source_E_degree_le {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    (E s q v u p).totalDegree≤p.totalDegree:=by
  unfold E
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (source_term_degree s v u p j).trans (Nat.sub_le _ _)
theorem source_E_hom {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(hp:0<p.totalDegree):
    homogeneousComponent p.totalDegree (E s q v u p)=top p:=by
  unfold E top
  rw [map_sum,Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    apply homogeneousComponent_eq_zero
    have hd:=source_term_degree s v u p j
    omega
  · simp
theorem source_E_top {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(hp:0<p.totalDegree)(ht:top p≠0):
    (E s q v u p).totalDegree=p.totalDegree∧top (E s q v u p)=top p:=by
  have h0:=source_E_hom s q v u p hp
  have hd:(E s q v u p).totalDegree=p.totalDegree:=by
    apply le_antisymm (source_E_degree_le s q v u p)
    by_contra! h
    rw [homogeneousComponent_eq_zero _ _ h] at h0
    exact ht h0.symm
  exact ⟨hd,by unfold top at ⊢;rw [hd];exact h0⟩
theorem source_pderiv_hom (i:ι)(p:Poly (ι:=ι))(d:ℕ)(hp:p.IsHomogeneous d)(hd:0<d):
    (MvPolynomial.pderiv i p).IsHomogeneous (d-1):=by
  intro a ha
  have hc:MvPolynomial.coeff a (MvPolynomial.pderiv i p)≠0:=ha
  rw [MvPolynomial.coeff_pderiv] at hc
  have hm:MvPolynomial.coeff (a+Finsupp.single i 1) p≠0:=left_ne_zero_of_mul hc
  have hs:=hp hm
  change Finsupp.weight (fun _:ι=>1) (a+Finsupp.single i 1)=d at hs
  rw [←Finsupp.degree_eq_weight_one,map_add,Finsupp.degree_single] at hs
  change Finsupp.weight (fun _:ι=>1) a=d-1
  rw [←Finsupp.degree_eq_weight_one]
  omega
theorem source_D_hom (v:ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hp:p.IsHomogeneous d)(hd:0<d):
    (D v p).IsHomogeneous (d-1):=by
  unfold D
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have hh:=source_pderiv_hom i p d hp hd
  exact hh.C_mul _
theorem source_lower_part (p:Poly (ι:=ι)):
    p-top p=∑j∈range p.totalDegree,homogeneousComponent j p:=by
  have h:=MvPolynomial.sum_homogeneousComponent p
  rw [Finset.sum_range_succ] at h
  calc
    p-top p=(∑j∈range p.totalDegree,homogeneousComponent j p)+top p-top p:=congrArg (fun z=>z-top p) h.symm
    _=_:=add_sub_cancel_right _ _
theorem source_D_top (v:ι→ℝ)(p:Poly (ι:=ι))(hd:0<p.totalDegree)(ht:D v (top p)≠0):
    (D v p).totalDegree=p.totalDegree-1∧top (D v p)=D v (top p):=by
  have hH:(D v (top p)).IsHomogeneous (p.totalDegree-1):=
    source_D_hom v (top p) p.totalDegree (homogeneousComponent_isHomogeneous _ _) hd
  have hsplit:p=top p+(p-top p):=by ring
  have hpart:(D v (p-top p)).totalDegree≤p.totalDegree-2:=by
    have h0:(p-top p).totalDegree≤p.totalDegree-1:=by
      rw [source_lower_part]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j hj
      exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans (by simp at hj;omega)
    exact (source_D_degree v _).trans (by omega)
  by_cases h1:p.totalDegree=1
  · have hzero:D v (p-top p)=0:=by
      apply source_D_zero
      rw [source_lower_part,h1]
      simp [homogeneousComponent_zero]
    have he:D v p=D v (top p):=by conv_lhs=>rw [hsplit,source_add,hzero,add_zero]
    rw [he]
    exact ⟨hH.totalDegree ht,by change homogeneousComponent (D v (top p)).totalDegree (D v (top p))=D v (top p);rw [hH.totalDegree ht,homogeneousComponent_eq_self hH]⟩
  · have hlt:(D v (p-top p)).totalDegree<(D v (top p)).totalDegree:=by rw [hH.totalDegree ht];omega
    have he:D v p=D v (top p)+D v (p-top p):=by conv_lhs=>rw [hsplit,source_add]
    have hdeg:(D v p).totalDegree=p.totalDegree-1:=by rw [he,totalDegree_add_eq_left_of_totalDegree_lt hlt,hH.totalDegree ht]
    refine ⟨hdeg,?_⟩
    change homogeneousComponent (D v p).totalDegree (D v p)=D v (top p)
    rw [hdeg,he,map_add,homogeneousComponent_eq_self hH,homogeneousComponent_eq_zero _ _ (show (D v (p-top p)).totalDegree<p.totalDegree-1 by omega),add_zero]
#print axioms source_E_top
#print axioms source_D_top
end
end LeeYangHeatTop
