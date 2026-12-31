import LeeYangSpinLines
open Polynomial BigOperators Finset
namespace LeeYangSpinAllLines
open LeeYangSpinCone LeeYangSpinPoly LeeYangSpinLines LeeYangLineDeriv LeeYangTopLine LeeYangEdgeDirection
noncomputable section
variable {V I:Type}[Fintype V][DecidableEq V][Fintype I]{n:ℕ}
def deg (b:I→ℝ):ℕ:=∑j:I,if b j=0 then 0 else 2
theorem source_factor_degree (a0:Fin n)(i:V)(b:ℝ):
    (LeeYangSpinPoly.factor a0 i b).totalDegree≤ (if b=0 then 0 else 2):=by
  by_cases hb:b=0
  · simp [LeeYangSpinPoly.factor,hb]
  · simp only [hb,if_false]
    unfold LeeYangSpinPoly.factor
    apply (MvPolynomial.totalDegree_add _ _).trans
    simp only [MvPolynomial.totalDegree_one,zero_le,max_eq_right]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C,zero_add]
    unfold Q
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a ha
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_C,zero_add];exact (MvPolynomial.totalDegree_pow _ _).trans (by simp))
theorem source_totalDegree (a0:Fin n)(site:I→V)(b:I→ℝ)(C0:ℝ):
    (P a0 site b C0).totalDegree≤deg b:=by
  unfold P deg
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum (fun j _=>source_factor_degree a0 (site j) (b j)))
theorem source_lines (a0:Fin n)(site:I→V)(b:I→ℝ)(hb:∀j,0≤b j)(C0:ℝ)(hC:0<C0)
    (x w:Pos V n→ℝ)(hw:w∈K a0):
    (line x w (P a0 site b C0)).Splits∧(line x w (P a0 site b C0)).natDegree=(P a0 site b C0).totalDegree∧
      (P a0 site b C0).totalDegree=deg b:=by
  let g:=fun j:I=>line x w (LeeYangSpinPoly.factor a0 (site j) (b j))
  have hg:∀j,(g j).Splits∧(g j).natDegree=(if b j=0 then 0 else 2)∧g j≠0:=by
    intro j
    by_cases h:b j=0
    · simp [g,LeeYangSpinPoly.factor,h,Polynomial.splits_one]
    · have H:=source_factor a0 (site j) (b j) (lt_of_le_of_ne (hb j) (Ne.symm h)) x w hw
      exact ⟨H.1,by simpa [h] using H.2,fun hZ=>by change line x w (LeeYangSpinPoly.factor a0 (site j) (b j))=0 at hZ; rw [hZ] at H; simp at H⟩
  have hLine:line x w (P a0 site b C0)=Polynomial.C C0*∏j:I,g j:=by unfold P g;simp [source_line_C]
  have hS:(line x w (P a0 site b C0)).Splits:=by
    rw [hLine]
    exact (Polynomial.splits_C C0).mul (Polynomial.splits_prod (fun j _=>(hg j).1))
  have hd:(line x w (P a0 site b C0)).natDegree=deg b:=by
    rw [hLine,natDegree_C_mul (ne_of_gt hC),natDegree_prod _ _ (fun j _=>(hg j).2.2)]
    exact Finset.sum_congr rfl (fun j _=>(hg j).2.1)
  have h1:(P a0 site b C0).totalDegree=deg b:=le_antisymm (source_totalDegree a0 site b C0) (hd ▸ source_line_degree x w (P a0 site b C0))
  exact ⟨hS,hd.trans h1.symm,h1⟩
#print axioms source_factor_degree
#print axioms source_totalDegree
#print axioms source_lines
end
end LeeYangSpinAllLines

