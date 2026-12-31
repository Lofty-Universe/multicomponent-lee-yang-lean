import LeeYangHeatAlgebra
import Mathlib.Algebra.MvPolynomial.CommRing
open BigOperators Finset MvPolynomial
namespace LeeYangDegree
open LeeYangLineDeriv LeeYangHeatAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_pderiv_support (i:ι)(p:Poly (ι:=ι))(s:ι→₀ℕ)(hs:s∈(MvPolynomial.pderiv i p).support):
    (s.sum fun _ e=>e)+1≤p.totalDegree:=by
  have hc:(MvPolynomial.coeff s (MvPolynomial.pderiv i p))≠0:=MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hc
  have hmem:(s+Finsupp.single i 1)∈p.support:=MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have h:=MvPolynomial.le_totalDegree hmem
  simpa [Finsupp.sum_add_index',Finsupp.sum_single_index] using h
theorem source_pderiv_degree (i:ι)(p:Poly (ι:=ι)):(MvPolynomial.pderiv i p).totalDegree≤p.totalDegree-1:=by
  unfold MvPolynomial.totalDegree at ⊢
  apply Finset.sup_le
  intro s hs
  have h:=source_pderiv_support i p s hs
  exact Nat.le_sub_of_add_le h
theorem source_pderiv_zero (i:ι)(p:Poly (ι:=ι))(h:p.totalDegree=0):MvPolynomial.pderiv i p=0:=by
  ext s
  by_contra h0
  have hs:s∈(MvPolynomial.pderiv i p).support:=MvPolynomial.mem_support_iff.mpr (by simpa using h0)
  have he:=source_pderiv_support i p s hs
  omega
theorem source_D_degree (v:ι→ℝ)(p:Poly (ι:=ι)):(D v p).totalDegree≤p.totalDegree-1:=by
  unfold D
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  have h:=MvPolynomial.totalDegree_mul (MvPolynomial.C (v i)) (MvPolynomial.pderiv i p)
  simp only [MvPolynomial.totalDegree_C,zero_add] at h
  exact h.trans (source_pderiv_degree i p)
theorem source_D_zero (v:ι→ℝ)(p:Poly (ι:=ι))(h:p.totalDegree=0):D v p=0:=by
  unfold D
  simp [source_pderiv_zero _ _ h]
theorem source_L_degree {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    (L v u p).totalDegree≤p.totalDegree-2:=by
  unfold L
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    have h:=source_D_degree (u i) (D (u i) p)
    have h' := source_D_degree (u i) p
    omega
  · have h:=source_D_degree v (D v p)
    have h':= source_D_degree v p
    omega
theorem source_L_zero {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(h:p.totalDegree<2):L v u p=0:=by
  have hZ(g:ι→ℝ):D g (D g p)=0:=by
    apply source_D_zero
    have he:=source_D_degree g p
    omega
  unfold L
  simp [hZ]
theorem source_iter_degree {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
    (((L v u)^[j]) p).totalDegree≤p.totalDegree-2*j:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Function.iterate_succ_apply']
    have h:=source_L_degree v u (((L v u)^[j]) p)
    omega
theorem source_iter_zero {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ)(h:p.totalDegree<2*(j+1)):
    ((L v u)^[(j+1)]) p=0:=by
  rw [Function.iterate_succ_apply']
  apply source_L_zero
  have he:=source_iter_degree v u p j
  omega
#print axioms source_pderiv_support
#print axioms source_D_degree
#print axioms source_L_degree
#print axioms source_iter_zero
end
end LeeYangDegree
