import LeeYangHeatTop
open BigOperators Finset
namespace LeeYangHeatTruncation
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangDegree LeeYangHeatTop
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_E_extend {m:ℕ}(s:ℝ)(q Q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))
    (hq:q≤Q)(hd:p.totalDegree<2*(q+1)):E s q v u p=E s Q v u p:=by
  unfold E
  have hsub:range (q+1)⊆range (Q+1):=Finset.range_subset_range.mpr (by omega)
  apply Finset.sum_subset hsub
  intro j hj hnj
  simp only [Finset.mem_range] at hj hnj
  have hj0:0<j:=by omega
  have he:((L v u)^[j]) p=0:=by
    have h:=source_iter_zero v u p (j-1) (by omega)
    simpa only [Nat.sub_add_cancel hj0] using h
  rw [he,mul_zero]
theorem source_E_small {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))
    (h:p.totalDegree<2):E s q v u p=p:=by
  rw [←source_E_extend s 0 q v u p (Nat.zero_le _) (by omega)]
  simp [E]
theorem source_E_cut {m:ℕ}(s:ℝ)(v w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    D w (E s (p.totalDegree/2) v u p)=E s ((D w p).totalDegree/2) v u (D w p):=by
  rw [source_D_E]
  symm
  apply source_E_extend
  · have h:=source_D_degree w p
    exact Nat.div_le_div_right (h.trans (Nat.sub_le _ _))
  · omega
theorem source_E_at_zero {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    E 0 q v u p=p:=by
  unfold E
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp
#print axioms source_E_extend
#print axioms source_E_small
#print axioms source_E_cut
#print axioms source_E_at_zero
end
end LeeYangHeatTruncation
