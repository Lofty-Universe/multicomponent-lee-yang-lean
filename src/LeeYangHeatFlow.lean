import LeeYangDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open BigOperators Finset
namespace LeeYangHeatFlow
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangDegree
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
def timePoly {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):Polynomial (Poly (ι:=ι)):=
  ∑j∈range (q+1),Polynomial.monomial j (MvPolynomial.C ((j.factorial:ℝ)⁻¹)*((L v u)^[j]) p)
theorem source_coeff {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
    (timePoly q v u p).coeff j=if j≤q then MvPolynomial.C ((j.factorial:ℝ)⁻¹)*((L v u)^[j]) p else 0:=by
  unfold timePoly
  rw [Polynomial.finset_sum_coeff]
  by_cases hj:j≤q
  · rw [if_pos hj,Finset.sum_eq_single j];simp
    · intro i hi hne
      simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
    · exact fun h=>False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne:i≠j:=by simp only [Finset.mem_range] at hi;omega
    simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
theorem source_L_smul {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(a:ℝ)(p:Poly (ι:=ι)):
    L v u (MvPolynomial.C a*p)=MvPolynomial.C a*L v u p:=by
  unfold L
  simp only [source_D_smul,←Finset.mul_sum,mul_sub]
theorem source_L0 {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ):L v u (0:Poly (ι:=ι))=0:=by simp [L,D]
theorem source_heat_coeff {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(h:p.totalDegree<2*(q+1))(j:ℕ):
    (Polynomial.derivative (timePoly q v u p)).coeff j=L v u ((timePoly q v u p).coeff j):=by
  rw [Polynomial.coeff_derivative,source_coeff,source_coeff]
  by_cases hj:j<q
  · rw [if_pos (by omega:j+1≤q),if_pos (by omega:j≤q),source_L_smul,Function.iterate_succ_apply']
    have hsc:(((j+1).factorial:ℝ)⁻¹)*(j+1:ℝ)=(j.factorial:ℝ)⁻¹:=by
      rw [Nat.factorial_succ];push_cast;field_simp
    have he:((j:Poly (ι:=ι))+1)=MvPolynomial.C (j+1:ℝ):=by simp
    rw [he,mul_right_comm,←MvPolynomial.C_mul,hsc]
  · by_cases he:j=q
    · subst j
      have hz:L v u (((L v u)^[q]) p)=0:=by simpa only [Function.iterate_succ_apply'] using source_iter_zero v u p q h
      rw [if_neg (by omega:¬q+1≤q),zero_mul,if_pos (by omega:q≤q),source_L_smul,hz,mul_zero]
    · rw [if_neg (by omega:¬j+1≤q),zero_mul,if_neg (by omega:¬j≤q),source_L0]
#print axioms source_coeff
#print axioms source_heat_coeff
end
end LeeYangHeatFlow
