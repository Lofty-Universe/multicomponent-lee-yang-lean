import LeeYangHeatEval
open BigOperators Finset
namespace LeeYangOperator
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatEval LeeYangDegree
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
def Dlin(v:ι→ℝ):Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι) where
  toFun:=D v
  map_add':=source_add v
  map_smul':=by
    intro c p
    simpa only [RingHom.id_apply,MvPolynomial.smul_eq_C_mul] using source_D_smul v c p
theorem source_Dlin_apply(v:ι→ℝ)(p:Poly (ι:=ι)):(Dlin v) p=D v p:=rfl
theorem source_comm (v w:ι→ℝ):Commute (Dlin v) (Dlin w):=by
  apply LinearMap.ext
  intro p
  exact source_D_comm v w p
theorem source_power_comm (v w:ι→ℝ)(a b:ℕ):Commute ((Dlin v)^a) ((Dlin w)^b):=
  ((source_comm v w).pow_left a).pow_right b
theorem source_pow_apply(v:ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):((Dlin v)^j) p=((D v)^[j]) p:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply',ih];rfl
def Llin {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ):Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι):=
  (∑j,(Dlin (u j))^2)-(Dlin v)^2
theorem source_Llin_apply {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    Llin v u p=L v u p:=by
  unfold Llin L
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,pow_two,Module.End.mul_apply,source_Dlin_apply]
theorem source_Llin_pow {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(k:ℕ):
    ((Llin v u)^k) p=((L v u)^[k]) p:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [pow_succ',Module.End.mul_apply,source_Llin_apply,Function.iterate_succ_apply',ih]
def expFin (q:ℕ)(s:ℝ)(T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι)):Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι):=
  ∑j∈range (q+1),(s^j/(j.factorial:ℝ))•T^j
theorem source_E_eq {m:ℕ}(q:ℕ)(s:ℝ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    expFin q s (Llin v u) p=E s q v u p:=by
  unfold expFin E
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,source_Llin_pow]
  simp only [MvPolynomial.smul_eq_C_mul]
theorem source_exp_comm (q q':ℕ)(s s':ℝ)(T U:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(h:Commute T U):
    Commute (expFin q s T) (expFin q' s' U):=by
  unfold expFin
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  exact (((h.pow_left a).pow_right b).smul_left _).smul_right _
#print axioms source_comm
#print axioms source_Llin_apply
#print axioms source_E_eq
#print axioms source_exp_comm
end
end LeeYangOperator
