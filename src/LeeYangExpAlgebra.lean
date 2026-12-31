import LeeYangOperator
open BigOperators Finset MvPolynomial
namespace LeeYangExpAlgebra
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangDegree LeeYangOperator
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
abbrev End:=Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι)
def Drop2(T:End (ι:=ι)):Prop:=(∀p,(T p).totalDegree≤p.totalDegree-2)∧∀p,p.totalDegree<2→T p=0
theorem drop_Dsq(v:ι→ℝ):Drop2 ((Dlin v)^2):=by
  constructor
  · intro p
    change (D v (D v p)).totalDegree≤p.totalDegree-2
    have h:=source_D_degree v (D v p)
    have h' := source_D_degree v p
    omega
  · intro p hp
    change D v (D v p)=0
    apply source_D_zero
    have :=source_D_degree v p
    omega
theorem drop_zero:Drop2 (0:End (ι:=ι)):=by simp [Drop2]
theorem drop_add {T U:End (ι:=ι)}(hT:Drop2 T)(hU:Drop2 U):Drop2 (T+U):=by
  constructor
  · intro p
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hT.1 p) (hU.1 p))
  · intro p hp
    simp [hT.2 p hp,hU.2 p hp]
theorem drop_smul (s:ℝ){T:End (ι:=ι)}(hT:Drop2 T):Drop2 (s•T):=by
  constructor
  · intro p
    change (s•T p).totalDegree≤p.totalDegree-2
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hT.1 p)
  · intro p hp
    simp [hT.2 p hp]
theorem drop_sum {α:Type}(S:Finset α)(T:α→End (ι:=ι))(hT:∀i∈S,Drop2 (T i)):Drop2 (∑i∈S,T i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using (drop_zero (ι:=ι))
  | insert a S ha ih=>
    rw [Finset.sum_insert ha]
    exact drop_add (hT a (Finset.mem_insert_self _ _)) (ih (fun i hi=>hT i (Finset.mem_insert_of_mem hi)))
theorem drop_pow_degree {T:End (ι:=ι)}(hT:Drop2 T)(p:Poly (ι:=ι))(j:ℕ):
    ((T^j) p).totalDegree≤p.totalDegree-2*j:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [pow_succ',Module.End.mul_apply];have h:=hT.1 ((T^j) p);omega
theorem drop_pow_zero {T:End (ι:=ι)}(hT:Drop2 T)(p:Poly (ι:=ι))(j:ℕ)(hj:p.totalDegree<2*j):(T^j) p=0:=by
  cases j with
  | zero=>omega
  | succ j=>rw [pow_succ',Module.End.mul_apply];apply hT.2;have h:=drop_pow_degree hT p j;omega
theorem drop_cross_zero {T U:End (ι:=ι)}(hT:Drop2 T)(hU:Drop2 U)(p:Poly (ι:=ι))(a b:ℕ)(h:p.totalDegree<2*(a+b)):
    (T^a*U^b) p=0:=by
  by_cases hb:p.totalDegree<2*b
  · rw [Module.End.mul_apply,drop_pow_zero hU p b hb,map_zero]
  · rw [Module.End.mul_apply]
    apply drop_pow_zero hT
    have hD:=drop_pow_degree hU p b
    omega
theorem exp_degree (q:ℕ)(s:ℝ){T:End (ι:=ι)}(hT:Drop2 T)(p:Poly (ι:=ι)):(expFin q s T p).totalDegree≤p.totalDegree:=by
  unfold expFin
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,MvPolynomial.smul_eq_C_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using (drop_pow_degree hT p j).trans (Nat.sub_le _ _))
#print axioms drop_Dsq
#print axioms drop_cross_zero
#print axioms exp_degree
end
end LeeYangExpAlgebra

