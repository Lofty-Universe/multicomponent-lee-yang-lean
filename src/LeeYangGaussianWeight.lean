import LeeYangEdge
open BigOperators Finset
namespace LeeYangGaussianWeight
open LeeYangEdge
noncomputable section
variable {V:Type}[Fintype V] [DecidableEq V] {n:ℕ}
def normSq(u:Fin n→ℝ):ℝ:=dot u u
def U(J:V→V→Fin n→ℝ)(x:V→Fin n→ℝ):ℝ:=1/2*∑i:V,∑j:V,∑a:Fin n,J i j a*x i a*x j a
def weight(A:V→V→ℝ)(i:V):ℝ:=1/2*∑j,A i j
def edgeTerm(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(x:V→Fin n→ℝ)(i j:V):ℝ:=
  A i j/4*(normSq (fun a=>x i a+contract (A i j) (J i j) a*x j a)+normSq (fun a=>transverse (contract (A i j) (J i j)) a*x j a))
theorem source_edge(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (x:V→Fin n→ℝ)(i j:V):
    edgeTerm A J x i j=A i j/4*(normSq (x i)+normSq (x j))+1/2*∑a:Fin n,J i j a*x i a*x j a:=by
  by_cases h:A i j=0
  · have h0(a:Fin n):J i j a=0:=abs_eq_zero.mp (le_antisymm ((hJ i j a).trans_eq h) (abs_nonneg _))
    simp [edgeTerm,h,h0]
  · have hpos:0<A i j:=lt_of_le_of_ne (hA i j) (Ne.symm h)
    have hC:=source_contraction (A i j) (J i j) hpos (hJ i j)
    unfold edgeTerm normSq
    rw [source_edge_covariance _ hC]
    have hsum:A i j*(∑a:Fin n,contract (A i j) (J i j) a*x i a*x j a)=∑a:Fin n,J i j a*x i a*x j a:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      unfold contract
      field_simp [h]
    linarith
theorem source_gauss_exponent(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (x:V→Fin n→ℝ):
    ∑i:V,∑j:V,edgeTerm A J x i j=(∑i:V,weight A i*normSq (x i))+U J x:=by
  simp_rw [source_edge A J hA hJ]
  simp_rw [mul_add,Finset.sum_add_distrib]
  unfold weight U
  have hSwitch:(∑i:V,∑j:V,A i j/4*normSq (x j))=∑i:V,∑j:V,A i j/4*normSq (x i):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i]
  rw [hSwitch]
  simp_rw [←Finset.mul_sum]
  have hWeights:(∑i:V,∑j:V,A i j/4*normSq (x i))=(1/2)*(∑i:V,1/2*(∑j:V,A i j)*normSq (x i)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_mul]
    simp only [div_eq_mul_inv]
    rw [←Finset.sum_mul]
    ring
  rw [hWeights]
  ring
#print axioms source_edge
#print axioms source_gauss_exponent
end
end LeeYangGaussianWeight
