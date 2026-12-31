import LeeYangGaussianMGF
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianSource
open LeeYangEdge LeeYangGaussianWeight LeeYangGaussianMGF
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V] {n:ℕ}
abbrev Idx (V:Type)(n:ℕ):Type:=(V×V)×Fin n×Bool
def coeff(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(x:V→Fin n→ℝ)(i:Idx V n):ℝ:=
  let (u,v):=i.1
  let a:=i.2.1
  let C:=contract (A u v) (J u v)
  Real.sqrt (A u v/2)*(if i.2.2 then transverse C a*x v a else x u a+C a*x v a)
def field(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(G:Idx V n→ℝ)(k:V)(a:Fin n):ℝ:=
  ∑i:V,∑j:V,Real.sqrt (A i j/2)*((if k=i then G ((i,j),a,false) else 0)+(if k=j then contract (A i j) (J i j) a*G ((i,j),a,false)+transverse (contract (A i j) (J i j)) a*G ((i,j),a,true) else 0))
theorem source_coeff(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(x:V→Fin n→ℝ):
    (∑i:Idx V n,coeff A J x i^2)/2=∑i:V,∑j:V,edgeTerm A J x i j:=by
  simp_rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold edgeTerm normSq dot
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_bool,coeff,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,if_true,pow_two]
  have hS:Real.sqrt (A i j/2)*Real.sqrt (A i j/2)=A i j/2:=Real.mul_self_sqrt (div_nonneg (hA i j) (by norm_num))
  calc
    _=(Real.sqrt (A i j/2)*Real.sqrt (A i j/2))/2*((x i a+contract (A i j) (J i j) a*x j a)^2+(transverse (contract (A i j) (J i j)) a*x j a)^2):=by ring
    _=_:=by rw [hS];ring
theorem source_field(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(G:Idx V n→ℝ)(x:V→Fin n→ℝ):
    (∑k:V, dot (field A J G k) (x k))=∑i:Idx V n,coeff A J x i*G i:=by
  let f:=fun (i j k:V)(a:Fin n)=>Real.sqrt (A i j/2)*((if k=i then G ((i,j),a,false) else 0)+(if k=j then contract (A i j) (J i j) a*G ((i,j),a,false)+transverse (contract (A i j) (J i j)) a*G ((i,j),a,true) else 0))*x k a
  have he:(∑k:V,dot (field A J G k) (x k))=∑k:V,∑a:Fin n,∑i:V,∑j:V,f i j k a:=by
    unfold dot field f
    simp_rw [Finset.sum_mul]
  rw [he]
  have hcomm:(∑k:V,∑a:Fin n,∑i:V,∑j:V,f i j k a)=∑i:V,∑j:V,∑a:Fin n,∑k:V,f i j k a:=by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro i; rw [Finset.sum_comm]
    conv_lhs=>arg 2; intro i; arg 2; intro k; rw [Finset.sum_comm]
    conv_lhs=>arg 2; intro i; rw [Finset.sum_comm]
    conv_lhs=>arg 2; intro i; arg 2; intro j; rw [Finset.sum_comm]
  rw [hcomm]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  have hSum1:(∑k:V,(if k=i then G ((i,j),a,false) else 0)*x k a)=G ((i,j),a,false)*x i a:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hSum2:(∑k:V,(if k=j then contract (A i j) (J i j) a*G ((i,j),a,false)+transverse (contract (A i j) (J i j)) a*G ((i,j),a,true) else 0)*x k a)=
      (contract (A i j) (J i j) a*G ((i,j),a,false)+transverse (contract (A i j) (J i j)) a*G ((i,j),a,true))*x j a:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  unfold f
  simp_rw [mul_assoc,add_mul]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,hSum1,hSum2]
  simp only [Fintype.sum_bool,coeff,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,if_true]
  ring
theorem source_gauss(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (x:V→Fin n→ℝ):
    mgf (fun G:Idx V n→ℝ=>∑i:V,dot (field A J G i) (x i)) standard 1=
      Real.exp ((∑i:V,weight A i*normSq (x i))+U J x):=by
  have he:(fun G:Idx V n→ℝ=>∑i:V,dot (field A J G i) (x i))=(fun G=>∑i:Idx V n,coeff A J x i*G i):=funext (fun G=>source_field A J G x)
  rw [he,source_mgf]
  simp only [one_pow,mul_one]
  rw [source_coeff A J hA x,source_gauss_exponent A J hSym hA hJ x]
#print axioms source_field
#print axioms source_gauss
#print axioms source_coeff
end
end LeeYangGaussianSource
