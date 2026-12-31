import LeeYangExpAlgebra
open BigOperators Finset MvPolynomial
namespace LeeYangExpAdd
open LeeYangLineDeriv LeeYangOperator LeeYangExpAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_coeff (s:ℝ)(k a:ℕ)(ha:a≤k):
    (s^k/(k.factorial:ℝ))*(k.choose a:ℝ) = (s^a/(a.factorial:ℝ))*(s^(k-a)/((k-a).factorial:ℝ)):=by
  have h: (k.choose a:ℝ)*(a.factorial:ℝ)*((k-a).factorial:ℝ)=(k.factorial:ℝ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hp:s^k=s^a*s^(k-a):=by rw [←pow_add,show a+(k-a)=k by omega]
  rw [←h,hp]
  have h0:(k.choose a:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos ha).ne'
  field_simp
theorem source_add (q:ℕ)(s:ℝ)(T U:End (ι:=ι))(hC:Commute T U)(hT:Drop2 T)(hU:Drop2 U)
    (p:Poly (ι:=ι))(hp:p.totalDegree<2*(q+1)):
    expFin q s (T+U) p=expFin q s T (expFin q s U p):=by
  classical
  let F:ℕ×ℕ→Poly (ι:=ι):=fun a=>((s^a.1/(a.1.factorial:ℝ))*(s^a.2/(a.2.factorial:ℝ)))•((T^a.1*U^a.2) p)
  let S:Finset (ℕ×ℕ):=range (q+1) ×ˢ range (q+1)
  let K:=S.filter (fun a=>a.1+a.2≤q)
  have hR:expFin q s T (expFin q s U p)=∑a∈S,F a:=by
    unfold expFin S
    rw [Finset.sum_product]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Module.End.mul_apply,F,smul_smul]
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_comm (s^b/(b.factorial:ℝ))]
  have hK:∑a∈S,F a=∑a∈K,F a:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha ha'
    have hh:¬a.1+a.2≤q:=by
      intro hc
      exact ha' (Finset.mem_filter.mpr ⟨ha,hc⟩)
    unfold F
    rw [drop_cross_zero hT hU p a.1 a.2 (by omega),smul_zero]
  have hF:∑a∈K,F a=∑k∈range (q+1),∑a∈K with a.1+a.2=k,F a:=by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro a ha
    exact Finset.mem_range.mpr (by have :=(Finset.mem_filter.mp ha).2;omega)
  have hSlice(k:ℕ)(hk:k∈range (q+1)):
      (∑a∈K with a.1+a.2=k,F a)=∑a∈range (k+1),F (a,k-a):=by
    symm
    apply Finset.sum_bij (fun a _=>(a,k-a))
    · intro a ha
      simp only [Finset.mem_range] at ha hk
      simp [K,S,Finset.mem_filter,Finset.mem_product,Finset.mem_range,show a+(k-a)=k by omega]
      omega
    · intro a ha b hb h
      exact congrArg Prod.fst h
    · intro b hb
      have he: b.1+b.2=k:=(Finset.mem_filter.mp hb).2
      exact ⟨b.1,Finset.mem_range.mpr (by omega),Prod.ext rfl (by omega)⟩
    · intros;rfl
  rw [hR,hK,hF]
  unfold expFin
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hSlice k hk,hC.add_pow,LinearMap.sum_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hA:a≤k:=by simpa using ha
  have hN:(↑(k.choose a):End (ι:=ι)) = (k.choose a:ℝ) • 1 :=by
    simp [Nat.cast_smul_eq_nsmul]
  rw [hN,mul_smul_comm,mul_one,LinearMap.smul_apply,smul_smul,source_coeff s k a hA]
#print axioms source_add
end
end LeeYangExpAdd

