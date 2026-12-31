import LeeYangPolyGrowth
import LeeYangPowerMajorant
import LeeYangRootGrowth
import LeeYangOperator
import LeeYangCriticalModel
open BigOperators Finset Set
namespace LeeYangHeatGrowth
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangOperator LeeYangPolyGrowth LeeYangPowerMajorant LeeYangRootGrowth LeeYangSpatialEval LeeYangHeatInterpolation LeeYangCriticalModel LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
theorem source_eNorm_le_sum(y:Fin m→ℝ):eNorm y≤∑i,|y i|:=by
  have hS:0≤∑i:Fin m,|y i|:=Finset.sum_nonneg fun i _=>abs_nonneg _
  have hN:0≤normSq y:=by unfold normSq dot;exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hS).mp
  rw [Real.sq_sqrt hN]
  unfold normSq dot
  have h:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i:Fin m=>|y i|) (fun i _=>abs_nonneg _)
  simp only [sq_abs] at h
  simpa only [pow_two] using h
theorem source_shift_bound (S r:ℝ)(hr:r∈Icc 0 S)(y G:Fin m→ℝ)(i:Fin m):
    |shift S r y G i|≤(radius y+Real.sqrt (2*S))*radius G:=by
  have hσ:0≤sigma S r:=Real.sqrt_nonneg _
  have hσ':sigma S r≤Real.sqrt (2*S):=Real.sqrt_le_sqrt (by linarith [hr.1])
  have hR:=source_radius_pos G
  have hy:=source_coord_le y i
  have hG:=source_coord_le G i
  calc
    |shift S r y G i|≤|y i|+sigma S r*|G i|:=by unfold shift;simpa only [abs_mul,abs_of_nonneg hσ] using abs_add_le (y i) (sigma S r*G i)
    _≤radius y+Real.sqrt (2*S)*radius G:=add_le_add hy (mul_le_mul hσ' hG (abs_nonneg _) (Real.sqrt_nonneg _))
    _≤(radius y+Real.sqrt (2*S))*radius G:=by nlinarith [mul_nonneg (show 0≤radius y by linarith [source_radius_pos y]) (show 0≤radius G-1 by linarith)]
theorem source_rootpoint_bound (S:ℝ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)
    (Cρ:ℝ)(hCρ:0≤Cρ)(hρ:∀r∈Icc 0 S,∀z,|ρ r z|≤Cρ+eNorm z):
    ∃B:ℝ,1≤B∧∀r∈Icc 0 S,∀G:Fin m→ℝ,∀i,|rootPoint x v u ρ r (shift S r y G) i|≤B*radius G:=by
  let K:=radius y+Real.sqrt (2*S)
  have hK:0≤K:=by unfold K;linarith [source_radius_pos y,Real.sqrt_nonneg (2*S)]
  let C:=fun i:ι=>|x i|+(∑j,|u j i|)*K+|v i| *(Cρ+(m:ℝ)*K)
  have hPos(i:ι):0≤C i:=by unfold C;positivity
  let B:=1+∑i,C i
  have hB:1≤B:=by unfold B;exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>hPos i)
  refine ⟨B,hB,?_⟩
  intro r hr G i
  have hR:1≤radius G:=source_radius_pos G
  have hQ(j:Fin m):|shift S r y G j|≤K*radius G:=source_shift_bound S r hr y G j
  have hρ':|ρ r (shift S r y G)|≤(Cρ+(m:ℝ)*K)*radius G:=by
    have hSum:(∑j,|shift S r y G j|)≤∑_:Fin m,K*radius G:=Finset.sum_le_sum fun j _=>hQ j
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
    have hh:|ρ r (shift S r y G)|≤Cρ+∑j,|shift S r y G j|:=(hρ r hr _).trans (add_le_add le_rfl (source_eNorm_le_sum _))
    nlinarith [mul_nonneg hCρ (show 0≤radius G-1 by linarith)]
  have hx:|x i|≤|x i| *radius G:=by nlinarith [mul_nonneg (abs_nonneg (x i)) (show 0≤radius G-1 by linarith)]
  have hu:(∑j,|u j i*shift S r y G j|)≤(∑j,|u j i|)*K*radius G:=by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum;intro j _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ j) (abs_nonneg _)
  have hv:|ρ r (shift S r y G)*v i|≤|v i| *(Cρ+(m:ℝ)*K)*radius G:=by
    rw [abs_mul,mul_assoc,mul_comm |ρ r (shift S r y G)|]
    exact mul_le_mul_of_nonneg_left hρ' (abs_nonneg _)
  have hCi:C i≤B:=by
    have hh:=Finset.single_le_sum (f:=C) (fun i _=>hPos i) (Finset.mem_univ i)
    unfold B;linarith
  calc
    |rootPoint x v u ρ r (shift S r y G) i|≤|x i|+∑j,|u j i*shift S r y G j|+|ρ r (shift S r y G)*v i|:=by
      unfold rootPoint point
      have hh:|∑j,u j i*shift S r y G j|≤∑j,|u j i*shift S r y G j|:=Finset.abs_sum_le_sum_abs _ _
      calc
        |x i+(∑j,u j i*shift S r y G j)+ρ r (shift S r y G)*v i|≤|x i+(∑j,u j i*shift S r y G j)|+|ρ r (shift S r y G)*v i|:=abs_add_le _ _
        _≤(|x i|+|∑j,u j i*shift S r y G j|)+|ρ r (shift S r y G)*v i|:=add_le_add (abs_add_le _ _) le_rfl
        _≤_:=add_le_add (add_le_add le_rfl hh) le_rfl
    _≤|x i| *radius G+(∑j,|u j i|)*K*radius G+|v i| *(Cρ+(m:ℝ)*K)*radius G:=add_le_add (add_le_add hx hu) hv
    _=C i*radius G:=by unfold C;ring
    _≤B*radius G:=mul_le_mul_of_nonneg_right hCi (by linarith)
theorem source_operator_uniform (T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(S:ℝ)(hS:0≤S)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    ∃C:ℝ,0≤C∧∃N:ℕ,∀r∈Icc 0 S,∀(x:ι→ℝ)(R:ℝ),1≤R→(∀i,|x i|≤R)→
      |MvPolynomial.eval x (T (E r q v u p))|≤C*R^N:=by
  obtain ⟨C,hC,N,hN⟩:=source_finite_sum (range (q+1)) (fun j=>T (((L v u)^[j]) p))
    (fun j r=>r^j/(j.factorial:ℝ)) (fun j=>S^j/(j.factorial:ℝ))
    (fun j _=>by positivity) (Icc 0 S)
    (fun j _ r hr=>by
      have hr0:0≤r:=hr.1
      have hp:0≤ r^j/(j.factorial:ℝ):=by positivity
      rw [abs_of_nonneg hp]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _) (by positivity))
  refine ⟨C,hC,N,fun r hr x R hR hx=>?_⟩
  have hEq:T (E r q v u p)=∑j∈range (q+1),MvPolynomial.C (r^j/(j.factorial:ℝ))*T (((L v u)^[j]) p):=by
    unfold E
    rw [map_sum]
    simp only [←MvPolynomial.smul_eq_C_mul,map_smul]
  rw [hEq]
  exact hN r hr x R hR hx
theorem source_operator_gaussian_bound (T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(S:ℝ)(hS:0≤S)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(ρ:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)
    (Cρ:ℝ)(hCρ:0≤Cρ)(hρ:∀r∈Icc 0 S,∀z,|ρ r z|≤Cρ+eNorm z):
    ∃C:ℝ,0≤C∧∃N:ℕ,∀r∈Icc 0 S,∀G:Fin m→ℝ,
      |MvPolynomial.eval (rootPoint x v u ρ r (shift S r y G)) (T (E r q v u p))|≤C*(radius G)^N:=by
  obtain ⟨B,hB,hBbound⟩:=source_rootpoint_bound S x v u ρ y Cρ hCρ hρ
  obtain ⟨C,hC,N,hN⟩:=source_operator_uniform T S hS q v u p
  refine ⟨C*B^N,by positivity,N,fun r hr G=>?_⟩
  have hR:1≤B*radius G:=by nlinarith [source_radius_pos G,mul_nonneg (show 0≤B-1 by linarith) (show 0≤radius G-1 by linarith [source_radius_pos G])]
  calc
    _≤C*(B*radius G)^N:=hN r hr _ _ hR (hBbound r hr G)
    _=C*B^N*(radius G)^N:=by rw [mul_pow,mul_assoc]
#print axioms source_rootpoint_bound
#print axioms source_operator_uniform
#print axioms source_operator_gaussian_bound
end
end LeeYangHeatGrowth
