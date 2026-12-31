import LeeYangHeatGrowth
import LeeYangGrowthAlgebra
open BigOperators Finset Set
namespace LeeYangCriticalGrowth
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangOperator LeeYangSpatialEval LeeYangHeatInterpolation LeeYangCriticalModel LeeYangRootGrowth LeeYangHeatGrowth LeeYangGrowthAlgebra LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
theorem source_eval_growth (T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(S:ℝ)(hS:0≤S)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(ρ:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)
    (Cρ:ℝ)(hCρ:0≤Cρ)(hρ:∀r∈Icc 0 S,∀z,|ρ r z|≤Cρ+eNorm z):
    Growth (Icc 0 S) (fun r G=>MvPolynomial.eval (rootPoint x v u ρ r (shift S r y G)) (T (E r q v u p))):=
  source_operator_gaussian_bound T S hS q x v u p ρ y Cρ hCρ hρ
theorem source_grad_bound {g:Fin m→ℝ}(h:normSq g≤1)(i:Fin m):|g i|≤1:=by
  have h':(g i)^2≤normSq g:=by
    unfold normSq dot
    simpa only [pow_two] using Finset.single_le_sum (f:=fun j:Fin m=>g j*g j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using h'.trans h)
theorem source_model_growth (S:ℝ)(hS:0≤S)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(grad:ℝ→(Fin m→ℝ)→Fin m→ℝ)(y:Fin m→ℝ)
    (Cρ:ℝ)(hCρ:0≤Cρ)(hρ:∀r∈Icc 0 S,∀z,|ρ r z|≤Cρ+eNorm z)
    (hgrad:∀r∈Ioc 0 S,∀z,normSq (grad r z)≤1):
    Growth (Icc 0 S) (fun r G=>M q x v u p sign ρ r (shift S r y G)) ∧
    Growth (Icc 0 S) (fun r G=>Mr q x v u p sign ρ r (shift S r y G)) ∧
    (∀i,Growth (Icc 0 S) (fun r G=>My q x v u p sign ρ i r (shift S r y G)))∧
    (∀i,Growth (Ioc 0 S) (fun r G=>Myy q x v u p sign ρ grad i r (shift S r y G))):=by
  have hG(T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι)):=source_eval_growth T S hS q x v u p ρ y Cρ hCρ hρ
  have hSign:=source_const (I:=Fin m) (Icc 0 S) sign
  have hSign':=source_const (I:=Fin m) (Ioc 0 S) sign
  have hSub:Ioc 0 S⊆Icc 0 S:=fun r hr=>⟨hr.1.le,hr.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact source_mul hSign (hG LinearMap.id)
  · simpa only [Mr,source_Llin_apply] using source_mul hSign (hG (Llin v u))
  · intro i
    exact source_mul hSign (hG (Dlin (u i)))
  · intro i
    have hgi:Growth (Ioc 0 S) (fun r G=>grad r (shift S r y G) i):=source_bound _ 1 zero_le_one (fun r hr G=>source_grad_bound (hgrad r hr _) i)
    have hu:=source_restrict (hG ((Dlin (u i))^2)) hSub
    have hv:=source_restrict (hG ((Dlin v)^2)) hSub
    have hh:=source_mul hSign' (source_sub hu (source_mul (source_mul hgi hgi) hv))
    simpa only [Myy,pow_two,Module.End.mul_apply,source_Dlin_apply] using hh
theorem source_sigma_bound (S b:ℝ)(hb:b<S)(r:ℝ)(hr:r≤b):
    |(sigma S r)⁻¹|≤(sigma S b)⁻¹:=by
  have hP:0<sigma S b:=Real.sqrt_pos.2 (by linarith)
  have hle:sigma S b≤sigma S r:=Real.sqrt_le_sqrt (by linarith)
  have h0:0≤sigma S r:=Real.sqrt_nonneg _
  rw [abs_of_nonneg (inv_nonneg.mpr h0)]
  exact inv_anti₀ hP hle
#print axioms source_model_growth
#print axioms source_sigma_bound
end
end LeeYangCriticalGrowth
