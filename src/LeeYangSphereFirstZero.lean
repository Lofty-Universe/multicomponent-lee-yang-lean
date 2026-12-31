import LeeYangSphereBesselActual
open MeasureTheory Set
namespace LeeYangSphereFirstZero
open LeeYangSphereSource LeeYangSphereGenericODE LeeYangSphereGenericPositive LeeYangSphereGenericMoments
open LeeYangSphereMomentRecurrence LeeYangBoundedPSeries LeeYangBoundedPGrowth LeeYangEntirePowerDerivative
noncomputable section
theorem source_nonconstant {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n)(R:ℝ)(hR:0<R)(hS:sphere μ R):
    ∃z:ℂ,P (proj μ a) z≠1:=by
  let ν:=proj μ a
  letI:=source_proj_prob μ a
  have hB:=source_proj_bound μ a R hR.le hS
  have hD:=source_deriv (coeff ν) (source_good ν R hR.le hB) 0
  rw [source_series ν R hR.le hB] at hD
  have hD':series (DA (coeff ν)) 0=coeff ν 1:=by
    unfold series
    rw [tsum_eq_single 0]
    · simp [DA]
    · intro j hj;simp [zero_pow hj]
  rw [hD'] at hD
  have hM0:mom μ a 0=1:=by simp [mom]
  have hM:=source_recurrence μ R hR.le hS a 0
  norm_num [hM0] at hM
  have hM2:0<mom μ a 2:=by
    have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    nlinarith [sq_pos_of_pos hR]
  have hCoeff:coeff ν 1≠0:=by
    change coeff (proj μ a) 1≠0
    rw [source_coeff]
    norm_num
    exact hM2.ne'
  by_contra! he
  have heq:P ν=fun _=>1:=funext he
  rw [heq] at hD
  exact hCoeff (hD.unique (hasDerivAt_const 0 (1:ℂ)))
theorem source_exists {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n)(R:ℝ)(hR:0<R)(hS:sphere μ R):
    ∃x:ℝ,0<x∧P (proj μ a) (x:ℂ)=0:=by
  obtain ⟨b,hb,hs,hProd⟩:=LeeYangSphereBesselActual.source_product hn μ a R hR hS
  obtain ⟨z,hz⟩:=source_nonconstant hn μ a R hR hS
  have hbNZ:∃j,0<b j:=by
    by_contra! h
    apply hz
    rw [hProd]
    have he:∀j,b j=0:=fun j=>le_antisymm (h j) (hb j)
    simp [he]
  obtain ⟨j,hj⟩:=hbNZ
  refine ⟨(b j)⁻¹,inv_pos.mpr hj,?_⟩
  rw [hProd]
  apply tprod_of_exists_eq_zero
  refine ⟨j,?_⟩
  rw [Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj.ne'),sub_self]
#print axioms source_nonconstant
#print axioms source_exists
end
end LeeYangSphereFirstZero
