import LeeYangHadamardGap
import LeeYangHadamardInput
import LeeYangEvenPositive
import LeeYangRadialTransform
open MeasureTheory Finset
namespace LeeYangWeightClass
open LeeYangHadamardGap LeeYangHadamardInput LeeYangEvenPositive LeeYangEvenSeries LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialTransform LeeYangRadialDirection LeeYangEntireApprox
noncomputable section
variable {n : ℕ}
theorem source_class (hHad : OrderOneFactorization) (μ : Measure (Fin n→ℝ)) (hμ : μ≠0) (hRad : radial μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n)
    (hNZ : ∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) :
    ∃ C α : ℝ, ∃ b : ℕ→ℝ, 0<C ∧ 0≤α ∧ Summable b ∧ (∀ j,0≤b j) ∧ ∀ h,phi μ c h=complexF C α b (LeeYangSignMajorant.q h) := by
  let f:=F μ a0 c
  have hEven := LeeYangRadialDirection.source_even μ hRad
  have hp := fun u hu=>source_pos μ hμ hEven δ c hδ hc hMom a0 u hu
  have hd := fun u hu=>source_deriv_nonneg μ δ c hδ hc hMom a0 u hu
  have hgrowth : ∃ K B : ℝ,0<K ∧ 0<B ∧ ∀ z, ‖f z‖≤K*Real.exp (B*‖z‖) := by
    refine ⟨max (∫x,Real.exp (δ*sqNorm x) ∂μ) 1, (4*δ)⁻¹, (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), by positivity,?_⟩
    intro z
    have hh:=source_type_growth μ hEven δ c hδ hc hMom a0 z
    refine hh.trans ?_
    rw [div_eq_mul_inv, mul_comm ‖z‖, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  obtain ⟨d,b,hb,hlim⟩ := hHad f (LeeYangEvenSeries.source_entire μ δ c hδ hc hMom a0)
    (hp 0 le_rfl).1 (hp 0 le_rfl).2 (source_zero_negative μ hμ hEven δ c hδ hc hMom a0 hNZ) (fun u hu=>(hp u hu.le).2) hgrowth
  obtain ⟨α,hα,hs,he⟩ := source_limit_class f (f 0).re d b (hp 0 le_rfl).1 hb hlim (fun u hu=>(hp u hu.le).1) (fun u hu=>hd u hu.le) (fun u hu=>(hp u hu.le).2)
  refine ⟨(f 0).re,α,b,(hp 0 le_rfl).1,hα,hs,hb,?_⟩
  intro h
  rw [source_phi μ hRad δ c hδ hc hMom a0 h]
  exact he _
#print axioms source_class
end
end LeeYangWeightClass
