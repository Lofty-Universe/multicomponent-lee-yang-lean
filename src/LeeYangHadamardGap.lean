import LeeYangHadamardFinite
import LeeYangHadamardConversion
open Filter Finset Set
open scoped Topology
namespace LeeYangHadamardGap
open LeeYangHadamardSlope LeeYangHadamardFinite LeeYangHadamardConversion LeeYangEntireApprox
noncomputable section
/-- Specialized order-one Hadamard factorization with the real-axis assumption required for a real slope. The actual proof is LeeYangHadamardFinal.source_order_one. -/
def OrderOneFactorization : Prop :=
  ∀ f : ℂ→ℂ, Differentiable ℂ f → 0<(f 0).re → (f 0).im=0 →
    (∀ z, f z=0→z.im=0∧z.re<0) →
    (∀u:ℝ,0<u→(f u).im=0) →
    (∃ K B : ℝ,0<K ∧ 0<B ∧ ∀ z, ‖f z‖≤K*Real.exp (B*‖z‖)) →
    ∃ d : ℝ, ∃ b : ℕ→ℝ, (∀ j,0≤b j) ∧ TendstoLocallyUniformly (canon (f 0).re d b) f atTop
theorem source_limit_class (f : ℂ→ℂ) (C d : ℝ) (b : ℕ→ℝ) (hC : 0<C) (hb : ∀ j,0≤b j)
    (hlim : TendstoLocallyUniformly (canon C d b) f atTop)
    (hpos : ∀ u:ℝ,0<u→0<(f u).re) (hder : ∀ u:ℝ,0<u→0≤(deriv f (u:ℂ)).re) (hReal : ∀ u:ℝ,0<u→(f u).im=0) :
    ∃ α : ℝ,0≤α ∧ Summable b ∧ ∀ u,f u=complexF C α b u := by
  have hd := source_finite_slope f C d b hC hb hlim hpos hder hReal
  obtain ⟨hs,ht,ha⟩ := source_summable b hb d hd
  have hHad (u:ℂ) : f u=(C:ℂ)*Complex.exp ((d:ℂ)*u)*(∏' j,(1+(b j:ℂ)*u)*Complex.exp (-(b j:ℂ)*u)) := by
    have hbc : Summable (fun j=>(b j:ℂ)) := Complex.summable_ofReal.mpr hs
    have h1 : Multipliable (fun j=>1+(b j:ℂ)*u) := Complex.multipliable_one_add_of_summable (hbc.mul_right u)
    have h2 : Multipliable (fun j=>Complex.exp (-(b j:ℂ)*u)) := (hbc.neg.mul_right u).hasSum.cexp.multipliable
    have hp : Multipliable (fun j=>gen (b j) u) := h1.mul h2
    have hh := hp.hasProd.tendsto_prod_nat.const_mul ((C:ℂ)*Complex.exp ((d:ℂ)*u))
    have hl := (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (mem_univ u)
    exact tendsto_nhds_unique hl hh
  exact source_convert f C d b hC hb hHad hd
#print axioms source_limit_class
end
end LeeYangHadamardGap
