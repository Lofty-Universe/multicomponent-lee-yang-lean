import LeeYangHadamardSlope
import LeeYangEntireApprox
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter Finset
namespace LeeYangHadamardConversion
open LeeYangHadamardSlope LeeYangEntireApprox
noncomputable section
theorem source_product (b : ℕ→ℝ) (hb : Summable b) (u : ℂ) :
    (∏' j, (1+(b j:ℂ)*u)*Complex.exp (-(b j:ℂ)*u)) =
      (∏' j, (1+(b j:ℂ)*u))*Complex.exp (-(∑' j,b j:ℝ)*u) := by
  have hbc : Summable (fun j=>(b j:ℂ)) := Complex.summable_ofReal.mpr hb
  have h1 : Multipliable (fun j=>1+(b j:ℂ)*u) := Complex.multipliable_one_add_of_summable (hbc.mul_right u)
  have hs : HasSum (fun j=>-(b j:ℂ)*u) (-(∑' j,b j:ℝ)*u) := by
    have hh := hbc.hasSum.neg.mul_right u
    rw [←Complex.ofReal_tsum b] at hh
    exact hh
  have h2 := hs.cexp
  change HasProd (fun j=>Complex.exp (-(b j:ℂ)*u)) (Complex.exp (-(∑' j,b j:ℝ)*u)) at h2
  rw [h1.tprod_mul h2.multipliable,h2.tprod_eq]
theorem source_convert (F : ℂ→ℂ) (C d : ℝ) (b : ℕ→ℝ) (hC : 0<C) (hb : ∀ j,0≤b j)
    (hHadamard : ∀ u, F u = (C:ℂ)*Complex.exp ((d:ℂ)*u)*(∏' j, (1+(b j:ℂ)*u)*Complex.exp (-(b j:ℂ)*u)))
    (hder : ∀ u>0, ∀ s : Finset ℕ, ∑ j∈s, term (b j) u ≤ d) :
    ∃ α : ℝ, 0≤α ∧ Summable b ∧ ∀ u, F u=complexF C α b u := by
  obtain ⟨hs,ht,ha⟩ := source_summable b hb d hder
  refine ⟨d-(∑' j,b j),ha,hs,?_⟩
  intro u
  rw [hHadamard u,source_product b hs u]
  unfold complexF
  rw [Complex.ofReal_sub]
  have he : Complex.exp (((d:ℂ)-(∑' j,b j:ℝ))*u) = Complex.exp ((d:ℂ)*u)*Complex.exp (-(∑' j,b j:ℝ)*u) := by rw [sub_mul,sub_eq_add_neg,Complex.exp_add,neg_mul]
  rw [he]
  ring
#print axioms source_product
#print axioms source_convert
end
end LeeYangHadamardConversion
