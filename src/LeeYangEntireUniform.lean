import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Filter Finset Set
open scoped Topology
namespace LeeYangEntireUniform
theorem source_product (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j) (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m u => ∏ j ∈ range m, (1 + (b j : ℂ)*u))
      (fun u => ∏' j, (1 + (b j : ℂ)*u)) atTop K := by
  obtain ⟨R,hR⟩ := (hK.bddAbove_image continuous_norm.continuousOn : BddAbove (norm '' K))
  apply (Summable.hasProdUniformlyOn_nat_one_add (f:=fun j u => (b j : ℂ)*u) hK (hb.mul_right R) ?_ ?_).tendstoUniformlyOn_finsetRange
  · filter_upwards with j u hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos j)]
    exact mul_le_mul_of_nonneg_left (hR (mem_image_of_mem norm hu)) (hpos j)
  · intro j
    fun_prop
#print axioms source_product
end LeeYangEntireUniform

