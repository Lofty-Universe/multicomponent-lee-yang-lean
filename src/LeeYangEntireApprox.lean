import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Filter Finset Set
open scoped Topology
namespace LeeYangEntireApprox
noncomputable section
def prodR (b : ℕ → ℝ) (u : ℝ) : ℝ := ∏' j, (1 + b j * u)
def realF (C α : ℝ) (b : ℕ → ℝ) (u : ℝ) : ℝ := C * Real.exp (α*u) * prodR b u
def complexF (C α : ℝ) (b : ℕ → ℝ) (u : ℂ) : ℂ := C * Complex.exp (α*u) * ∏' j, (1 + (b j : ℂ)*u)
def approx (C α : ℝ) (b : ℕ → ℝ) (m : ℕ) (u : ℂ) : ℂ :=
  C * (1 + α*u/(m:ℂ))^m * ∏ j ∈ range m, (1 + (b j : ℂ)*u)
theorem source_realprod (b : ℕ → ℝ) (hb : Summable b) (u : ℝ) :
    Tendsto (fun m => ∏ j ∈ range m, (1+b j*u)) atTop (𝓝 (prodR b u)) := by
  have hm : Multipliable (fun j : ℕ => 1 + b j*u) := Real.multipliable_one_add_of_summable (hb.mul_right u)
  exact (Multipliable.hasProd_iff_tendsto_nat hm).mp hm.hasProd
theorem source_prod_ge (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j) (u : ℝ) (hu : 0 ≤ u) (m : ℕ) :
    ∏ j ∈ range m, (1+b j*u) ≤ prodR b u := by
  apply ge_of_tendsto (source_realprod b hb u)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact prod_le_prod_of_subset_of_one_le (range_mono hk) (fun j _ => add_nonneg zero_le_one (mul_nonneg (hpos j) hu)) (fun j _ _ => by linarith [mul_nonneg (hpos j) hu])
theorem source_positive (C α : ℝ) (hC : 0 < C) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j) (u : ℝ) (hu : 0 ≤ u) :
    0 < realF C α b u := by
  have hp := source_prod_ge b hb hpos u hu 0
  simp at hp
  unfold realF
  positivity
theorem source_mono (C α : ℝ) (hC : 0 < C) (hα : 0 ≤ α) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : realF C α b u ≤ realF C α b v := by
  have hv := hu.trans huv
  have hp : prodR b u ≤ prodR b v := by
    apply le_of_tendsto_of_tendsto (source_realprod b hb u) (source_realprod b hb v)
    exact Filter.Eventually.of_forall (fun m => prod_le_prod (fun j _ => add_nonneg zero_le_one (mul_nonneg (hpos j) hu)) (fun j _ => add_le_add_right (mul_le_mul_of_nonneg_left huv (hpos j)) _))
  have hprod := source_prod_ge b hb hpos u hu 0
  simp at hprod
  unfold realF
  gcongr
theorem source_exp_bound (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (1+r/(m:ℝ))^m ≤ Real.exp r := by
  by_cases hm : m = 0
  · simp [hm,Real.one_le_exp_iff,hr]
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    calc
      _ ≤ (Real.exp (r/(m:ℝ)))^m := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (r/(m:ℝ))) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
theorem source_bound (C α : ℝ) (hC : 0 < C) (hα : 0 ≤ α) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j) (m : ℕ) (u : ℂ) :
    ‖approx C α b m u‖ ≤ realF C α b ‖u‖ := by
  unfold approx realF
  simp only [norm_mul,norm_pow,norm_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  have hp : ‖1 + (α : ℂ)*u/(m:ℂ)‖ ≤ 1+α*‖u‖/(m:ℝ) := by
    refine (norm_add_le _ _).trans ?_
    simp [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα]
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) hp m).trans (source_exp_bound (α*‖u‖) (by positivity) m)
  have hprd : (∏ j ∈ range m, ‖1 + (b j : ℂ)*u‖) ≤ prodR b ‖u‖ := by
    refine (prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ?_)).trans (source_prod_ge b hb hpos _ (norm_nonneg _) m)
    refine (norm_add_le _ _).trans ?_
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos j)]
  have hprod := source_prod_ge b hb hpos ‖u‖ (norm_nonneg _) 0
  simp at hprod
  gcongr
#print axioms source_realprod
#print axioms source_positive
#print axioms source_mono
#print axioms source_bound
end
end LeeYangEntireApprox

