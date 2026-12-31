import Mathlib.Analysis.Complex.Basic
import LeeYangGaussianSource
open Finset
namespace LeeYangSignMajorant
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
def q (z : I → ℂ) : ℂ := ∑ a, z a ^ 2
def sign (x : ℝ) : Bool := decide (0 ≤ x)
def shift (H : ℝ) (X : V → I → ℝ) (τ : V → I → Bool) (i : V) (a : I) : ℝ := X i a + H * (if τ i a then 1 else -1)
theorem source_shift (H x : ℝ) (hH : 0 ≤ H) :
    (x + H * (if sign x then 1 else -1)) ^ 2 = (|x|+H)^2 := by
  unfold sign
  by_cases h : 0 ≤ x
  · simp [h,abs_of_nonneg h]
  · simp only [decide_eq_false h, Bool.false_eq_true, if_false, mul_neg, mul_one, abs_of_neg (lt_of_not_ge h)]
    ring
theorem source_q (H : ℝ) (hH : 0 ≤ H) (X : V → I → ℝ) (z : V → I → ℂ) (hz : ∀ i a, ‖z i a‖ ≤ H) (i : V) :
    ‖q (fun a => z i a + X i a)‖ ≤ ∑ a, (shift H X (fun i a => sign (X i a)) i a)^2 := by
  unfold q
  refine (norm_sum_le _ _).trans (sum_le_sum (fun a _ => ?_))
  rw [norm_pow]
  unfold shift
  rw [source_shift H _ hH]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    ‖z i a + (X i a : ℂ)‖ ≤ ‖z i a‖ + ‖(X i a : ℂ)‖ := norm_add_le _ _
    _ ≤ |X i a| + H := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz i a]
theorem source_majorant (H : ℝ) (hH : 0 ≤ H) (X : V → I → ℝ) (z : V → I → ℂ)
    (hz : ∀ i a, ‖z i a‖ ≤ H) (F : V → ℝ → ℝ) (Fm : V → ℂ → ℂ)
    (hF : ∀ i, Monotone (F i)) (hpos : ∀ i t, 0 ≤ t → 0 ≤ F i t)
    (hb : ∀ i u, ‖Fm i u‖ ≤ F i ‖u‖) :
    ‖∏ i, Fm i (q (fun a => z i a + X i a))‖ ≤
      ∑ τ : V → I → Bool, ∏ i, F i (∑ a, (shift H X τ i a)^2) := by
  classical
  rw [norm_prod]
  have h := prod_le_prod (fun i (_ : i ∈ univ) => norm_nonneg (Fm i (q (fun a => z i a + X i a)))) (fun i _ => (hb i _).trans (hF i (source_q H hH X z hz i)))
  exact h.trans (single_le_sum (f := fun τ : V → I → Bool => ∏ i, F i (∑ a, (shift H X τ i a)^2))
    (fun τ _ => prod_nonneg (fun i _ => hpos i _ (sum_nonneg (fun a _ => sq_nonneg _)))) (mem_univ _))
#print axioms source_q
#print axioms source_majorant
end
end LeeYangSignMajorant

