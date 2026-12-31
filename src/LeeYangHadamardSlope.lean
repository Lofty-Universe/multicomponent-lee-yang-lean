import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
open Finset
namespace LeeYangHadamardSlope
noncomputable section
def term (b u : ℝ) : ℝ := b^2*u/(1+b*u)
theorem source_term (b u : ℝ) (hb : 0 ≤ b) (hu : 0 < u) :
    b ≤ term b u + 1/u := by
  have hp : 0 < 1+b*u := by positivity
  unfold term
  have he : b - b^2*u/(1+b*u) = b/(1+b*u) := by field_simp; ring
  have hh : b/(1+b*u) ≤ 1/u := by
    apply (div_le_div_iff₀ hp hu).2
    linarith
  linarith
theorem source_summable (b : ℕ → ℝ) (hb : ∀ j,0≤b j) (d : ℝ)
    (hder : ∀ u > 0, ∀ s : Finset ℕ, ∑ j ∈ s, term (b j) u ≤ d) :
    Summable b ∧ ∑' j, b j ≤ d ∧ 0 ≤ d - ∑' j, b j := by
  have hbound : ∀ s : Finset ℕ, ∑ j ∈ s,b j ≤ d := by
    intro s
    by_contra! h
    let r := (∑ j ∈ s,b j)-d
    have hr : 0 < r := sub_pos.mpr h
    let u := ((s.card:ℝ)+1)/r
    have hu : 0 < u := by dsimp [u]; positivity
    have he : ∑ j ∈ s,b j ≤ d+(s.card:ℝ)/u := by
      calc
        _ ≤ ∑ j ∈ s, (term (b j) u+1/u) := sum_le_sum (fun j _ => source_term _ _ (hb j) hu)
        _ = (∑ j ∈ s,term (b j) u)+(s.card:ℝ)/u := by simp [sum_add_distrib,nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := add_le_add_left (hder u hu s) _
    have hsmall : (s.card:ℝ)/u < r := by
      apply (div_lt_iff₀ hu).2
      dsimp [u]
      rw [mul_div_cancel₀ _ hr.ne']
      linarith
    dsimp [r] at hsmall
    linarith
  have hs := summable_of_sum_le hb hbound
  have ht := Real.tsum_le_of_sum_le hb hbound
  exact ⟨hs,ht,sub_nonneg.mpr ht⟩
#print axioms source_term
#print axioms source_summable
end
end LeeYangHadamardSlope
