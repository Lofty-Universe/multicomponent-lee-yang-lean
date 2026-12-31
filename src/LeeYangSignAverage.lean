import LeeYangGaussianWeight
open Finset
namespace LeeYangSignAverage
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def eps (b : Bool) : ℝ := if b then 1 else -1
def flip (i : I) : (I → Bool) ≃ (I → Bool) :=
  Equiv.piCongrRight (fun j => if j = i then Equiv.swap true false else Equiv.refl Bool)
theorem eps_sq (b : Bool) : eps b * eps b = 1 := by cases b <;> norm_num [eps]
theorem source_flip (i j : I) (t : I → Bool) :
    eps (flip i t j) = if j = i then -eps (t j) else eps (t j) := by
  unfold flip
  simp only [Equiv.piCongrRight_apply]
  split <;> rename_i h
  · subst j
    cases ht : t i <;> simp [eps,ht,Equiv.swap_apply_def]
  · simp [h]
theorem source_cross (i j : I) :
    ∑ t : I → Bool, eps (t i) * eps (t j) = if i = j then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [eps_sq]
  · rw [if_neg h]
    have he := (flip i).sum_comp (fun t : I → Bool => eps (t i)*eps (t j))
    simp only [Function.comp_apply,source_flip,if_true,if_neg (Ne.symm h), neg_mul, sum_neg_distrib] at he
    linarith
theorem source_square (s : Finset I) (x : I → ℝ) :
    ∑ t : I → Bool, (∑ i ∈ s, eps (t i) * x i)^2 =
      (Fintype.card (I → Bool) : ℝ) * ∑ i ∈ s, x i^2 := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, (∑ t : I → Bool, eps (t i) * eps (t j)) * (x i * x j) := by
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]
      apply sum_congr rfl
      intro t ht
      ring
    _ = _ := by
      simp_rw [source_cross]
      rw [sum_eq_single i]
      · simp
      · intro j hj hn; simp [Ne.symm hn]
      · simp [hi]
#print axioms source_cross
#print axioms source_square
end
end LeeYangSignAverage
