import LeeYangConvolutionAlgebra
import LeeYangSignAverage
open Finset
namespace LeeYangConvolutionSigns
open LeeYangConvolutionAlgebra LeeYangSignAverage
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def square (m : V → ℕ) (y : Clone m → Fin n → ℝ) (s : Clone m → Bool) : ℝ :=
  ∑ i : V, ∑ a : Fin n, (∑ k : Fin (m i), eps (s ⟨i,k⟩) * y ⟨i,k⟩ a)^2
def allSq (m : V → ℕ) (y : Clone m → Fin n → ℝ) : ℝ := ∑ v : Clone m, ∑ a : Fin n, (y v a)^2
def maxSq (m : V → ℕ) (y : Clone m → Fin n → ℝ) : ℝ :=
  univ.sup' (show (univ : Finset (Clone m → Bool)).Nonempty from ⟨fun _=> true, mem_univ _⟩) (square m y)
theorem source_le_max (m : V → ℕ) (y : Clone m → Fin n → ℝ) (s : Clone m → Bool) :
    square m y s ≤ maxSq m y := le_sup' (square m y) (mem_univ s)
theorem source_average_one (m : V → ℕ) (y : Clone m → Fin n → ℝ) (i : V) (a : Fin n) :
    ∑ s : Clone m → Bool, (∑ k : Fin (m i), eps (s ⟨i,k⟩)*y ⟨i,k⟩ a)^2 =
      (Fintype.card (Clone m → Bool):ℝ) * ∑ k : Fin (m i), (y ⟨i,k⟩ a)^2 := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  calc
    _ = ∑ l : Fin (m i), (∑ s : Clone m → Bool, eps (s ⟨i,k⟩)*eps (s ⟨i,l⟩))*(y ⟨i,k⟩ a*y ⟨i,l⟩ a) := by
      apply sum_congr rfl
      intro l hl
      rw [sum_mul]
      apply sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      simp_rw [source_cross]
      rw [sum_eq_single k]
      · simp
      · intro l hl hne
        have h : (⟨i,k⟩ : Clone m) ≠ ⟨i,l⟩ := by intro he; exact hne (by simpa using he.symm)
        simp [h]
      · simp
theorem source_sum_sq (m : V → ℕ) (y : Clone m → Fin n → ℝ) :
    ∑ s : Clone m → Bool, square m y s = (Fintype.card (Clone m → Bool):ℝ)*allSq m y := by
  unfold square allSq
  rw [sum_comm,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [source_average_one]
  rw [←mul_sum,sum_comm]
theorem source_max (m : V → ℕ) (y : Clone m → Fin n → ℝ) :
    allSq m y ≤ maxSq m y ∧ (∑ i:V,∑ a:Fin n,(collapse m y i a)^2) ≤ maxSq m y := by
  constructor
  · have hs := sum_le_sum (s := (univ : Finset (Clone m → Bool))) (fun s _ => source_le_max m y s)
    rw [source_sum_sq] at hs
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    haveI : Nonempty (Clone m → Bool) := ⟨fun _=>true⟩
    exact le_of_mul_le_mul_left hs (by exact_mod_cast Fintype.card_pos)
  · have hs := source_le_max m y (fun _=>true)
    simpa [square,collapse,eps] using hs
#print axioms source_average_one
#print axioms source_sum_sq
#print axioms source_max
end
end LeeYangConvolutionSigns
