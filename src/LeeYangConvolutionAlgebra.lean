import LeeYangGaussianWeight
open Finset
namespace LeeYangConvolutionAlgebra
open LeeYangEdge LeeYangGaussianWeight
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
abbrev Clone (m : V → ℕ) := Σ i : V, Fin (m i)
def collapse (m : V → ℕ) (y : Clone m → Fin n → ℝ) (i : V) (a : Fin n) := ∑ k : Fin (m i), y ⟨i,k⟩ a
def liftJ (m : V → ℕ) (J : V → V → Fin n → ℝ) (a b : Clone m) := J a.1 b.1
def liftH (m : V → ℕ) (h : V → Fin n → ℂ) (a : Clone m) := h a.1
def liftA (m : V → ℕ) (A : V → V → ℝ) (a b : Clone m) := A a.1 b.1
theorem source_weight (m : V → ℕ) (A : V → V → ℝ) (a : Clone m) :
    weight (liftA m A) a = 1/2 * ∑ j : V, (m j : ℝ) * A a.1 j := by
  simp [weight,liftA,Fintype.sum_sigma, nsmul_eq_mul]
theorem source_field (m : V → ℕ) (h : V → Fin n → ℂ) (y : Clone m → Fin n → ℝ) :
    (∑ a : Clone m, ∑ k : Fin n, liftH m h a k * (y a k : ℂ)) =
      ∑ i : V, ∑ k : Fin n, h i k * (collapse m y i k : ℂ) := by
  simp only [Fintype.sum_sigma,liftH,collapse,Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_comm
theorem source_energy (m : V → ℕ) (J : V → V → Fin n → ℝ) (y : Clone m → Fin n → ℝ) :
    U (liftJ m J) y = U J (collapse m y) := by
  unfold U
  congr 1
  simp only [Fintype.sum_sigma,liftJ,collapse,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs => arg 2; intro k; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
#print axioms source_weight
#print axioms source_field
#print axioms source_energy
end
end LeeYangConvolutionAlgebra

