import LeeYangAverageEntire
import LeeYangSpinPoly
open Finset
namespace LeeYangApproxSpin
open LeeYangEntireApprox LeeYangAverageEntire
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
abbrev Idx (V : Type) (m : ℕ) := Σ i : V, Fin m ⊕ Fin m
def coeff (A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) (j : Idx V m) : ℝ :=
  match j.2 with
  | Sum.inl _ => A j.1/m
  | Sum.inr k => b j.1 k
theorem source_coeff_nonneg (A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) (hA : ∀ i,0≤A i) (hb : ∀ i j,0≤b i j) (j : Idx V m) :
    0 ≤ coeff A b m j := by
  rcases j with ⟨i,k⟩
  cases k with
  | inl k => exact div_nonneg (hA i) (Nat.cast_nonneg m)
  | inr k => exact hb i k
theorem source_product (C A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) (h : V → Fin n → ℂ) :
    fM C A b m h = LeeYangSpinPoly.f (fun j : Idx V m => j.1) (coeff A b m) (∏ i, C i) (fun z=>h z.1 z.2) := by
  unfold fM approx LeeYangSpinPoly.f
  simp only [Fintype.prod_sigma,Fintype.prod_sum_type,coeff,Complex.ofReal_div,Complex.ofReal_natCast,
    LeeYangSpinPoly.q,LeeYangSignMajorant.q,Complex.ofReal_prod]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have he : (∏ x : Fin m, (1 + (b i (x:ℕ):ℂ)*∑ a, h i a^2)) = ∏ x ∈ range m, (1 + (b i x:ℂ)*∑ a,h i a^2) :=
    Fin.prod_univ_eq_prod_range (fun x : ℕ => 1 + (b i x:ℂ)*∑ a,h i a^2) m
  rw [he]
  ring
#print axioms source_coeff_nonneg
#print axioms source_product
end
end LeeYangApproxSpin
