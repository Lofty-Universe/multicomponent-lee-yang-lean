import LeeYangConvolutionSigns
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.Lattice
open MeasureTheory Finset
namespace LeeYangConvolutionMoment
open LeeYangConvolutionAlgebra LeeYangConvolutionSigns LeeYangSignAverage
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
abbrev Y (m : V → ℕ) := Clone m → Fin n → ℝ
def signMap (m : V → ℕ) (s : Clone m → Bool) (y : Y (n:=n) m) : Y (n:=n) m := fun v a => eps (s v) * y v a
theorem source_square_cont (m : V → ℕ) (s : Clone m → Bool) : Continuous (fun y : Y (n:=n) m => square m y s) := by unfold square; fun_prop
theorem source_max_cont (m : V → ℕ) : Continuous (maxSq (n:=n) m) := by
  unfold maxSq
  exact Continuous.finset_sup'_apply _ (fun s _ => source_square_cont m s)
theorem source_sign_preserving (m : V → ℕ) (μ : Clone m → Measure (Fin n → ℝ)) [∀ v, IsProbabilityMeasure (μ v)]
    (hSym : ∀ v, MeasurePreserving (fun x : Fin n → ℝ => -x) (μ v) (μ v)) (s : Clone m → Bool) :
    MeasurePreserving (signMap (n:=n) m s) (Measure.pi μ) (Measure.pi μ) := by
  apply measurePreserving_pi μ μ (f := fun v x a => eps (s v) * x a)
  intro v
  cases hs : s v
  · have he : (fun x : Fin n→ℝ => fun a => eps false*x a) = (fun x => -x) := by funext x a; simp [eps]
    rw [he]
    exact hSym v
  · simp only [eps,hs,if_false,if_true,one_mul]
    exact MeasurePreserving.id _
theorem source_max_bound (m : V → ℕ) (β : ℝ) (y : Y (n:=n) m) :
    Real.exp (β*maxSq m y) ≤ ∑ s : Clone m → Bool, Real.exp (β*square m y s) := by
  unfold maxSq
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup' (show (univ : Finset (Clone m → Bool)).Nonempty from ⟨fun _=>true,mem_univ _⟩) (square m y)
  rw [he]
  exact single_le_sum (f:=fun t : Clone m→Bool => Real.exp (β*square m y t)) (fun t _ => (Real.exp_pos _).le) hs
theorem source_moment (m : V → ℕ) (μ : Measure (Y (n:=n) m)) (β : ℝ) (hβ : 0≤β)
    (hSym : ∀ s, MeasurePreserving (signMap (n:=n) m s) μ μ)
    (hMom : Integrable (fun y => Real.exp (β*∑ i:V,∑ a:Fin n,(collapse m y i a)^2)) μ) :
    Integrable (fun y => Real.exp (β*maxSq m y)) μ ∧
      (∫y, Real.exp (β*maxSq m y) ∂μ) ≤ (Fintype.card (Clone m → Bool):ℝ) * (∫y, Real.exp (β*∑ i:V,∑ a:Fin n,(collapse m y i a)^2) ∂μ) ∧
      Integrable (fun y => Real.exp (β*allSq m y)) μ := by
  let g := fun y : Y (n:=n) m => Real.exp (β*∑ i:V,∑ a:Fin n,(collapse m y i a)^2)
  have he (s : Clone m → Bool) : (fun y : Y (n:=n) m => Real.exp (β*square m y s)) = g ∘ signMap m s := rfl
  have hi (s : Clone m → Bool) : Integrable (fun y : Y (n:=n) m => Real.exp (β*square m y s)) μ := he s ▸ (hSym s).integrable_comp_of_integrable hMom
  have hsum : Integrable (fun y : Y (n:=n) m => ∑ s : Clone m → Bool,Real.exp (β*square m y s)) μ :=
    integrable_finsetSum _ (fun s _=>hi s)
  have hmax : Integrable (fun y : Y (n:=n) m => Real.exp (β*maxSq m y)) μ := hsum.mono' (by
    exact (Real.continuous_exp.comp (continuous_const.mul (source_max_cont m))).aestronglyMeasurable)
    (ae_of_all _ (fun y=>by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using source_max_bound m β y))
  refine ⟨hmax,?_,?_⟩
  · calc
      _ ≤ ∫ y, (∑ s : Clone m → Bool, Real.exp (β*square m y s)) ∂μ := integral_mono hmax hsum (source_max_bound m β)
      _ = _ := by
        rw [integral_finsetSum _ (fun s _=>hi s)]
        simp_rw [he]
        have heq (s : Clone m → Bool) : (∫ y, (g ∘ signMap m s) y ∂μ) = ∫ y, g y ∂μ := by
          calc
            _ = ∫ y, g y ∂μ.map (signMap m s) := (integral_map (hSym s).measurable.aemeasurable (by rw [(hSym s).map_eq]; exact hMom.aestronglyMeasurable)).symm
            _ = _ := by rw [(hSym s).map_eq]
        simp_rw [heq]
        simp [g,nsmul_eq_mul]
  · refine hmax.mono' ?_ (ae_of_all _ (fun y=>?_))
    · exact (show Continuous (fun y : Y (n:=n) m => Real.exp (β*allSq m y)) by unfold allSq; fun_prop).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (source_max m y).1 hβ)
#print axioms source_sign_preserving
#print axioms source_moment
end
end LeeYangConvolutionMoment
