import LeeYangSharpGaussianBelow
import LeeYangRadialEnergy
open MeasureTheory Finset
open scoped ENNReal
namespace LeeYangSharpDensityPi
open LeeYangSharpGaussianBelow LeeYangSharpMomentEndpoint LeeYangWeightGrowth LeeYangRadialEnergy
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}

theorem source_density_pi (b:ℝ) (hb:0<b) :
    Measure.pi (fun _ : V => gaussianTilt (n:=n) b) =
      (volume : Measure (V→Fin n→ℝ)).withDensity (fun x=>ENNReal.ofReal (Real.exp (-b*sqSize x))) := by
  letI : ∀ i : V, IsFiniteMeasure (gaussianTilt (n:=n) b) := fun _=>source_finite b hb
  apply Measure.pi_eq
  intro s hs
  classical
  let g := fun i : V => (s i).indicator (fun y:Fin n→ℝ=>Real.exp (-b*sqNorm y))
  have hg (i:V) : Integrable (g i) := (source_gaussian_integrable b hb).indicator (hs i)
  have hg0 (i:V) (y:Fin n→ℝ) : 0≤g i y := by
    unfold g
    by_cases h:y∈s i <;> simp [h,Real.exp_nonneg]
  have hp : Integrable (fun x:V→Fin n→ℝ=>∏i,g i (x i)) := Integrable.fintype_prod hg
  have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.pi (Set.to_countable _) (fun i _=>hs i)
  rw [withDensity_apply _ hrect,←lintegral_indicator hrect]
  have he : (Set.pi Set.univ s).indicator (fun x:V→Fin n→ℝ=>ENNReal.ofReal (Real.exp (-b*sqSize x))) =
      fun x=>ENNReal.ofReal (∏i,g i (x i)) := by
    funext x
    by_cases hx : x∈Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      congr 1
      unfold sqSize
      rw [mul_sum,Real.exp_sum]
      apply prod_congr rfl
      intro i _
      rw [show g i (x i)=Real.exp (-b*sqNorm (x i)) by
        exact Set.indicator_of_mem (hx i (Set.mem_univ _)) _]
      rfl
    · rw [Set.indicator_of_notMem hx]
      have ht : ∃ i, x i∉s i := by
        simpa [Set.mem_pi] using hx
      obtain ⟨i,hi⟩:=ht
      rw [prod_eq_zero (mem_univ i) (show g i (x i)=0 from Set.indicator_of_notMem hi _),ENNReal.ofReal_zero]
  rw [he,←ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ (fun x=>prod_nonneg (fun i _=>hg0 i (x i))))]
  rw [integral_fintype_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (hg0 i))]
  apply prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hg i) (ae_of_all _ (hg0 i))]
  unfold gaussianTilt
  rw [withDensity_apply _ (hs i),←lintegral_indicator (hs i)]
  congr 1
  funext y
  by_cases hy:y∈s i
  · simp [g,hy]
  · simp [g,hy]
#print axioms source_density_pi
end
end LeeYangSharpDensityPi
