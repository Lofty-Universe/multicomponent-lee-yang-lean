import LeeYangUnweightBridge
import LeeYangAverageSource
import LeeYangAxisSeries
import LeeYangRadialDirection
open MeasureTheory Finset
namespace LeeYangWeightDown
open LeeYangUnweightBridge LeeYangWeightGrowth LeeYangWeightTransform LeeYangAverageSource LeeYangAverageOriginal LeeYangAverageEntire LeeYangAxisSeries LeeYangEntireApprox LeeYangEntireApproxJoin LeeYangRadialDirection LeeYangGaussianSource LeeYangGaussianMGF
noncomputable section
variable {n : ℕ}
theorem source_down_from_class (μ : Measure (Fin n→ℝ)) [SigmaFinite μ] (hRad : radial μ)
    (δ c b : ℝ) (hδ : 0<δ) (hb : 0≤b) (hcb : b≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n)
    (C α : ℝ) (B : ℕ→ℝ) (hC : 0<C) (hα : 0≤α) (hB : Summable B) (hpos : ∀ j,0≤B j)
    (hPhi : ∀ h,phi μ c h = complexF C α B (LeeYangSignMajorant.q h)) :
    ∀ t : ℂ,t.re≠0→transform μ a0 b t ≠ 0 := by
  have hr (h : Unit→Fin n→ℝ) : Integrable (fun G:Idx Unit n→ℝ=>fR (fun _=>C) (fun _=>α) (fun _=>B) (field (A c b) (J c b) G+h)) standard := by
    have hi := (source_unweight μ δ c b hδ hb hcb hMom (fun a=>(h () a:ℂ))).2
    simp_rw [hPhi] at hi
    have he (G:Idx Unit n→ℝ) : complexF C α B (LeeYangSignMajorant.q (fun a=>(h () a:ℂ)+(X c b G a:ℂ))) =
      (fR (fun _ : Unit=>C) (fun _=>α) (fun _=>B) (field (A c b) (J c b) G+h):ℂ) := by
      have hh := source_real_value (fun _ : Unit=>C) (fun _=>α) (fun _=>B) (fun _=>hB) (fun _=>hpos) (field (A c b) (J c b) G+h)
      simpa [fC,X,Complex.ofReal_add,Pi.add_apply,add_comm] using hh
    simp_rw [he] at hi
    have hn := hi.norm
    simp_rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (source_real_positive (fun _ : Unit=>C) (fun _=>α) (fun _=>B) (fun _=>hC) (fun _=>hB) (fun _=>hpos) _)] at hn
    exact hn
  have hAvg := source_avg a0 (A c b) (J c b) (fun _ _=>sub_nonneg.mpr hcb) (fun _ _ _=>abs_of_nonneg (sub_nonneg.mpr hcb) |>.le) (fun _ _=>rfl)
    (fun _=>C) (fun _=>α) (fun _=>B) (fun _=>hC) (fun _=>hα) (fun _=>hB) (fun _=>hpos) hr
  have hplus (t:ℂ) (ht:0<t.re) : transform μ a0 b t ≠ 0 := by
    let h : Unit→Fin n→ℂ := fun _ a=>if a=a0 then t else 0
    have hD : h∈D (V:=Unit) a0 := by
      intro i
      have he : (∑ a∈univ.erase a0, ((h i a).im)^2)=0 := by
        apply sum_eq_zero
        intro a ha
        simp [h,(mem_erase.mp ha).1]
      simp [he,h,ht]
    rw [←source_axis_eq μ a0 b t]
    have he := (source_unweight μ δ c b hδ hb hcb hMom (h ())).1
    rw [he]
    simp_rw [hPhi]
    have hN := hAvg.2 h hD
    simp only [fC,Fintype.prod_unique] at hN
    exact hN
  intro t ht
  rcases lt_or_gt_of_ne (Ne.symm ht) with h|h
  · exact hplus t h
  · rw [←LeeYangAxisSeries.source_even μ (LeeYangRadialDirection.source_even μ hRad) a0 b t]
    apply hplus
    simp
    linarith
#print axioms source_down_from_class
end
end LeeYangWeightDown
