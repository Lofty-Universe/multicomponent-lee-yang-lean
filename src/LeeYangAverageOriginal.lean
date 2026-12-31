import LeeYangAveragePoly
import LeeYangFrechetLimit
import LeeYangAverageLimit
open MeasureTheory Filter Set Finset
open scoped Topology
namespace LeeYangAverageOriginal
open LeeYangAverageEntire LeeYangAverageDCT LeeYangAveragePoly LeeYangGaussianSource LeeYangGaussianMGF LeeYangEdgeDirection
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def D (a0 : Fin n) : Set (V→Fin n→ℂ) := {h | ∀ i:V, Real.sqrt (∑ a ∈ univ.erase a0, ((h i a).im)^2) < (h i a0).re}
theorem source_open (a0 : Fin n) : IsOpen (D (V:=V) a0) := by
  unfold D
  have he : {h : V→Fin n→ℂ | ∀ i : V, Real.sqrt (∑ a ∈ univ.erase a0, ((h i a).im)^2) < (h i a0).re} =
      ⋂ i : V, {h : V→Fin n→ℂ | Real.sqrt (∑ a ∈ univ.erase a0, ((h i a).im)^2) < (h i a0).re} := by ext h; simp
  rw [he]
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt (by fun_prop) (by fun_prop))
theorem source_avg_from_poly (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a, |J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (C α : V→ℝ) (b : V→ℕ→ℝ) (hC : ∀ i,0<C i) (hα : ∀ i,0≤α i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPoly : ∀ m (h : V→Fin n→ℂ), h∈D (V:=V) a0 → (∫ G:Idx V n→ℝ,LeeYangSpinPoly.f (fun j : LeeYangApproxSpin.Idx V m=>j.1) (LeeYangApproxSpin.coeff α b m) (∏ i,C i) (fun i=>h i.1 i.2+(field A J G i.1 i.2:ℂ)) ∂standard)≠0)
    (hreal : ∀ h : V→Fin n→ℝ, Integrable (fun G : Idx V n→ℝ => fR C α b (field A J G+h)) standard) :
    Differentiable ℂ (fun h : V→Fin n→ℂ => ∫ G:Idx V n→ℝ, fC C α b (addX h (field A J G)) ∂standard) ∧
      ∀ h∈D (V:=V) a0, (∫ G:Idx V n→ℝ,fC C α b (addX h (field A J G)) ∂standard) ≠ 0 := by
  letI : IsProbabilityMeasure (standard (I:=Idx V n)) := source_prob
  let μ := law A J
  haveI : IsProbabilityMeasure μ := by
    unfold μ law
    exact Measure.isProbabilityMeasure_map (source_field_cont A J).measurable.aemeasurable
  have hR (h : V→Fin n→ℝ) : Integrable (fun X : V→Fin n→ℝ => fR C α b (X+h)) μ := by
    have he (X : V→Fin n→ℝ) : (fR C α b (X+h):ℂ)=fC C α b (fun i a=>((X+h) i a:ℂ)) := (source_real_value C α b hb hpos _).symm
    have hm : AEStronglyMeasurable (fun X : V→Fin n→ℝ => fR C α b (X+h)) μ := by
      have hct : Continuous (fun X : V→Fin n→ℝ=>fC C α b (fun i a=>((X+h) i a:ℂ))) := (source_fC_cont C α b hb hpos).comp (by fun_prop)
      have heq : (fun X : V→Fin n→ℝ=>fR C α b (X+h)) = (fun X=>(fC C α b (fun i a=>((X+h) i a:ℂ))).re) := by funext X; rw [←he];rfl
      rw [heq]
      exact (Complex.continuous_re.comp hct).aestronglyMeasurable
    exact (integrable_map_measure hm (source_field_cont A J).measurable.aemeasurable).mpr (hreal h)
  have hP : ∀ m,Differentiable ℂ (meanM μ C α b m) := source_meanM a0 A J hA hFirst C α b
  have hlim := source_mean_loc μ C α b hC hα hb hpos hR
  have h0 : meanC μ C α b 0 ≠ 0 := by
    have he : (fun i a=>(((0 : V→Fin n→ℝ) i a):ℂ)) = (0 : V→Fin n→ℂ) := by funext i a; simp
    rw [←he]
    exact source_nonzero μ C α b hC hb hpos hR (0 : V→Fin n→ℝ)
  have hPNZ : ∀ m h,h∈D (V:=V) a0→meanM μ C α b m h≠0 := by
    intro m h hh
    have he : meanM μ C α b m h =
      ∫ G:Idx V n→ℝ,LeeYangSpinPoly.f (fun j : LeeYangApproxSpin.Idx V m=>j.1) (LeeYangApproxSpin.coeff α b m) (∏ i,C i)
      (fun i=>h i.1 i.2+(field A J G i.1 i.2:ℂ)) ∂standard := by
      unfold μ law meanM
      have hct : Continuous (fun X : V→Fin n→ℝ=>fM C α b m (addX h X)) := (source_fM_cont C α b m).comp (by unfold addX;fun_prop)
      rw [integral_map (source_field_cont A J).measurable.aemeasurable hct.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ (fun G=>LeeYangApproxSpin.source_product C α b m (addX h (field A J G))))
    rw [he]
    exact hPoly m h hh
  have hNZ := LeeYangAverageLimit.source_nonvanishing (meanM μ C α b) (meanC μ C α b) hP hlim (D a0) (source_open a0) hPNZ h0
  have hDiff := LeeYangFrechetLimit.source_entire _ _ hP hlim
  have he : meanC μ C α b = (fun h : V→Fin n→ℂ=>∫ G:Idx V n→ℝ,fC C α b (addX h (field A J G)) ∂standard) := by
    funext h
    unfold μ law meanC
    have hct : Continuous (fun X : V→Fin n→ℝ=>fC C α b (addX h X)) := (source_fC_cont C α b hb hpos).comp (by unfold addX;fun_prop)
    exact integral_map (source_field_cont A J).measurable.aemeasurable hct.aestronglyMeasurable
  rw [he] at hNZ hDiff
  exact ⟨hDiff,hNZ⟩
#print axioms source_avg_from_poly
end
end LeeYangAverageOriginal
