import LeeYangActualOperator
import LeeYangApproxSpin
import LeeYangAverageDCT
open MeasureTheory Filter Set Finset
namespace LeeYangAveragePoly
open LeeYangAverageEntire LeeYangAverageDCT LeeYangLineDeriv LeeYangComplexLine LeeYangEdgeDirection LeeYangGaussianSource LeeYangGaussianMGF
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def invC (a0 : Fin n) (h : Pos V n→ℂ) (i : Pos V n) : ℂ := (if i.2=a0 then Complex.I else 1)*h i
theorem source_inv (a0 : Fin n) (h : Pos V n→ℂ) : LeeYangSpinPoly.T a0 (invC a0 h) = h := by
  funext i
  unfold LeeYangSpinPoly.T invC
  by_cases hi : i.2=a0 <;> simp [hi,←mul_assoc,Complex.I_sq]
theorem source_eval_diff (p : Poly (ι:=Pos V n)) : Differentiable ℂ (fun h : Pos V n→ℂ=>evalC h p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp_rw [source_eval_C]; fun_prop
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul,source_eval_X]; exact hp.mul (by fun_prop)
def law (A : V→V→ℝ) (J : V→V→Fin n→ℝ) : Measure (V→Fin n→ℝ) := Measure.map (field A J) standard
theorem source_field_cont (A : V→V→ℝ) (J : V→V→Fin n→ℝ) : Continuous (field A J) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro a
  unfold field
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases hi:k=i
  · by_cases hj:k=j
    · simp only [if_pos hi,if_pos hj]; fun_prop
    · simp only [if_pos hi,if_neg hj]; fun_prop
  · by_cases hj:k=j
    · simp only [if_neg hi,if_pos hj]; fun_prop
    · simp only [if_neg hi,if_neg hj]; fun_prop
theorem source_mean_eval (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    {I:Type}[Fintype I] (site : I→V) (b : I→ℝ) (C0 : ℝ) (h:Pos V n→ℂ) :
    (∫ G:Idx V n→ℝ,LeeYangSpinPoly.f site b C0 (fun i=>h i+(field A J G i.1 i.2:ℂ)) ∂standard) =
      evalC (invC a0 h) (LeeYangActualOperator.edgeSeq ((LeeYangSpinPoly.P a0 site b C0).totalDegree/2) a0 A J (Fintype.equivFin (V×V)).symm (LeeYangSpinPoly.P a0 site b C0)) := by
  have he := LeeYangActualOperator.source_spin ((LeeYangSpinPoly.P a0 site b C0).totalDegree/2) a0 A J hA hFirst (Fintype.equivFin (V×V)).symm site b C0 (by omega) (invC a0 h)
  rw [source_inv a0 h] at he
  exact he
theorem source_poly_diff (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    {I:Type}[Fintype I] (site : I→V) (b : I→ℝ) (C0 : ℝ) :
    Differentiable ℂ (fun h : Pos V n→ℂ=>∫ G:Idx V n→ℝ,LeeYangSpinPoly.f site b C0 (fun i=>h i+(field A J G i.1 i.2:ℂ)) ∂standard) := by
  let p := LeeYangActualOperator.edgeSeq ((LeeYangSpinPoly.P a0 site b C0).totalDegree/2) a0 A J (Fintype.equivFin (V×V)).symm (LeeYangSpinPoly.P a0 site b C0)
  have he : (fun h : Pos V n→ℂ=>∫ G:Idx V n→ℝ,LeeYangSpinPoly.f site b C0 (fun i=>h i+(field A J G i.1 i.2:ℂ)) ∂standard) = (fun h=>evalC (invC a0 h) p) := funext (source_mean_eval a0 A J hA hFirst site b C0)
  rw [he]
  have hInv : Differentiable ℂ (invC a0 (V:=V)) := by
    apply differentiable_pi.mpr
    intro i
    unfold invC
    by_cases hi:i.2=a0 <;> simp [hi] <;> fun_prop
  exact (source_eval_diff p).comp hInv
theorem source_meanM (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (C α : V→ℝ) (b : V→ℕ→ℝ) (m : ℕ) :
    Differentiable ℂ (meanM (law A J) C α b m) := by
  have he (h : V→Fin n→ℂ) : meanM (law A J) C α b m h =
      ∫ G:Idx V n→ℝ,LeeYangSpinPoly.f (fun j : LeeYangApproxSpin.Idx V m=>j.1) (LeeYangApproxSpin.coeff α b m) (∏ i,C i)
      (fun i=>h i.1 i.2+(field A J G i.1 i.2:ℂ)) ∂standard := by
    unfold meanM law
    have hcont : Continuous (fun X : V→Fin n→ℝ=>fM C α b m (addX h X)) := (source_fM_cont C α b m).comp (by unfold addX;fun_prop)
    rw [integral_map (source_field_cont A J).measurable.aemeasurable hcont.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun G=> LeeYangApproxSpin.source_product C α b m (addX h (field A J G)))
  have hfun : meanM (law A J) C α b m = _ := funext he
  rw [hfun]
  exact (source_poly_diff a0 A J hA hFirst _ _ _).comp (by fun_prop : Differentiable ℂ (fun h : V→Fin n→ℂ=>fun i : Pos V n=>h i.1 i.2))
#print axioms source_mean_eval
#print axioms source_poly_diff
#print axioms source_meanM
end
end LeeYangAveragePoly

