import LeeYangBridge
import LeeYangAverageEntire
open MeasureTheory ProbabilityTheory Finset
namespace LeeYangBridgeIntegral
open LeeYangBridge LeeYangGaussianMGF LeeYangGaussianSource LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
theorem source_prod_integrable (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (h : V→Fin n→ℂ) (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hInt : Integrable (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν)) :
    Integrable (fun G : Idx V n→ℝ => ∏ i,Phi ν A i (fun a=>h i a+(field A J G i a:ℂ))) standard := by
  letI : IsProbabilityMeasure (standard (I:=Idx V n)) := source_prob
  have hMeas:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>integrand A J h w.2 w.1):=by
    unfold integrand hdot wnorm linear dot normSq weight
    apply Complex.continuous_exp.comp
    have hA0:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>∑ i:V,∑a:Fin n,h i a*(w.1 i a:ℂ)):=by fun_prop
    have hN0:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>∑ i:V,(1/2*∑j:V,A i j)*dot (w.1 i) (w.1 i)):=by unfold dot;fun_prop
    apply (hA0.sub (Complex.continuous_ofReal.comp hN0)).add
    apply Complex.continuous_ofReal.comp
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro a ha
    exact ((source_field_cont A J i a).comp continuous_snd).mul (by fun_prop)
  have hIntegrable:Integrable (Function.uncurry (fun x G=>integrand A J h G x)) ((Measure.pi ν).prod standard):=by
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun x=>(source_norm A J hSym hA hJ h x).1),?_⟩
    simp_rw [(source_norm A J hSym hA hJ h _).2]
    exact hInt
  have hI := hIntegrable.integral_prod_right
  change Integrable (fun G : Idx V n→ℝ=>∫ x, integrand A J h G x ∂Measure.pi ν) standard at hI
  simp_rw [source_product A J h _ ν] at hI
  exact hI
theorem source_real_integrable (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (h : V→Fin n→ℝ) (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hInt : Integrable (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) (Measure.pi ν))
    (C α : V→ℝ) (b : V→ℕ→ℝ) (hC : ∀ i,0<C i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPhi : ∀ i (z:Fin n→ℂ), Phi ν A i z = LeeYangEntireApprox.complexF (C i) (α i) (b i) (LeeYangSignMajorant.q z)) :
    Integrable (fun G : Idx V n→ℝ=>LeeYangAverageEntire.fR C α b (field A J G+h)) standard := by
  have hi := source_prod_integrable A J hSym hA hJ (fun i a=>(h i a:ℂ)) ν hInt
  simp_rw [hPhi] at hi
  have he (G : Idx V n→ℝ) : (∏ i,LeeYangEntireApprox.complexF (C i) (α i) (b i)
      (LeeYangSignMajorant.q (fun a=>(h i a:ℂ)+(field A J G i a:ℂ)))) =
      (LeeYangAverageEntire.fR C α b (field A J G+h):ℂ) := by
    have hh := LeeYangAverageEntire.source_real_value C α b hb hpos (field A J G+h)
    simpa [LeeYangAverageEntire.fC,Complex.ofReal_add,Pi.add_apply, add_comm] using hh
  simp_rw [he] at hi
  have hn := hi.norm
  simp_rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (LeeYangAverageEntire.source_real_positive C α b hC hb hpos _)] at hn
  exact hn
#print axioms source_prod_integrable
#print axioms source_real_integrable
end
end LeeYangBridgeIntegral
