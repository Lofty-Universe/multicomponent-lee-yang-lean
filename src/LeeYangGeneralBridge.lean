import LeeYangBridgeIntegral
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace LeeYangGeneralBridge
open LeeYangBridge LeeYangBridgeIntegral LeeYangGaussianMGF LeeYangGaussianSource LeeYangGaussianWeight LeeYangEdge LeeYangAverageEntire
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The real partition integrability condition of the new manuscript, (ii).
Use Integrable rather than the totalized real Bochner integral. -/
def RealPartitionFinite (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ) : Prop :=
  ∀ h : V→Fin n→ℝ, Integrable (fun x : V→Fin n→ℝ =>
    Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) (Measure.pi ν)

/-- Equivalence with the nonnegative extended integral being genuinely finite. -/
theorem source_real_finite_iff (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ) :
    RealPartitionFinite ν J ↔ ∀ h : V→Fin n→ℝ,
      (∫⁻ x : V→Fin n→ℝ, ENNReal.ofReal (Real.exp (U J x+
        (hdot (fun i a=>(h i a:ℂ)) x).re)) ∂Measure.pi ν) ≠ ∞ := by
  unfold RealPartitionFinite
  apply forall_congr'
  intro h
  symm
  apply lintegral_ofReal_ne_top_iff_integrable
  · exact (show Continuous (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) by unfold U hdot; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun x => (Real.exp_pos _).le)

theorem source_hdot_re (h : V→Fin n→ℂ) (x : V→Fin n→ℝ) :
    (hdot h x).re = (hdot (fun i a=>((h i a).re:ℂ)) x).re := by
  unfold hdot
  simp [Complex.re_sum, Complex.mul_re]

theorem source_complex_integrable (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ)
    (hreal : RealPartitionFinite ν J) (h : V→Fin n→ℂ) :
    Integrable (fun x : V→Fin n→ℝ => Real.exp (U J x+(hdot h x).re)) (Measure.pi ν) := by
  simpa only [←source_hdot_re h] using hreal (fun i a => (h i a).re)

/-- Absolute integrability on the joint spin--Gaussian measure (new manuscript, eq:bridge). -/
theorem source_joint (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hreal : RealPartitionFinite ν J) (h : V→Fin n→ℂ) :
    Integrable (Function.uncurry (fun x G => integrand A J h G x)) ((Measure.pi ν).prod standard) := by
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
  refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun x=>(source_norm A J hSym hA hJ h x).1),?_⟩
  simp_rw [(source_norm A J hSym hA hJ h _).2]
  exact source_complex_integrable ν J hreal h

/-- The absolute integral identity on page 3, with validated joint integrability. -/
theorem source_absolute_identity (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hreal : RealPartitionFinite ν J) (h : V→Fin n→ℂ) :
    (∫ G : Idx V n→ℝ, ∫ x, ‖integrand A J h G x‖ ∂Measure.pi ν ∂standard) =
      ∫ x, Real.exp (U J x+(hdot (fun i a=>((h i a).re:ℂ)) x).re) ∂Measure.pi ν := by
  letI : IsProbabilityMeasure (standard (I:=Idx V n)) := source_prob
  have hj := (source_joint A J hSym hA hJ ν hreal h).norm
  have hj' : Integrable (Function.uncurry (fun x G => ‖integrand A J h G x‖)) ((Measure.pi ν).prod standard) := hj
  rw [←integral_integral_swap hj']
  simp_rw [(source_norm A J hSym hA hJ h _).2, source_hdot_re h]

/-- The manuscript's bridge, with no interaction-dependent Gaussian-moment assumption. -/
theorem source_bridge_general (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hreal : RealPartitionFinite ν J) (h : V→Fin n→ℂ) :
    partition ν J h=∫G:Idx V n→ℝ,∏i:V,Phi ν A i (fun a=>h i a+(field A J G i a:ℂ)) ∂standard :=
  source_bridge A J hSym hA hJ h ν (source_complex_integrable ν J hreal h)

theorem source_real_average (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (hreal : RealPartitionFinite ν J)
    (C α : V→ℝ) (b : V→ℕ→ℝ) (hC : ∀ i,0<C i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hPhi : ∀ i (z:Fin n→ℂ), Phi ν A i z = LeeYangEntireApprox.complexF (C i) (α i) (b i) (LeeYangSignMajorant.q z)) :
    ∀ h : V→Fin n→ℝ, Integrable (fun G : Idx V n→ℝ=>fR C α b (field A J G+h)) standard :=
  fun h => source_real_integrable A J hSym hA hJ h ν (hreal h) C α b hC hb hpos hPhi

#print axioms source_real_finite_iff
#print axioms source_hdot_re
#print axioms source_complex_integrable
#print axioms source_joint
#print axioms source_absolute_identity
#print axioms source_bridge_general
#print axioms source_real_average
end
end LeeYangGeneralBridge
