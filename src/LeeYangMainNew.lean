import LeeYangWeightClass
import LeeYangHadamardFinal
import LeeYangPartitionClass
open MeasureTheory Finset ENNReal
namespace LeeYangMainNew
open LeeYangBridge LeeYangGaussianWeight LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection
noncomputable section
set_option maxHeartbeats 400000
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}

/-- Extended nonnegative integral defining the real partition function.
Unlike the Bochner integral, this detects infinite integrals. -/
def realZ (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ) (h : V→Fin n→ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) ∂Measure.pi ν

/-- Hypothesis (ii) is exactly the integrability condition for every real field. -/
theorem source_real_finite_iff (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ) (h : V→Fin n→ℝ) :
    realZ ν J h < ∞ ↔ Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) (Measure.pi ν) := by
  let f := fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)
  have hc : Continuous f := by unfold f U hdot;fun_prop
  have hp : 0 ≤ᵐ[Measure.pi ν] f := ae_of_all _ (fun x=>Real.exp_nonneg _)
  constructor
  · intro hfin
    exact ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr hfin⟩
  · intro hi
    exact (hasFiniteIntegral_iff_ofReal hp).mp hi.hasFiniteIntegral

/-- The real part of the complex bilinear field term agrees with its real-field value. -/
theorem source_hdot_re (h:V→Fin n→ℂ) (x:V→Fin n→ℝ) :
    (hdot h x).re = (hdot (fun i a=>((h i a).re:ℂ)) x).re := by
  simp [hdot, Complex.re_sum, Complex.mul_re]

theorem source_complex_integrable (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ)
    (hreal : ∀ h:V→Fin n→ℝ, Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) (Measure.pi ν))
    (h : V→Fin n→ℂ) :
    Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν) := by
  simp_rw [source_hdot_re h]
  exact hreal (fun i a=>(h i a).re)

theorem source_absolute (ν : V→Measure (Fin n→ℝ)) (J : V→V→Fin n→ℝ)
    (hreal : ∀ h:V→Fin n→ℝ, realZ ν J h < ∞) (h : V→Fin n→ℂ) :
    Integrable (fun x:V→Fin n→ℝ=>Complex.exp ((U J x:ℂ)+hdot h x)) (Measure.pi ν) := by
  have hC:Continuous (fun x:V→Fin n→ℝ=>Complex.exp ((U J x:ℂ)+hdot h x)):=by unfold U hdot;fun_prop
  apply (integrable_norm_iff hC.aestronglyMeasurable).mp
  simp only [Complex.norm_exp,Complex.add_re,Complex.ofReal_re]
  exact source_complex_integrable ν J (fun g=>(source_real_finite_iff ν J g).mp (hreal g)) h

/-- Site Gaussian moment finiteness, stated as an actual extended integral. -/
theorem source_moment_iff (μ:Measure (Fin n→ℝ)) (δ:ℝ) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (δ*sqNorm x)) ∂μ) < ∞ ↔
      Integrable (fun x=>Real.exp (δ*sqNorm x)) μ := by
  have hc : Continuous (fun x:Fin n→ℝ=>Real.exp (δ*sqNorm x)) := by unfold sqNorm;fun_prop
  have hp : 0 ≤ᵐ[μ] (fun x=>Real.exp (δ*sqNorm x)) := ae_of_all _ (fun x=>Real.exp_nonneg _)
  constructor
  · intro hfin
    exact ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr hfin⟩
  · intro hi
    exact (hasFiniteIntegral_iff_ofReal hp).mp hi.hasFiniteIntegral

/-- The form of Theorem 1 used in subsequent corollaries: integrability is
equivalent to the displayed finite positive integrals. No operator-norm
moment bound is required. -/
theorem source_main_integrable (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (hFirst : ∀ i j,J i j a0=A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)] (hν:∀ i,ν i≠0) (hRad:∀ i,radial (ν i))
    (δ:ℝ) (hδ:0<δ) (hMom:∀i,Integrable (fun x=>Real.exp (δ*sqNorm x)) (ν i))
    (hreal : ∀ h : V→Fin n→ℝ, Integrable (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot (fun i a=>(h i a:ℂ)) x).re)) (Measure.pi ν))
    (hLY:∀ i,∀t:ℂ,t.re≠0→transform (ν i) a0 (weight A i) t≠0) :
    Differentiable ℂ (partition ν J) ∧ ∀ h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν J h≠0 := by
  have hC (i:V):0≤weight A i:=by
    unfold weight
    exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>hA i j))
  have hf (i:V) := LeeYangWeightClass.source_class LeeYangHadamardFinal.source_order_one (ν i) (hν i) (hRad i) δ (weight A i) hδ (hC i) (hMom i) a0 (hLY i)
  choose C α b hCp hαp hb hpos hPhi using hf
  apply LeeYangPartitionClass.source_partition a0 A J hSym hA hJ hFirst ν
    (source_complex_integrable ν J hreal) C α b hCp hαp hb hpos
  intro i z
  have he:Phi ν A i z = phi (ν i) (weight A i) z:=by
    unfold Phi phi full normSq LeeYangEdge.dot sqNorm
    simp only [pow_two]
  rw [he,hPhi]

/-- Original hypotheses (i),(ii),(iii) stated with actual finite extended
integrals, rather than a Bochner comparison that could hold by default. -/
theorem source_main (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (hFirst : ∀ i j,J i j a0=A i j)
    (ν : V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)] (hν:∀ i,ν i≠0) (hRad:∀ i,radial (ν i))
    (δ:ℝ) (hδ:0<δ) (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (δ*sqNorm x)) ∂ν i)<∞)
    (hreal : ∀ h:V→Fin n→ℝ, realZ ν J h < ∞)
    (hLY:∀ i,∀t:ℂ,t.re≠0→transform (ν i) a0 (weight A i) t≠0) :
    Differentiable ℂ (partition ν J) ∧ ∀ h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν J h≠0 :=
  source_main_integrable a0 A J hSym hA hJ hFirst ν hν hRad δ hδ
    (fun i=>(source_moment_iff (ν i) δ).mp (hMom i))
    (fun h=>(source_real_finite_iff ν J h).mp (hreal h)) hLY

/-- Original maximum-coupling condition over the coordinates other than a0. -/
theorem source_max_coupling (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0) :
    (∀ i j,0≤J i j a0) ∧ (∀ i j a,|J i j a|≤J i j a0) := by
  obtain ⟨b,hb⟩:=Fintype.exists_ne_of_one_lt_card (show 1<Fintype.card (Fin n) by simpa using (show 1<n by omega)) a0
  have hA (i j:V):0≤J i j a0:=(abs_nonneg _).trans (hmax i j b hb)
  refine ⟨hA,?_⟩
  intro i j a
  by_cases ha:a=a0
  · subst a
    exact (abs_of_nonneg (hA i j)).le
  · exact hmax i j a ha

/-- Source-faithful theorem with A defined from the distinguished coordinate,
all coupling matrices symmetric, and n≥2. -/
theorem source_main_max [Nonempty V] (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀ i j a,J i j a=J j i a)
    (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (ν : V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)] (hν:∀ i,ν i≠0) (hRad:∀ i,radial (ν i))
    (δ:ℝ) (hδ:0<δ) (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp (δ*sqNorm x)) ∂ν i)<∞)
    (hreal : ∀ h:V→Fin n→ℝ, realZ ν J h < ∞)
    (hLY:∀ i,∀t:ℂ,t.re≠0→transform (ν i) a0 (weight (fun i j=>J i j a0) i) t≠0) :
    (∀ h:V→Fin n→ℂ, Integrable (fun x:V→Fin n→ℝ=>Complex.exp ((U J x:ℂ)+hdot h x)) (Measure.pi ν)) ∧
    Differentiable ℂ (partition ν J) ∧ ∀ h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν J h≠0 := by
  obtain ⟨hA,hJ⟩:=source_max_coupling a0 hn J hmax
  exact ⟨source_absolute ν J hreal,
    source_main a0 (fun i j=>J i j a0) J (fun i j=>hsym i j a0) hA hJ (fun _ _=>rfl) ν hν hRad δ hδ hMom hreal hLY⟩

#print axioms source_real_finite_iff
#print axioms source_complex_integrable
#print axioms source_absolute
#print axioms source_moment_iff
#print axioms source_main_integrable
#print axioms source_main
#print axioms source_max_coupling
#print axioms source_main_max
end
end LeeYangMainNew
