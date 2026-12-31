import LeeYangEndpointTilt
import LeeYangEndpointMoment
import LeeYangMainStrict
open MeasureTheory ENNReal Finset
namespace LeeYangEndpointRefutation
open LeeYangWeightGrowth LeeYangRadialDirection LeeYangEndpointTilt LeeYangRadialEnergy LeeYangMainNew LeeYangMainStrict LeeYangBridge LeeYangGaussianWeight
noncomputable section
variable {n:ℕ}

/-- Even a single nonnegative source test weight suffices to improve a
strictly positive *finite* Gaussian moment. -/
theorem source_improve_weighted (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]
    (hμ:μ≠0)(hRad:radial μ)(β c:ℝ)(hβ:0<β)(hc:0≤c)
    (hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (a0:Fin n)(hLY:∀t:ℂ,t.re≠0→transform μ a0 c t≠0):
    ∃B:ℝ,β<B ∧ Integrable (fun x=>Real.exp (B*sqNorm x)) μ := by
  letI : IsFiniteMeasure (tilt μ c) := source_tilt_finite μ c hc
  have hMom' : Integrable (fun x=>Real.exp ((β+c)*sqNorm x)) (tilt μ c) :=
    (source_tilt_moment_iff μ c (β+c)).mpr (by simpa only [add_sub_cancel_right] using hMom)
  have hLY' : ∀t:ℂ,t.re≠0→transform (tilt μ c) a0 0 t≠0 := by
    intro t ht
    rw [source_tilt_transform]
    exact hLY t ht
  obtain ⟨B,hB,hI⟩:=LeeYangEndpointMoment.source_improve (tilt μ c)
    (source_tilt_ne_zero μ hμ c) (source_tilt_radial μ hRad c) (β+c) (by linarith) hMom' a0 hLY'
  exact ⟨B-c,by linarith,(source_tilt_moment_iff μ c B).mp hI⟩

variable {V:Type}[Fintype V][DecidableEq V][Nonempty V]
theorem source_uniform_improve (ν:V→Measure (Fin n→ℝ)) [∀i,IsFiniteMeasure (ν i)]
   (hν:∀i,ν i≠0)(hRad:∀i,radial (ν i))(β:ℝ)(hβ:0<β)
   (c:V→ℝ)(hc:∀i,0≤c i)
   (hMom:∀i,Integrable (fun x=>Real.exp (β*sqNorm x)) (ν i))
   (a0:Fin n)(hLY:∀i,∀t:ℂ,t.re≠0→transform (ν i) a0 (c i) t≠0):
   ∃B:ℝ,β<B∧∀i,Integrable (fun x=>Real.exp (B*sqNorm x)) (ν i) := by
  classical
  choose B hB hI using (fun i=>source_improve_weighted (ν i) (hν i) (hRad i) β (c i) hβ (hc i) (hMom i) a0 (hLY i))
  let b := (univ : Finset V).inf' univ_nonempty B
  have hb : β<b := (Finset.lt_inf'_iff univ_nonempty).mpr (fun i _=>hB i)
  have hbi(i:V):b≤B i := Finset.inf'_le B (mem_univ i)
  refine ⟨b,hb,fun i=>?_⟩
  refine (hI i).mono' (by exact (show Continuous (fun x:Fin n→ℝ=>Real.exp (b*sqNorm x)) by unfold sqNorm;fun_prop).aestronglyMeasurable) (ae_of_all _ fun x=>?_ )
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hbi i) (sum_nonneg (fun a _=>sq_nonneg _)))

/-- Contrary to the proposed (c), the literal finite moment at the endpoint,
with the original LY test at c_i, already implies the full original main theorem. -/
theorem source_endpoint_main (a0:Fin n) (hn:2≤n) (J:V→V→Fin n→ℝ)
    (hsym:∀i j a,J i j a=J j i a)
    (hmax:∀ i j a,a≠a0→|J i j a|≤J i j a0)
    (hK:0<opnorm (fun i j=>J i j a0))
    (ν : V→Measure (Fin n→ℝ)) [∀ i,IsFiniteMeasure (ν i)] (hν:∀ i,ν i≠0) (hRad:∀ i,radial (ν i))
    (hMom:∀i,(∫⁻ x,ENNReal.ofReal (Real.exp ((opnorm (fun i j=>J i j a0)/2)*sqNorm x)) ∂ν i)<∞)
    (hLY:∀ i,∀t:ℂ,t.re≠0→transform (ν i) a0 (weight (fun i j=>J i j a0) i) t≠0):
    (∀h:V→Fin n→ℝ,realZ ν J h<∞) ∧
    (∀ h:V→Fin n→ℂ,Integrable (fun x:V→Fin n→ℝ=>Complex.exp ((U J x:ℂ)+hdot h x)) (Measure.pi ν)) ∧
      Differentiable ℂ (partition ν J) ∧ ∀h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν J h≠0 := by
  let A:V→V→ℝ:=fun i j=>J i j a0
  let β:=opnorm A/2
  have hβ:0<β:=by dsimp [β,A];positivity
  obtain ⟨hA,hJ⟩:=source_max_coupling a0 hn J hmax
  have hc (i:V):0≤weight A i:=by unfold weight; exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>hA i j))
  have hI (i:V) : Integrable (fun x=>Real.exp (β*sqNorm x)) (ν i):=(source_moment_iff (ν i) β).mp (hMom i)
  obtain ⟨B,hB,hM⟩:=source_uniform_improve ν hν hRad β hβ (weight A) hc hI a0 hLY
  have hFin (i:V): (∫⁻ x,ENNReal.ofReal (Real.exp (B*sqNorm x)) ∂ν i)<∞:=
    (source_moment_iff (ν i) B).mpr (hM i)
  exact ⟨(source_strict_conditions a0 hn J hmax ν B hB hFin).2,
    source_strict_main a0 hn J hsym hmax ν hν hRad B hB hFin hLY⟩

#print axioms source_improve_weighted
#print axioms source_uniform_improve
#print axioms source_endpoint_main
end
end LeeYangEndpointRefutation
