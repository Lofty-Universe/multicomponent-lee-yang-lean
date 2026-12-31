import LeeYangSharpCone
import LeeYangSharpCRefuted
open MeasureTheory Finset ENNReal
namespace LeeYangSharpCFixed
open LeeYangSharpGaussianBelow LeeYangSharpMomentEndpoint LeeYangWeightGrowth LeeYangRadialEnergy
open LeeYangSharpDensityPi LeeYangSharpCone LeeYangRadialDirection LeeYangBridge LeeYangGaussianWeight LeeYangMainNew
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] [Nonempty V] {n:ℕ}
theorem source_divergence (a0:Fin n) (A:V→V→ℝ) (b:ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hb:0<b) (hbn:2*b<opnorm A) :
    realZ (fun _ : V=>gaussianTilt (n:=n) b) (fun i j _=>A i j) 0 = ⊤ := by
  unfold realZ
  have hh (x:V→Fin n→ℝ) : (hdot (fun (i:V) (a:Fin n)=>((0:V→Fin n→ℝ) i a:ℂ)) x).re = 0 := by simp [hdot]
  simp_rw [hh,add_zero]
  rw [source_density_pi b hb,lintegral_withDensity_eq_lintegral_mul]
  · have he : (fun x:V→Fin n→ℝ=>ENNReal.ofReal (Real.exp (-b*sqSize x)) *
           ENNReal.ofReal (Real.exp (U (fun i j _=>A i j) x))) =
         fun x=>ENNReal.ofReal (Real.exp (energy A b x)) := by
      funext x
      rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
      congr 2
      unfold energy
      ring
    change (∫⁻ x:V→Fin n→ℝ,ENNReal.ofReal (Real.exp (-b*sqSize x)) *
           ENNReal.ofReal (Real.exp (U (fun i j _=>A i j) x))) = ⊤
    rw [he]
    exact source_cone_integral A b (Nat.zero_lt_of_lt a0.isLt) (source_positive_energy a0 A b hSym hA hb hbn)
  · unfold sqSize
    fun_prop
  · unfold U
    fun_prop

/-- Corrected sharp(c), for every original interaction matrix and every
    strictly smaller positive moment exponent. The witness is Gaussian with
    damping strictly between gamma and the critical threshold. -/
theorem source_below_every_matrix (a0:Fin n) (hn:2≤n) (A:V→V→ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j)
    (γ:ℝ) (hγ:0<γ) (hγκ:γ<opnorm A/2) :
    ∃ ν : V→Measure (Fin n→ℝ),
      (∀ i, IsFiniteMeasure (ν i)) ∧ (∀ i,ν i≠0) ∧ (∀ i,radial (ν i)) ∧
      (∀i,(∫⁻x,ENNReal.ofReal (Real.exp (γ*sqNorm x)) ∂ν i)<∞) ∧
      (∀i c,0≤c→∀t:ℂ,Integrable (axis a0 c t) (ν i) ∧ transform (ν i) a0 c t≠0) ∧
      realZ ν (fun i j _=>A i j) 0 = ⊤ := by
  let b := (γ+opnorm A/2)/2
  have hb : 0<b := by dsimp [b]; linarith
  have hγb : γ<b := by dsimp [b]; linarith
  have hbn : 2*b<opnorm A := by dsimp [b]; linarith
  exact ⟨fun _=>gaussianTilt b,fun _=>source_finite b hb,fun _=>source_nonzero b hb a0,
    fun _=>source_radial b,fun _=>(source_moment_iff _ _).mpr (source_below_moment γ b hγb),
    fun _ c hc t=>source_LY_absolute b hb a0 c hc t,source_divergence a0 A b hSym hA hb hbn⟩
#print axioms source_below_every_matrix
#print axioms LeeYangEndpointRefutation.source_endpoint_main
end
end LeeYangSharpCFixed
