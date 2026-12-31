import LeeYangSharpGaussianBelow
import LeeYangRadialEnergy
import LeeYangMainNew
open MeasureTheory Finset
open scoped ENNReal
namespace LeeYangSharpOneSite
open LeeYangSharpGaussianBelow LeeYangSharpMomentEndpoint LeeYangWeightGrowth
open LeeYangGaussianWeight LeeYangRadialEnergy LeeYangRadialDirection LeeYangMainNew LeeYangBridge
noncomputable section

/-- One site with every component equal to twice the threshold. -/
def A (β:ℝ) : Fin 1→Fin 1→ℝ := fun _ _=>2*β
def J (n:ℕ) (β:ℝ) : Fin 1→Fin 1→Fin n→ℝ := fun _ _ _=>2*β

theorem source_norm (β:ℝ) (hβ:0<β) : opnorm (A β) = 2*β := by
  unfold opnorm
  have heq : (Matrix.toEuclideanLin (A β : Matrix (Fin 1) (Fin 1) ℝ)).toContinuousLinearMap =
      (2*β) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext x i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (Matrix.toEuclideanLin (A β : Matrix (Fin 1) (Fin 1) ℝ) x) 0 = _
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, A, Fin.sum_univ_succ]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),ContinuousLinearMap.norm_id,mul_one]

theorem source_energy (n:ℕ) (β:ℝ) (x:Fin 1→Fin n→ℝ) :
    U (J n β) x = β*sqNorm (x 0) := by
  unfold U J sqNorm
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem source_divergence {n:ℕ} (hn:0<n) (β:ℝ) :
    realZ (fun _ : Fin 1 => gaussianTilt (n:=n) β) (J n β) 0 = ⊤ := by
  unfold realZ
  simp_rw [source_energy]
  have hh (x:Fin 1→Fin n→ℝ) : (hdot (fun (i:Fin 1) (a:Fin n)=>((0:Fin 1→Fin n→ℝ) i a:ℂ)) x).re = 0 := by
    simp [hdot]
  simp_rw [hh,add_zero]
  have hMP := measurePreserving_funUnique (gaussianTilt (n:=n) β) (Fin 1)
  change (∫⁻ x, ENNReal.ofReal (Real.exp (β*sqNorm (x 0))) ∂Measure.pi (fun (_:Fin 1)=>gaussianTilt (n:=n) β)) = ⊤
  rw [show (∫⁻ x, ENNReal.ofReal (Real.exp (β*sqNorm (x 0))) ∂Measure.pi (fun (_:Fin 1)=>gaussianTilt (n:=n) β)) =
    ∫⁻ y, ENNReal.ofReal (Real.exp (β*sqNorm y)) ∂gaussianTilt β by
      exact hMP.lintegral_comp (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul sqNorm_continuous)).measurable)]
  exact source_endpoint_moment hn β

/-- A genuine counterexample for every strictly smaller proposed threshold:
    exact moment at γ<κ, all absolute LY tests, max coupling and divergent Z(0).
    This does not assert failure at the endpoint itself. -/
theorem source_below_threshold_counterexample (n:ℕ) (hn:2≤n) (γ β:ℝ) (hγ:0<γ) (hγβ:γ<β) :
    ∃ ν : Measure (Fin n→ℝ),
      IsFiniteMeasure ν ∧ ν≠0 ∧ radial ν ∧
      (∀ i j:Fin 1,∀a:Fin n, J n β i j a = A β i j) ∧
      (∀ i j:Fin 1, 0≤A β i j ∧ A β i j=A β j i) ∧
      opnorm (A β)/2=β ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (γ*sqNorm x)) ∂ν)<∞ ∧
      (∀ (a0:Fin n) c,0≤c→∀t:ℂ,Integrable (axis a0 c t) ν ∧ transform ν a0 c t≠0) ∧
      realZ (fun _ : Fin 1 => ν) (J n β) 0=⊤ := by
  have hβ:=hγ.trans hγβ
  have h0 : Fin n:=⟨0,by omega⟩
  refine ⟨gaussianTilt β, source_finite β hβ, source_nonzero β hβ h0,
    source_radial β, fun _ _ _=>rfl, fun _ _=>⟨by unfold A; positivity,rfl⟩,?_,
    (source_moment_iff _ _).mpr (source_below_moment γ β hγβ),
    fun a0 c hc t=>source_LY_absolute β hβ a0 c hc t,source_divergence (by omega) β⟩
  rw [source_norm β hβ]
  ring

#print axioms source_norm
#print axioms source_divergence
#print axioms source_below_threshold_counterexample
end
end LeeYangSharpOneSite
