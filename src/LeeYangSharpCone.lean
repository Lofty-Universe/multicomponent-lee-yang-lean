import LeeYangSharpDensityPi
import LeeYangSharpRayleigh
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Finset
open scoped ENNReal Pointwise
namespace LeeYangSharpCone
open LeeYangSharpGaussianBelow LeeYangSharpMomentEndpoint LeeYangWeightGrowth LeeYangRadialEnergy
open LeeYangSharpRayleigh LeeYangGaussianWeight LeeYangSharpDensityPi
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] [Nonempty V] {n:ℕ}
def energy (A:V→V→ℝ) (b:ℝ) (x:V→Fin n→ℝ) := U (fun i j _=>A i j) x - b*sqSize x
theorem source_homogeneous (A:V→V→ℝ) (b t:ℝ) (x:V→Fin n→ℝ) :
    energy A b (t • x) = t^2 * energy A b x := by
  unfold energy U sqSize
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  simp_rw [show ∀ i j a, A i j*(t*x i a)*(t*x j a)=t^2*(A i j*x i a*x j a) from fun i j a=>by ring,←Finset.mul_sum]
  ring
theorem source_positive_energy (a0:Fin n) (A:V→V→ℝ) (b:ℝ)
    (hSym:∀i j,A i j=A j i) (hA:∀i j,0≤A i j) (hb:0<b) (hbn:2*b<opnorm A) :
    ∃ x:V→Fin n→ℝ,0<energy A b x := by
  obtain ⟨v,hv⟩:=source_positive_direction A hSym hA b hb hbn
  let x:V→Fin n→ℝ := fun i a=>if a=a0 then v i else 0
  refine ⟨x,?_⟩
  have hu : U (fun i j (_:Fin n)=>A i j) x = quad A v / 2 := by
    unfold U quad
    have hs (i j:V) : (∑a:Fin n, A i j*x i a*x j a) = A i j*v i*v j := by
      rw [sum_eq_single a0]
      · simp [x]
      · intro a _ ha
        simp [x,ha]
      · simp
    simp_rw [hs]
    ring
  have hs : sqSize x = LeeYangSharpRayleigh.sq v := by
    unfold sqSize LeeYangSharpRayleigh.sq
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single a0]
    · simp [x]
    · intro a _ ha
      simp [x,ha]
    · simp
  unfold energy
  rw [hu,hs]
  linarith
theorem source_ball_lower (x:V→Fin n→ℝ) (hn:0<n) (R:ℝ) (hR:1≤R) :
    ENNReal.ofReal R ≤ volume (Metric.ball x R) := by
  have hr : 0<R := by linarith
  rw [MeasureTheory.volume_pi_ball x hr]
  simp_rw [Real.volume_pi_ball _ hr]
  rw [prod_const,Fintype.card_fin]
  have hp : R ≤ (2*R)^n := (by linarith : R≤2*R).trans (le_self_pow₀ (by linarith) hn.ne')
  exact (ENNReal.ofReal_le_ofReal hp).trans (le_self_pow₀ (by exact ENNReal.one_le_ofReal.mpr (hR.trans hp))  (Fintype.card_ne_zero (α:=V)))
theorem source_cone_integral (A:V→V→ℝ) (b:ℝ) (hn:0<n) (h:∃ x:V→Fin n→ℝ,0<energy A b x) :
    (∫⁻ x:V→Fin n→ℝ, ENNReal.ofReal (Real.exp (energy A b x))) = ⊤ := by
  obtain ⟨x,hx⟩:=h
  have hc : Continuous (energy A b (n:=n)) := by unfold energy U sqSize; fun_prop
  have hopen : IsOpen {y:V→Fin n→ℝ | 0<energy A b y} := isOpen_lt continuous_const hc
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hopen x hx
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let R : ℝ := (r:ℝ)+1
  have hR : 1≤R := by unfold R; linarith [r.coe_nonneg]
  let t := R/ε
  have ht : 0<t := div_pos (by linarith) hε
  have he : Metric.ball (t • x) R = t • Metric.ball x ε := by
    rw [smul_ball ht.ne',Real.norm_eq_abs,abs_of_pos ht,show t*ε=R by exact div_mul_cancel₀ _ hε.ne']
  have hp : ∀y∈Metric.ball (t • x) R,0<energy A b y := by
    intro y hy
    rw [he] at hy
    obtain ⟨z,hz,rfl⟩:=hy
    rw [source_homogeneous]
    exact mul_pos (sq_pos_of_pos ht) (hball hz)
  have hl : volume (Metric.ball (t • x) R) ≤ (∫⁻ y:V→Fin n→ℝ,ENNReal.ofReal (Real.exp (energy A b y))) := by
    rw [←lintegral_indicator_one Metric.isOpen_ball.measurableSet]
    apply lintegral_mono
    intro y
    by_cases hy:y∈Metric.ball (t • x) R
    · rw [Set.indicator_of_mem hy]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (hp y hy).le)
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  calc
    (r:ℝ≥0∞) ≤ ENNReal.ofReal R := by
      rw [←ENNReal.ofReal_coe_nnreal (p:=r)]
      exact ENNReal.ofReal_le_ofReal (by unfold R; linarith)
    _ ≤ volume (Metric.ball (t • x) R) := source_ball_lower _ hn R hR
    _ ≤ _ := hl
#print axioms source_positive_energy
#print axioms source_cone_integral
end
end LeeYangSharpCone
