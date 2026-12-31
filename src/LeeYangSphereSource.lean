import LeeYangRadialTransform
import LeeYangIdentityPositive
import LeeYangPartitionClass
import LeeYangRadialEnergy
open MeasureTheory Finset Set
namespace LeeYangSphereSource
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection LeeYangRadialTransform LeeYangEvenSeries LeeYangAxisSeries LeeYangIdentityPositive LeeYangPartitionClass LeeYangRadialEnergy LeeYangEntireApprox LeeYangEntireApproxJoin LeeYangBridge LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def sphere (μ : Measure (Fin n→ℝ)) (R:ℝ) : Prop := radial μ ∧ (∀ᵐ x ∂μ,sqNorm x=R^2)
/-- The actual Bessel product consequence cited from DLMF 10.21, 10.27, 10.32
    (b_j=R²/j_{n/2−1,j}²). Mathlib has no formal Bessel J/I product. -/
def BesselSphereProduct : Prop :=
  ∀ (n:ℕ), 2≤n → ∀ (a0:Fin n) (μ : Measure (Fin n→ℝ)) [IsProbabilityMeasure μ] (R:ℝ), 0<R → sphere μ R →
    ∃ b : ℕ→ℝ, (∀ j,0≤b j) ∧ Summable b ∧ ∀ t:ℝ,0<t→
      transform μ a0 0 (t:ℂ)=complexF 1 0 b ((t:ℂ)^2)
theorem source_moment (μ : Measure (Fin n→ℝ)) [IsProbabilityMeasure μ] (R δ : ℝ) (hS:sphere μ R) :
    Integrable (fun x=>Real.exp (δ*sqNorm x)) μ := by
  refine (integrable_const (Real.exp (δ*R^2))).congr ?_
  filter_upwards [hS.2] with x hx
  rw [hx]
theorem source_sphere_class (hBes : BesselSphereProduct) (hn:2≤n) (a0:Fin n) (μ : Measure (Fin n→ℝ)) [IsProbabilityMeasure μ] (R c:ℝ) (hR:0<R) (hc:0≤c) (hS:sphere μ R) :
    ∃ b : ℕ→ℝ,(∀ j,0≤b j)∧Summable b∧∀ h,phi μ c h=complexF (Real.exp (-(c*R^2))) 0 b (LeeYangSignMajorant.q h) := by
  obtain ⟨b,hb,hs,hprod⟩:=hBes n hn a0 μ R hR hS
  have hMom:=source_moment μ R 1 hS
  have hEven := LeeYangRadialDirection.source_even μ hS.1
  have h1 : Differentiable ℂ (F μ a0 0) := LeeYangEvenSeries.source_entire μ 1 0 zero_lt_one le_rfl hMom a0
  have h2 : Differentiable ℂ (complexF 1 0 b) := by
    rw [←differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.mpr (source_approx 1 0 b hs hb)).differentiableOn (Filter.Eventually.of_forall (fun m=>by unfold approx;fun_prop)) isOpen_univ
  have hRer (u:ℝ) (hu:0<u) : F μ a0 0 (u:ℂ)=complexF 1 0 b (u:ℂ) := by
    have ht : 0<Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsq : ((Real.sqrt u:ℝ):ℂ)^2=(u:ℂ) := by rw [←Complex.ofReal_pow,Real.sq_sqrt hu.le]
    have he := hprod (Real.sqrt u) ht
    rw [←source_axis_series μ hEven 1 0 zero_lt_one le_rfl hMom a0 (Real.sqrt u:ℂ),hsq] at he
    exact he
  have hF := source_identity _ _ h1 h2 hRer
  refine ⟨b,hb,hs,?_⟩
  intro h
  have he : phi μ c h = (Real.exp (-(c*R^2)):ℂ)*phi μ 0 h := by
    unfold phi
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hS.2] with x hx
    unfold full
    rw [hx]
    simp only [zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_exp,Complex.ofReal_neg,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,source_phi μ hS.1 1 0 zero_lt_one le_rfl hMom a0 h,hF]
  simp [complexF,mul_assoc]
theorem source_integrable (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (μ : V→Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)] (R:V→ℝ) (hR : ∀ i,0<R i) (hS : ∀ i,sphere (μ i) (R i)) (h:V→Fin n→ℂ) :
    Integrable (fun x : V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi μ) := by
  let B := opnorm A/2*(∑ i,R i^2) + ∑ i:V,∑ a:Fin n,|(h i a).re| * R i
  have hAll : ∀ᵐ x ∂Measure.pi μ,∀ i,sqNorm (x i)=R i^2 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.tendsto_ae.eventually (hS i).2
  refine (integrable_const (Real.exp B)).mono' (show Continuous (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) by unfold U hdot;fun_prop).aestronglyMeasurable ?_
  filter_upwards [hAll] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hU := source_U A J hA hJ x
  change U J x ≤ (opnorm A/2)*(∑ i,sqNorm (x i)) at hU
  simp_rw [hx] at hU
  have hlin : (hdot h x).re≤∑ i:V,∑ a:Fin n,|(h i a).re| * R i := by
    unfold hdot
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro a _
    have ha : |x i a|≤R i := by
      have ht : (x i a)^2≤sqNorm (x i) := single_le_sum (fun a _=>sq_nonneg _) (mem_univ a)
      rw [hx i] at ht
      exact (sq_le_sq₀ (abs_nonneg _) (hR i).le).mp (by simpa only [sq_abs] using ht)
    calc
      _ ≤ |(h i a).re * x i a| := le_abs_self _
      _ = |(h i a).re| * |x i a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  dsimp [B]
  linarith
theorem source_sphere (hBes : BesselSphereProduct) (hn:2≤n) (a0 : Fin n) (A : V→V→ℝ) (J : V→V→Fin n→ℝ)
    (hSym : ∀ i j,A i j=A j i) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j) (hFirst : ∀ i j,J i j a0=A i j)
    (μ : V→Measure (Fin n→ℝ)) [∀ i,IsProbabilityMeasure (μ i)] (R:V→ℝ) (hR : ∀ i,0<R i) (hS : ∀ i,sphere (μ i) (R i)) :
    Differentiable ℂ (partition μ J) ∧ ∀ h∈LeeYangAverageOriginal.D (V:=V) a0, partition μ J h≠0 := by
  have hweight (i:V) : 0≤weight A i := by unfold weight; exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>hA i j))
  choose b hb hs hphi using fun i=>source_sphere_class hBes hn a0 (μ i) (R i) (weight A i) (hR i) (hweight i) (hS i)
  apply source_partition a0 A J hSym hA hJ hFirst μ (source_integrable A J hA hJ μ R hR hS)
    (fun i=>Real.exp (-(weight A i*R i^2))) (fun _=>0) b (fun i=>Real.exp_pos _) (fun _=>le_rfl) hs hb
  intro i z
  have he : Phi μ A i z = phi (μ i) (weight A i) z := by unfold Phi phi full normSq dot sqNorm; simp [pow_two]
  rw [he,hphi]
#print axioms source_sphere
end
end LeeYangSphereSource
