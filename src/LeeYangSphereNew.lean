import LeeYangSphereUnconditional
import LeeYangMainStrict
open MeasureTheory Finset Set ENNReal
namespace LeeYangSphereNew
open LeeYangSphereSource LeeYangSphereBesselActual LeeYangWeightGrowth LeeYangWeightTransform LeeYangEntireApprox LeeYangMainNew LeeYangMainStrict LeeYangBridge LeeYangGaussianWeight LeeYangRadialEnergy
noncomputable section
variable {n:ℕ}

theorem source_factor_nezero (b:ℝ)(hb:0≤b)(t:ℂ)(ht:t.re≠0):
    1+(b:ℂ)*t^2≠0 := by
  intro H
  have hb0 : b≠0 := by intro h; simp [h] at H
  have hi := congrArg Complex.im H
  simp [pow_two,Complex.mul_im,Complex.mul_re] at hi
  have hI : t.im=0 := by
    have h := hi.resolve_left hb0
    have he : t.re*t.im=0 := by nlinarith
    exact (mul_eq_zero.mp he).resolve_left ht
  have hr := congrArg Complex.re H
  simp [pow_two,Complex.mul_re,hI] at hr
  nlinarith [mul_nonneg hb (sq_nonneg t.re)]

theorem source_class_axis_nezero (C α:ℝ)(hC:0<C)(b:ℕ→ℝ)
    (hb:Summable b)(hpos:∀j,0≤b j)(t:ℂ)(ht:t.re≠0):
    complexF C α b (t^2)≠0 := by
  have hsum : Summable (fun j=>‖(b j:ℂ)*t^2‖):=by
    simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos _)]
    exact hb.mul_right _
  have hp := tprod_one_add_ne_zero_of_summable (fun j=>source_factor_nezero (b j) (hpos j) t ht) hsum
  unfold complexF
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.exp_ne_zero _)) hp

theorem source_sphere_LY (hn:2≤n)(a0:Fin n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ]
    (R c:ℝ)(hR:0<R)(hc:0≤c)(hS:sphere μ R)
    (t:ℂ)(ht:t.re≠0):transform μ a0 c t≠0 := by
  obtain ⟨b,hpos,hb,hClass⟩:=source_sphere_class source_Bessel hn a0 μ R c hR hc hS
  rw [←source_axis_eq μ a0 c t,hClass]
  have hq : LeeYangSignMajorant.q (fun a:Fin n=>if a=a0 then t else 0)=t^2 := by
    unfold LeeYangSignMajorant.q
    rw [sum_eq_single a0]
    · simp [pow_two]
    · intro a _ ha; simp [ha]
    · simp
  rw [hq]
  exact source_class_axis_nezero _ 0 (Real.exp_pos _) b hb hpos t ht

variable {V:Type}[Fintype V][DecidableEq V][Nonempty V]
theorem source_sphere_new (a0:Fin n)(hn:2≤n)(J:V→V→Fin n→ℝ)
    (hsym:∀i j a,J i j a=J j i a)
    (hmax:∀i j a,a≠a0→|J i j a|≤J i j a0)
    (μ:V→Measure (Fin n→ℝ))[∀i,IsProbabilityMeasure (μ i)]
    (R:V→ℝ)(hR:∀i,0<R i)(hS:∀i,sphere (μ i) (R i)):
    Differentiable ℂ (partition μ J) ∧ ∀h∈LeeYangAverageOriginal.D (V:=V) a0,partition μ J h≠0 := by
  let A:V→V→ℝ:=fun i j=>J i j a0
  let β:=opnorm A/2+1
  have hβ:opnorm A/2<β:=by dsimp [β];linarith
  obtain ⟨hA,_⟩:=source_max_coupling a0 hn J hmax
  have hc (i:V):0≤weight A i:=by unfold weight;exact mul_nonneg (by norm_num) (sum_nonneg (fun j _=>hA i j))
  have hM (i:V):(∫⁻ x,ENNReal.ofReal (Real.exp (β*sqNorm x)) ∂μ i)<∞:=
    (source_moment_iff (μ i) β).mpr (source_moment (μ i) (R i) β (hS i))
  exact (source_strict_main a0 hn J hsym hmax μ (fun i=>IsProbabilityMeasure.ne_zero _) (fun i=>(hS i).1) β hβ hM
    (fun i t ht=>source_sphere_LY hn a0 (μ i) (R i) (weight A i) (hR i) (hc i) (hS i) t ht)).2

#print axioms source_factor_nezero
#print axioms source_class_axis_nezero
#print axioms source_sphere_LY
#print axioms source_sphere_new
end
end LeeYangSphereNew
