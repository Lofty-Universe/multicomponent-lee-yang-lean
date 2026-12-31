import LeeYangWeightTransform
import LeeYangBridge
open MeasureTheory ProbabilityTheory Finset
namespace LeeYangUnweightBridge
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangGaussianSource LeeYangGaussianMGF LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {n : ℕ}
abbrev A (c b : ℝ) : Unit→Unit→ℝ := fun _ _=>c-b
abbrev J (c b : ℝ) : Unit→Unit→Fin n→ℝ := fun _ _ _=>c-b
def X (c b : ℝ) (G : Idx Unit n→ℝ) : Fin n→ℝ := field (A c b) (J c b) G ()
def linear (c b : ℝ) (G : Idx Unit n→ℝ) (x : Fin n→ℝ) : ℝ := ∑ a,X c b G a*x a
def W (c b : ℝ) (h : Fin n→ℂ) (G : Idx Unit n→ℝ) (x : Fin n→ℝ) : ℂ := full c h x * Complex.exp (linear c b G x:ℂ)
theorem source_mgf (c b : ℝ) (hcb : b≤c) (x : Fin n→ℝ) :
    ∫ G:Idx Unit n→ℝ,Real.exp (linear c b G x) ∂standard = Real.exp ((c-b)*sqNorm x) := by
  have hh := source_gauss (A c b) (J c b (n:=n)) (fun _ _=>rfl) (fun _ _=>sub_nonneg.mpr hcb)
    (fun _ _ _=>abs_of_nonneg (sub_nonneg.mpr hcb) |>.le) (fun _ : Unit=>x)
  have he : (∑ i:Unit,weight (A c b) i*normSq x)+U (J c b (n:=n)) (fun _ : Unit=>x)=(c-b)*sqNorm x := by
    unfold A J weight U normSq dot sqNorm
    simp only [Fintype.sum_unique,pow_two]
    simp_rw [mul_assoc]
    rw [←mul_sum]
    ring
  rw [he] at hh
  simpa [mgf,linear,X,dot] using hh
theorem source_lin_cont (c b : ℝ) (x : Fin n→ℝ) : Continuous (fun G:Idx Unit n→ℝ=>linear c b G x) := by
  unfold linear X
  apply continuous_finset_sum
  intro a _
  exact (LeeYangBridge.source_field_cont (A c b) (J c b) () a).mul continuous_const
theorem source_inner (c b : ℝ) (hcb : b≤c) (h : Fin n→ℂ) (x : Fin n→ℝ) :
    ∫ G:Idx Unit n→ℝ,W c b h G x ∂standard=full b h x := by
  unfold W
  simp_rw [←Complex.ofReal_exp]
  rw [integral_const_mul,integral_complex_ofReal,source_mgf c b hcb x]
  unfold full
  rw [Complex.ofReal_exp,←Complex.exp_add]
  push_cast
  congr 1
  ring
theorem source_norm (c b : ℝ) (hcb : b≤c) (h : Fin n→ℂ) (x : Fin n→ℝ) :
    Integrable (fun G:Idx Unit n→ℝ=>W c b h G x) standard ∧
      (∫ G:Idx Unit n→ℝ,‖W c b h G x‖ ∂standard)=‖full b h x‖ := by
  letI : IsProbabilityMeasure (standard (I:=Idx Unit n)) := source_prob
  have hp : 0<mgf (fun G:Idx Unit n→ℝ=>linear c b G x) standard 1 := by
    unfold mgf
    simp only [one_mul,source_mgf c b hcb x]
    positivity
  have hI : Integrable (fun G:Idx Unit n→ℝ=>Real.exp (linear c b G x)) standard := by simpa [one_mul] using mgf_pos_iff.mp hp
  have hn (G:Idx Unit n→ℝ) : ‖W c b h G x‖ = ‖full c h x‖*Real.exp (linear c b G x) := by simp [W,Complex.norm_exp]
  constructor
  · apply (integrable_norm_iff (show Continuous (fun G:Idx Unit n→ℝ=>W c b h G x) by
      unfold W
      exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (source_lin_cont c b x)))).aestronglyMeasurable).mp
    simp_rw [hn]
    exact hI.const_mul _
  · simp_rw [hn]
    rw [integral_const_mul,source_mgf c b hcb x]
    have he := (congrArg norm (source_inner c b hcb h x))
    unfold full
    simp only [Complex.norm_exp]
    rw [←Real.exp_add]
    push_cast
    congr 1
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
theorem source_product (c b : ℝ) (h : Fin n→ℂ) (G:Idx Unit n→ℝ) (μ:Measure (Fin n→ℝ)) :
    ∫ x,W c b h G x ∂μ = phi μ c (fun a=>h a+(X c b G a:ℂ)) := by
  unfold phi
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    unfold W full linear
    rw [←Complex.exp_add]
    push_cast
    congr 1
    simp_rw [add_mul, sum_add_distrib]
    ring)
theorem source_unweight (μ : Measure (Fin n→ℝ)) [SigmaFinite μ] (δ c b : ℝ) (hδ : 0<δ) (hb : 0≤b) (hcb : b≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (h : Fin n→ℂ) :
    phi μ b h = ∫ G:Idx Unit n→ℝ,phi μ c (fun a=>h a+(X c b G a:ℂ)) ∂standard ∧
    Integrable (fun G:Idx Unit n→ℝ=>phi μ c (fun a=>h a+(X c b G a:ℂ))) standard := by
  letI : IsProbabilityMeasure (standard (I:=Idx Unit n)) := source_prob
  have hMeas : Continuous (fun p:(Fin n→ℝ)×(Idx Unit n→ℝ)=>W c b h p.2 p.1) := by
    unfold W
    apply Continuous.mul
    · exact (show Continuous (full c h) by unfold full sqNorm;fun_prop).comp continuous_fst
    · apply Complex.continuous_exp.comp
      apply Complex.continuous_ofReal.comp
      unfold linear X
      apply continuous_finset_sum
      intro a _
      exact ((LeeYangBridge.source_field_cont (A c b) (J c b) () a).comp continuous_snd).mul (by fun_prop)
  have hInt : Integrable (Function.uncurry (fun x G=>W c b h G x)) (μ.prod standard) := by
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun x=>(source_norm c b hcb h x).1),?_⟩
    simp_rw [(source_norm c b hcb h _).2]
    exact (source_full_integrable μ b δ hb hδ hMom h).norm
  constructor
  · unfold phi
    simp_rw [←source_inner c b hcb h]
    rw [integral_integral_swap hInt]
    simp_rw [source_product c b h _ μ]
    rfl
  · have hi := hInt.integral_prod_right
    change Integrable (fun G:Idx Unit n→ℝ=>∫ x,W c b h G x ∂μ) standard at hi
    simp_rw [source_product c b h _ μ] at hi
    exact hi
#print axioms source_unweight
end
end LeeYangUnweightBridge
