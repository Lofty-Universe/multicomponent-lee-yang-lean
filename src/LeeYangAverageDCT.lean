import LeeYangAverageEntire
open MeasureTheory Filter Set Finset
open scoped Topology
namespace LeeYangAverageDCT
open LeeYangEntireApprox LeeYangEntireApproxJoin LeeYangSignMajorant LeeYangAverageEntire
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
def meanM (μ : Measure (R (V:=V) (I:=I))) (C A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) (h : Z (V:=V) (I:=I)) : ℂ := ∫ X, fM C A b m (addX h X) ∂μ
def meanC (μ : Measure (R (V:=V) (I:=I))) (C A : V → ℝ) (b : V → ℕ → ℝ) (h : Z (V:=V) (I:=I)) : ℂ := ∫ X, fC C A b (addX h X) ∂μ
def major (C A : V → ℝ) (b : V → ℕ → ℝ) (H : ℝ) (X : R (V:=V) (I:=I)) := ∑ τ : V → I → Bool, fR C A b (shift H X τ)
theorem source_bound (C A : V → ℝ) (b : V → ℕ → ℝ) (hC : ∀ i,0 < C i) (hA : ∀ i,0≤A i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (X : R (V:=V) (I:=I)) (h : Z (V:=V) (I:=I)) (H : ℝ) (hH : 0≤H) (hh : ∀ i a,‖h i a‖≤H) (m : ℕ) :
    ‖fM C A b m (addX h X)‖≤major C A b H X ∧ ‖fC C A b (addX h X)‖≤major C A b H X := by
  let F := fun i t => realF (C i) (A i) (b i) (max t 0)
  have hmono : ∀ i, Monotone (F i) := fun i u v huv => source_mono _ _ (hC i) (hA i) _ (hb i) (hpos i) _ _ (le_max_right _ _) (max_le_max huv le_rfl)
  have hp : ∀ i t, 0≤t → 0≤F i t := fun i t ht => (source_positive _ _ (hC i) _ (hb i) (hpos i) _ (le_max_right _ _)).le
  have hR : (∑ τ : V → I → Bool, ∏ i, F i (∑ a, (shift H X τ i a)^2)) = major C A b H X := by
    unfold F major fR
    apply sum_congr rfl
    intro τ _
    apply prod_congr rfl
    intro i _
    rw [max_eq_left (sum_nonneg (fun a _ => sq_nonneg _))]
  constructor
  · rw [←hR]
    apply source_majorant H hH X h hh F (fun i => approx (C i) (A i) (b i) m) hmono hp
    intro i u
    dsimp [F]
    rw [max_eq_left (norm_nonneg _)]
    exact LeeYangEntireApprox.source_bound _ _ (hC i) (hA i) _ (hb i) (hpos i) _ _
  · rw [←hR]
    apply source_majorant H hH X h hh F (fun i => complexF (C i) (A i) (b i)) hmono hp
    intro i u
    dsimp [F]
    rw [max_eq_left (norm_nonneg _)]
    exact source_limit_bound _ _ (hC i) (hA i) _ (hb i) (hpos i) _
theorem source_mean_loc (μ : Measure (R (V:=V) (I:=I))) (C A : V → ℝ) (b : V → ℕ → ℝ)
    (hC : ∀ i,0 < C i) (hA : ∀ i,0≤A i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hreal : ∀ h : R (V:=V) (I:=I), Integrable (fun X => fR C A b (X+h)) μ) :
    TendstoLocallyUniformly (meanM μ C A b) (meanC μ C A b) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨H',hH'⟩ := (hK.bddAbove_image continuous_norm.continuousOn : BddAbove (norm '' K))
  let H := max H' 0
  have hH : 0 ≤ H := le_max_right _ _
  have hh (h : Z (V:=V) (I:=I)) (hk : h ∈ K) (i : V) (a : I) : ‖h i a‖ ≤ H :=
    (norm_le_pi_norm (h i) a).trans ((norm_le_pi_norm h i).trans ((hH' (mem_image_of_mem norm hk)).trans (le_max_left _ _)))
  have hm : Integrable (major C A b H) μ := by
    unfold major
    apply integrable_finsetSum
    intro τ _
    exact hreal (fun i a => H*(if τ i a then 1 else -1))
  unfold meanM meanC
  apply LeeYangUniformDCT.source_uniform μ _ _ K _ hm
  · intro m h hk
    exact ((source_fM_cont C A b m).comp (by unfold addX; fun_prop)).aestronglyMeasurable
  · intro h hk
    exact ((source_fC_cont C A b hb hpos).comp (by unfold addX; fun_prop)).aestronglyMeasurable
  · intro m h X hk
    exact (source_bound C A b hC hA hb hpos X h H hH (hh h hk) m).1
  · intro h X hk
    exact (source_bound C A b hC hA hb hpos X h H hH (hh h hk) 0).2
  · intro X
    exact (tendstoLocallyUniformly_iff_forall_isCompact.mp ((source_fC_loc C A b hb hpos).comp (fun h=>addX h X) (by unfold addX; fun_prop))) K hK
theorem source_nonzero (μ : Measure (R (V:=V) (I:=I))) [IsProbabilityMeasure μ] (C A : V → ℝ) (b : V → ℕ → ℝ)
    (hC : ∀ i,0 < C i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j)
    (hreal : ∀ h : R (V:=V) (I:=I), Integrable (fun X => fR C A b (X+h)) μ) (h : R (V:=V) (I:=I)) :
    meanC μ C A b (fun i a => (h i a:ℂ)) ≠ 0 := by
  unfold meanC addX
  have he : ∀ X : R (V:=V) (I:=I), fC C A b (fun i a => (h i a:ℂ) + X i a) = (fR C A b (X+h):ℂ) := by
    intro X
    simpa [Pi.add_apply,Complex.ofReal_add,add_comm] using (source_real_value C A b hb hpos (X+h))
  simp_rw [he]
  exact LeeYangPositiveIntegral.source_nonzero μ _ (hreal h) (fun X => source_real_positive C A b hC hb hpos (X+h))
#print axioms source_bound
#print axioms source_mean_loc
#print axioms source_nonzero
end
end LeeYangAverageDCT
