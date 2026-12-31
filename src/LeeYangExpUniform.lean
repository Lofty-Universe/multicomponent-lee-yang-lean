import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open Filter Finset Set
open scoped Topology
namespace LeeYangExpUniform
theorem source_log (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun m : ℕ => fun u : ℂ => (m:ℂ)*Complex.log (1+u/(m:ℂ))) id atTop {u | ‖u‖ ≤ R} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (max (2*R) (R^2/e)))
  filter_upwards [eventually_ge_atTop M] with m hm u hu
  have hm0 : 0 < (m:ℝ) := by
    have hm' : (1:ℝ) < m := (lt_of_le_of_lt (le_max_left _ _) hM).trans_le (by exact_mod_cast hm)
    linarith
  have hmne : (m:ℂ) ≠ 0 := by exact_mod_cast (by exact_mod_cast hm0.ne' : m ≠ 0)
  have hmr : 2*R < m := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hM |>.trans_le (by exact_mod_cast hm)
  have hme : R^2/e < m := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hM |>.trans_le (by exact_mod_cast hm)
  have hdiv : ‖u/(m:ℂ)‖ = ‖u‖/(m:ℝ) := by simp [norm_div]
  have hhalf : ‖u/(m:ℂ)‖ < 1/2 := by
    rw [hdiv,div_lt_iff₀ hm0]
    change ‖u‖ ≤ R at hu
    linarith
  have hdiff : ‖Complex.log (1+u/(m:ℂ)) - u/(m:ℂ)‖ ≤ (‖u‖/(m:ℝ))^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (hhalf.trans (by norm_num))).trans ?_
    have hinv : (1-‖u/(m:ℂ)‖)⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖u/(m:ℂ)‖)).2
      linarith
    rw [←hdiv]
    nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖u/(m:ℂ)‖)]
  rw [dist_comm,dist_eq_norm]
  change ‖(m:ℂ)*Complex.log (1+u/(m:ℂ))-u‖ < e
  have heq : (m:ℂ)*Complex.log (1+u/(m:ℂ))-u = (m:ℂ)*(Complex.log (1+u/(m:ℂ))-u/(m:ℂ)) := by field_simp
  rw [heq,norm_mul]
  have hmnorm : ‖(m:ℂ)‖ = (m:ℝ) := by simp
  rw [hmnorm]
  calc
    _ ≤ (m:ℝ)*(‖u‖/(m:ℝ))^2 := mul_le_mul_of_nonneg_left hdiff hm0.le
    _ ≤ (m:ℝ)*(R/(m:ℝ))^2 := by
      gcongr
    _ = R^2/(m:ℝ) := by field_simp
    _ < e := by
      apply (div_lt_iff₀ hm0).2
      have hh := (div_lt_iff₀ he).1 hme
      nlinarith
theorem source_exp (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m : ℕ => fun u => (1+u/(m:ℂ))^m) Complex.exp atTop K := by
  obtain ⟨R,hR⟩ := (hK.bddAbove_image continuous_norm.continuousOn : BddAbove (norm '' K))
  let B := max R 0
  have hKB : K ⊆ {u : ℂ | ‖u‖ ≤ B} := fun u hu => (hR (mem_image_of_mem norm hu)).trans (le_max_left _ _)
  have hlog := (source_log B (le_max_right _ _)).mono hKB
  have hr : BddAbove ((fun u : ℂ => (id u).re) '' K) := by
    refine ⟨B,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (Complex.re_le_norm u).trans (hKB hu)
  have ht := hlog.comp_cexp hr
  apply ht.congr
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (2*B))
  filter_upwards [eventually_ge_atTop M] with m hm u hu
  have hm0 : 0 < (m:ℝ) := by
    have hm' : (1:ℝ) < m := (lt_of_le_of_lt (le_max_left _ _) hM).trans_le (by exact_mod_cast hm)
    linarith
  have hmr : 2*B < (m:ℝ) := ((le_max_right _ _).trans_lt hM).trans_le (by exact_mod_cast hm)
  have hnorm : ‖u/(m:ℂ)‖ < 1 := by
    rw [norm_div]
    simp only [Complex.norm_natCast]
    apply (div_lt_iff₀ hm0).2
    simp only [one_mul]
    have ht := hKB hu
    change ‖u‖ ≤ B at ht
    have hB : 0 ≤ B := le_max_right _ _
    linarith
  have hn : 1+u/(m:ℂ) ≠ 0 := by
    intro h
    have he : u/(m:ℂ) = -1 := eq_neg_of_add_eq_zero_left (add_comm (1:ℂ) _ ▸ h)
    rw [he,norm_neg,norm_one] at hnorm
    linarith
  simp only [Function.comp_apply]
  rw [Complex.exp_nat_mul,Complex.exp_log hn]
#print axioms source_log
#print axioms source_exp
end LeeYangExpUniform

