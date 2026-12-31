import LeeYangEntireApprox
import LeeYangEntireUniform
import LeeYangExpUniform
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Analysis.Complex.LocallyUniformLimit
open Filter Set Finset
open scoped Topology
namespace LeeYangEntireApproxJoin
open LeeYangEntireApprox
theorem source_approx (C α : ℝ) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j, 0 ≤ b j) :
    TendstoLocallyUniformly (approx C α b) (complexF C α b) atTop := by
  have hp : TendstoLocallyUniformly (fun m u => ∏ j ∈ range m, (1+(b j:ℂ)*u)) (fun u => ∏' j, (1+(b j:ℂ)*u)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    exact fun K hK => LeeYangEntireUniform.source_product b hb hpos K hK
  have hc : Continuous (fun u : ℂ => ∏' j, (1+(b j:ℂ)*u)) := hp.continuous (Eventually.of_forall (fun m => by fun_prop) : ∀ᶠ m : ℕ in atTop, Continuous (fun u : ℂ => ∏ j ∈ range m, (1+(b j:ℂ)*u))).frequently
  have he : TendstoLocallyUniformly (fun m : ℕ => fun u : ℂ => (1+u/(m:ℂ))^m) Complex.exp atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    exact LeeYangExpUniform.source_exp
  have he' := he.comp (fun u : ℂ => (α:ℂ)*u) (by fun_prop)
  have ht : TendstoLocallyUniformly (fun m : ℕ => fun u : ℂ => (C:ℂ)*(1+(α:ℂ)*u/(m:ℂ))^m)
      (fun u => (C:ℂ)*Complex.exp (α*u)) atTop := by
    have hconst : TendstoLocallyUniformly (fun _ : ℕ => fun _ : ℂ => (C:ℂ)) (fun _ => (C:ℂ)) atTop := by
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      exact Eventually.of_forall (fun _ _ _ => by simpa using he)
    exact hconst.mul₀ he' continuous_const (by fun_prop)
  exact ht.mul₀ hp (by fun_prop) hc
theorem source_real (C α : ℝ) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j,0≤b j) (u : ℝ) :
    complexF C α b u = (realF C α b u : ℂ) := by
  unfold complexF realF
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  congr 1
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (source_realprod b hb u)
  have hmem : (u:ℂ) ∈ ({(u:ℂ)} : Set ℂ) := mem_singleton _
  have hc := (LeeYangEntireUniform.source_product b hb hpos ({(u:ℂ)} : Set ℂ) (isCompact_singleton)).tendsto_at hmem
  change Tendsto (fun m => ((∏ j ∈ range m, (1+b j*u) : ℝ):ℂ)) atTop (𝓝 (prodR b u : ℂ)) at hr
  simp only [Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_mul,Complex.ofReal_one] at hr
  exact tendsto_nhds_unique hc hr
theorem source_limit_bound (C α : ℝ) (hC : 0 < C) (hα : 0 ≤ α) (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ j,0≤b j) (u : ℂ) :
    ‖complexF C α b u‖ ≤ realF C α b ‖u‖ := by
  have h := ((tendstoLocallyUniformly_iff_forall_isCompact.mp (source_approx C α b hb hpos)) {u} isCompact_singleton).tendsto_at (mem_singleton u)
  have hn := h.norm
  exact le_of_tendsto hn (Eventually.of_forall (fun m => source_bound C α hC hα b hb hpos m u))
#print axioms source_approx
#print axioms source_real
#print axioms source_limit_bound
end LeeYangEntireApproxJoin

