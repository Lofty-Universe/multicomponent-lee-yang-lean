import LeeYangHadamardSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
open Finset Filter Set
open scoped Topology
namespace LeeYangHadamardFinite
open LeeYangHadamardSlope
noncomputable section
def gen (b : ℝ) (z : ℂ) : ℂ := (1+(b:ℂ)*z)*Complex.exp (-(b:ℂ)*z)
def canon (C d : ℝ) (b : ℕ→ℝ) (m : ℕ) (z : ℂ) : ℂ := (C:ℂ)*Complex.exp ((d:ℂ)*z)*∏ j∈range m,gen (b j) z
theorem source_gen_deriv (b u : ℝ) (hb : 0≤b) (hu : 0≤u) :
    HasDerivAt (gen b) (gen b u * (-(term b u):ℂ)) (u:ℂ) := by
  have h1 : HasDerivAt (fun z:ℂ=>1+(b:ℂ)*z) (b:ℂ) (u:ℂ) := by
    simpa using ((hasDerivAt_id (u:ℂ)).const_mul (b:ℂ)).const_add 1
  have h2 : HasDerivAt (fun z:ℂ=>Complex.exp (-(b:ℂ)*z)) (Complex.exp (-(b:ℂ)*u)*(-(b:ℂ))) (u:ℂ) := by
    simpa using (((hasDerivAt_id (u:ℂ)).const_mul (-(b:ℂ)))).cexp
  have h := h1.mul h2
  have he : gen b u * (-(term b u):ℂ) = (b:ℂ)*Complex.exp (-(b:ℂ)*u)+(1+(b:ℂ)*u)*(Complex.exp (-(b:ℂ)*u)*(-(b:ℂ))) := by
    unfold gen term
    push_cast
    have hn : (1+(b:ℂ)*u) ≠ 0 := by
      have hp : 0 < 1+b*u := by positivity
      exact_mod_cast hp.ne'
    field_simp
    ring
  rw [he]
  exact h
theorem source_canon_diff (C d : ℝ) (b : ℕ→ℝ) (m : ℕ) : Differentiable ℂ (canon C d b m) := by unfold canon gen;fun_prop
theorem source_canon_deriv (C d : ℝ) (b : ℕ→ℝ) (hb : ∀ j,0≤b j) (m : ℕ) (u : ℝ) (hu : 0≤u) :
    HasDerivAt (canon C d b m) (canon C d b m u * ((d - ∑ j∈range m, term (b j) u):ℝ)) (u:ℂ) := by
  induction m with
  | zero =>
    have he : canon C d b 0 = (fun z:ℂ=>(C:ℂ)*Complex.exp ((d:ℂ)*z)) := by funext z; simp [canon]
    rw [he]
    have h := (((hasDerivAt_id (u:ℂ)).const_mul (d:ℂ))).cexp.const_mul (C:ℂ)
    simpa [mul_assoc] using h
  | succ m ih =>
    have he : canon C d b (m+1) = (fun z=>canon C d b m z * gen (b m) z) := by
      funext z
      unfold canon
      rw [prod_range_succ]
      ring
    rw [he]
    have h := ih.mul (source_gen_deriv (b m) u (hb m) hu)
    change HasDerivAt (fun z=>canon C d b m z*gen (b m) z)
      (canon C d b m u*gen (b m) u*((d-∑ j∈range (m+1),term (b j) u):ℝ)) (u:ℂ)
    have he' : canon C d b m u * gen (b m) u * ((d-∑ j∈range (m+1),term (b j) u):ℝ) =
      canon C d b m u * ((d-∑ j∈range m,term (b j) u):ℝ) * gen (b m) u + canon C d b m u * (gen (b m) u * (-(term (b m) u):ℂ)) := by
      rw [sum_range_succ]
      push_cast
      ring
    rw [he']
    exact h
theorem source_finite_slope (f : ℂ→ℂ) (C d : ℝ) (b : ℕ→ℝ) (hC : 0<C) (hb : ∀ j,0≤b j)
    (hlim : TendstoLocallyUniformly (canon C d b) f atTop)
    (hpos : ∀ u:ℝ,0<u→0<(f u).re)
    (hder : ∀ u:ℝ,0<u→0≤(deriv f (u:ℂ)).re) (hReal : ∀ u:ℝ,0<u→(f u).im=0) :
    ∀ u>0, ∀ s:Finset ℕ, ∑ j∈s,term (b j) u≤d := by
  intro u hu s
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range s
  have hlim' := tendstoLocallyUniformlyOn_univ.mpr hlim
  have hd := (hlim'.deriv (Eventually.of_forall (fun m=>(source_canon_diff C d b m).differentiableOn)) isOpen_univ).tendsto_at (mem_univ (u:ℂ))
  have hf := hlim'.tendsto_at (mem_univ (u:ℂ))
  have hNZ : f u ≠ 0 := by
    intro h
    have hp := hpos u hu
    rw [h,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have hquo : Tendsto (fun m=>deriv (canon C d b m) (u:ℂ)/(canon C d b m u)) atTop (𝓝 (deriv f (u:ℂ)/f u)) := hd.div hf hNZ
  have hEq (m:ℕ) : (deriv (canon C d b m) (u:ℂ)/(canon C d b m u)).re = d - ∑ j∈range m,term (b j) u := by
    rw [(source_canon_deriv C d b hb m u hu.le).deriv]
    have hc : canon C d b m u≠0 := by
      -- C possibly zero but positive limit excludes
      unfold canon gen
      apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.exp_ne_zero _))
      exact prod_ne_zero_iff.mpr (fun j _=>mul_ne_zero (by
        have hp:0<1+b j*u := by linarith [mul_nonneg (hb j) hu.le]
        exact_mod_cast hp.ne') (Complex.exp_ne_zero _))
    rw [mul_div_cancel_left₀ _ hc,Complex.ofReal_re]
  have hbound : ∀ᶠ n in atTop, (deriv (canon C d b n) (u:ℂ)/(canon C d b n u)).re ≤ d - ∑ j∈s,term (b j) u := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hEq]
    have hh : ∑ j∈s,term (b j) u≤∑ j∈range n,term (b j) u := sum_le_sum_of_subset_of_nonneg (hm.trans (range_mono hn)) (fun j _ _=>by unfold term; exact div_nonneg (mul_nonneg (sq_nonneg _) hu.le) (by linarith [mul_nonneg (hb j) hu.le]))
    linarith
  have hLimit := le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hquo) hbound
  -- use real-valued limit of f u; its imaginary part must be zero
  have hnon : 0≤(deriv f (u:ℂ)/f u).re := by
    have hReal' : f u = ((f u).re:ℂ) := by apply Complex.ext <;> simp [hReal u hu]
    rw [hReal',Complex.div_ofReal_re]
    exact div_nonneg (hder u hu) (hpos u hu).le
  linarith
#print axioms source_gen_deriv
#print axioms source_canon_deriv
#print axioms source_finite_slope
end
end LeeYangHadamardFinite
