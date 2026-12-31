import LeeYangHadamardFinite
open Filter Finset Set
open scoped Topology
namespace LeeYangHadamardCounterexample
open LeeYangHadamardFinite
/-- Literal pre-correction external interface (preserved for reproducible counterexample audit). -/
def OldOrderOneFactorization : Prop :=
  ∀ f : ℂ→ℂ, Differentiable ℂ f → 0<(f 0).re → (f 0).im=0 →
    (∀ z, f z=0→z.im=0∧z.re<0) →
    (∃ K B : ℝ,0<K ∧ 0<B ∧ ∀ z, ‖f z‖≤K*Real.exp (B*‖z‖)) →
    ∃ d : ℝ, ∃ b : ℕ→ℝ, (∀ j,0≤b j) ∧ TendstoLocallyUniformly (canon (f 0).re d b) f atTop
theorem source_false : ¬OldOrderOneFactorization:=by
  intro h
  let f:ℂ→ℂ:=fun z=>Complex.exp (Complex.I*z)
  have hf:Differentiable ℂ f:=by unfold f;fun_prop
  have h0:f 0=1:=by simp [f]
  have hz:∀z,f z=0→z.im=0∧z.re<0:=by
    intro z h0
    exact False.elim (Complex.exp_ne_zero _ h0)
  have hG:∃K B:ℝ,0<K∧0<B∧∀z,‖f z‖≤K*Real.exp (B*‖z‖):=by
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro z
    unfold f
    rw [Complex.norm_exp,one_mul,one_mul]
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans_eq (by simp [norm_mul])
  obtain ⟨d,b,hb,H⟩:=h f hf (by rw [h0];norm_num) (by rw [h0];simp) hz hG
  let u:ℝ:=Real.pi/2
  have him:∀n,(canon (f 0).re d b n (u:ℂ)).im=0:=by
    intro n
    have he:canon (f 0).re d b n (u:ℂ) =
      (((f 0).re*Real.exp (d*u)*∏ j∈range n, (1+b j*u)*Real.exp (-(b j)*u):ℝ):ℂ):=by
      unfold canon gen
      push_cast
      rfl
    rw [he,Complex.ofReal_im]
  have HH: Tendsto (fun n=>(canon (f 0).re d b n (u:ℂ)).im) atTop (𝓝 (f (u:ℂ)).im):=
    Complex.continuous_im.continuousAt.tendsto.comp ((tendstoLocallyUniformlyOn_univ.mpr H).tendsto_at (mem_univ (u:ℂ)))
  have He:(fun n=>(canon (f 0).re d b n (u:ℂ)).im)=(fun _:ℕ=>0):=funext him
  rw [He] at HH
  have hIm:(f (u:ℂ)).im=0:=tendsto_nhds_unique HH tendsto_const_nhds
  have hOne:(f (u:ℂ)).im=1:=by
    unfold f u
    rw [mul_comm]
    simp [Complex.exp_mul_I,Real.sin_pi_div_two]
  linarith
#print axioms source_false
end LeeYangHadamardCounterexample