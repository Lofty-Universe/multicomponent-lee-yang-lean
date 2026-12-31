import LeeYangGaussianMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open ProbabilityTheory MeasureTheory Finset Set
namespace LeeYangGaussianMoments
noncomputable section
def g(t:ℝ):ℝ:=Real.exp (t^2/2)
def moment(n:ℕ):ℝ:=∫x:ℝ,x^n ∂gaussianReal 0 1
theorem source_mgf : mgf (fun x:ℝ=>x) (gaussianReal 0 1)=g:=by
  funext t
  rw [mgf_gaussianReal (by simp : (gaussianReal 0 1).map (fun x:ℝ=>x)=gaussianReal 0 1)]
  simp [g]
theorem source_all_exp : integrableExpSet (fun x:ℝ=>x) (gaussianReal 0 1)=univ:=by
  ext t
  simp only [Set.mem_univ,iff_true,integrableExpSet,Set.mem_setOf_eq]
  apply mgf_pos_iff.mp
  rw [source_mgf]
  exact Real.exp_pos _
theorem source_deriv_moment(n:ℕ):iteratedDeriv n g 0=moment n:=by
  rw [←source_mgf]
  have H:0∈interior (integrableExpSet (fun x:ℝ=>x) (gaussianReal 0 1)):=by simp [source_all_exp]
  simpa [moment,Pi.pow_apply] using iteratedDeriv_mgf_zero H n
theorem source_deriv_g : deriv g = fun t=>t*g t:=by
  funext t
  have h2:HasDerivAt (fun t:ℝ=>t^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
  have h:=h2.div_const 2
  rw [show 2*t/2=t by ring] at h
  have he:=h.exp
  change deriv (fun t:ℝ=>Real.exp (t^2/2)) t=t*Real.exp (t^2/2)
  simpa [mul_comm] using he.deriv
theorem source_g_contDiff : ContDiff ℝ ⊤ g:=by unfold g;fun_prop
theorem source_deriv_recurrence(n:ℕ):
    iteratedDeriv (n+2) g 0=(n+1:ℝ)*iteratedDeriv n g 0:=by
  rw [show n+2=n+1+1 by omega,iteratedDeriv_succ',source_deriv_g]
  have hF:ContDiffAt ℝ (n+1) (fun t:ℝ=>t) 0:=contDiff_id.contDiffAt
  have hG:ContDiffAt ℝ (n+1) g 0:=(source_g_contDiff.of_le le_top).contDiffAt
  rw [iteratedDeriv_fun_mul hF hG]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro b hb hne
    simp [iteratedDeriv_fun_id_zero,hne]
  · simp
theorem source_zero:moment 0=1:=by simp [moment]
theorem source_one:moment 1=0:=by
  rw [←source_deriv_moment,iteratedDeriv_one,source_deriv_g]
  simp [g]
theorem source_recurrence(n:ℕ):moment (n+2)=(n+1:ℝ)*moment n:=by simp only [←source_deriv_moment,source_deriv_recurrence]
theorem source_odd(j:ℕ):moment (2*j+1)=0:=by
  induction j with
  | zero=>simpa using source_one
  | succ j ih=>rw [show 2*(j+1)+1=(2*j+1)+2 by omega,source_recurrence,ih,mul_zero]
theorem source_even(j:ℕ):moment (2*j)=((2*j).factorial:ℝ)/((2:ℝ)^j*(j.factorial:ℝ)):=by
  induction j with
  | zero=>simpa using source_zero
  | succ j ih=>
    rw [show 2*(j+1)=2*j+2 by omega,source_recurrence,ih]
    rw [show 2*j+2=(2*j+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ j,pow_succ]
    push_cast
    field_simp
    ring
#print axioms source_recurrence
#print axioms source_odd
#print axioms source_even
end
end LeeYangGaussianMoments
