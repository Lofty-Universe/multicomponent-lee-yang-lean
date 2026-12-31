import LeeYangHadamardCount
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Set Filter Metric Finset
open scoped BigOperators Topology
namespace LeeYangHadamardSummable
set_option maxHeartbeats 600000
open LeeYangHadamardCount
noncomputable section
def shell (z:ℂ):ℕ:=if ‖z‖<1 then 0 else ⌊Real.logb 2 ‖z‖⌋₊+1
theorem source_shell_zero (z:ℂ):shell z=0 ↔ ‖z‖<1:=by unfold shell;split <;> simp_all
theorem source_shell_succ (z:ℂ)(k:ℕ)(hz:shell z=k+1):
    (2:ℝ)^k≤‖z‖ ∧ ‖z‖<(2:ℝ)^(k+1):=by
  have h1:1≤‖z‖:=by by_contra! h;have H: shell z=0:=(source_shell_zero z).mpr h;omega
  unfold shell at hz
  rw [if_neg (not_lt.mpr h1)] at hz
  have hk:⌊Real.logb 2 ‖z‖⌋₊=k:=by omega
  have hlog:0≤Real.logb 2 ‖z‖:=Real.logb_nonneg (by norm_num) h1
  have H1:(k:ℝ)≤Real.logb 2 ‖z‖:=by rw [←hk];exact Nat.floor_le hlog
  have H2:Real.logb 2 ‖z‖<(k:ℝ)+1:=by rw [←hk];exact Nat.lt_floor_add_one _
  constructor
  · rw [←Real.rpow_natCast]; exact (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp H1
  · rw [←Real.rpow_natCast,Nat.cast_add,Nat.cast_one];exact (Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mp H2
theorem source_zero_radius (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0):
    ∃r:ℝ,0<r∧∀z,‖z‖<r→mult f z=0:=by
  have hOpen:IsOpen {z:ℂ|f z≠0}:=isOpen_ne_fun hf.continuous continuous_const
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hOpen 0 h0
  refine ⟨r,hr,?_⟩
  intro z hz
  have hne:f z≠0:=hball (by simpa [Metric.mem_ball,dist_zero_right] using hz)
  by_contra h
  exact hne ((source_mult f hf h0 z).mp (Nat.pos_of_ne_zero h))
theorem source_finite_shell (w:ℂ→ℝ)(hw:∀z,0≤w z)(α p C r0:ℝ)(hα:0<α)(hp:α<p)(hC:0<C)(hr0:0<r0)
    (hzero:∀z,‖z‖<r0→w z=0)
    (hCount:∀r≥1,∀s:Finset ℂ,(∀z∈s,‖z‖≤r)→(∑z∈s,w z)≤C*r^α)
    (k:ℕ)(t:Finset ℂ)(ht:∀z∈t,shell z=k):
    (∑z∈t,w z*‖z‖^(-p))≤ (if k=0 then C*r0^(-p) else C*(2:ℝ)^α*((2:ℝ)^(α-p))^(k-1)):=by
  classical
  cases k with
  | zero=>
    rw [if_pos rfl]
    have hBound:∀z∈t,‖z‖≤1:=fun z hz=>((source_shell_zero z).mp (ht z hz)).le
    have hSum:=hCount 1 le_rfl t hBound
    simp only [Real.one_rpow,mul_one] at hSum
    calc
      _≤∑z∈t,w z*r0^(-p):=by
        apply Finset.sum_le_sum
        intro z hz
        by_cases hm:w z=0
        · simp [hm]
        · have hr: r0≤‖z‖:=le_of_not_gt (fun h=>hm (hzero z h))
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hr (by linarith)) (hw z)
      _=(∑z∈t,w z)*r0^(-p):=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right hSum (by positivity)
  | succ k=>
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    have hBound:∀z∈t,‖z‖≤(2:ℝ)^(k+1):=fun z hz=>(source_shell_succ z k (ht z hz)).2.le
    have hSum:=hCount ((2:ℝ)^(k+1)) (one_le_pow₀ (by norm_num)) t hBound
    calc
      _≤∑z∈t,w z*((2:ℝ)^k)^(-p):=by
        apply Finset.sum_le_sum
        intro z hz
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (source_shell_succ z k (ht z hz)).1 (by linarith)) (hw z)
      _=(∑z∈t,w z)*((2:ℝ)^k)^(-p):=by rw [Finset.sum_mul]
      _≤C*((2:ℝ)^(k+1))^α*((2:ℝ)^k)^(-p):=mul_le_mul_of_nonneg_right hSum (by positivity)
      _=C*(2:ℝ)^α*((2:ℝ)^(α-p))^k:=by
        rw [←Real.rpow_natCast (2:ℝ) (k+1),←Real.rpow_natCast (2:ℝ) k,←Real.rpow_mul (by norm_num :0≤(2:ℝ)),←Real.rpow_mul (by norm_num :0≤(2:ℝ)),←Real.rpow_natCast ((2:ℝ)^(α-p)) k,←Real.rpow_mul (by norm_num :0≤(2:ℝ))]
        rw [mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ))]
        push_cast
        rw [show ((k:ℝ)+1)*α+(k:ℝ)*(-p)=α+(α-p)*k by ring,Real.rpow_add (by norm_num)]
        ring
theorem source_generic (w:ℂ→ℝ)(hw:∀z,0≤w z)(α p C r0:ℝ)(hα:0<α)(hp:α<p)(hC:0<C)(hr0:0<r0)
    (hzero:∀z,‖z‖<r0→w z=0)
    (hCount:∀r≥1,∀s:Finset ℂ,(∀z∈s,‖z‖≤r)→(∑z∈s,w z)≤C*r^α):
    Summable (fun z:ℂ=>w z*‖z‖^(-p)):=by
  classical
  let F:ℂ→ℝ:=fun z=>w z*‖z‖^(-p)
  have hF:∀z,0≤F z:=fun z=>mul_nonneg (hw z) (Real.rpow_nonneg (norm_nonneg _) _)
  let S:ℕ→Set ℂ:=fun k=>{z|shell z=k}
  have hpart:∀z:ℂ,∃!k,z∈S k:=fun z=>⟨shell z,rfl,fun k hk=>hk.symm⟩
  have H:=summable_partition (f:=F) hF hpart
  apply H.mpr
  let G:ℕ→ℝ:=fun k=>C*(2:ℝ)^α*((2:ℝ)^(α-p))^k
  have hG:Summable G:=(summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
  have hFinite(k:ℕ)(s:Finset (S k)):
      (∑z∈s,F z.val)≤ (if k=0 then C*r0^(-p) else G (k-1)):=by
    let t:Finset ℂ:=s.image Subtype.val
    have he:(∑z∈s,F z.val)=∑z∈t,F z:=by
      unfold t;rw [Finset.sum_image (fun _ _ _ _ h=>Subtype.ext h)]
    have ht:∀z∈t,shell z=k:=by intro z hz;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz;exact u.property
    rw [he]
    exact source_finite_shell w hw α p C r0 hα hp hC hr0 hzero hCount k t ht
  refine ⟨fun k=>summable_of_sum_le (fun z=>hF z.val) (hFinite k),?_⟩
  apply (summable_nat_add_iff 1).mp
  have hNN:∀k:ℕ,0≤∑' z:S (k+1),F z.val:=fun k=>tsum_nonneg (fun z : S (k+1) => hF z.val)
  apply Summable.of_nonneg_of_le hNN _ hG
  intro k
  have H:=Real.tsum_le_of_sum_le (fun z:S (k+1)=>hF z.val) (hFinite (k+1))
  simpa using H
theorem source_weighted (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)
    (α p C:ℝ)(hα:0<α)(hp:α<p)(hC:0<C)
    (hCount:∀r≥1,∀s:Finset ℂ,(∀z∈s,‖z‖≤r)→(∑z∈s,(mult f z:ℝ))≤C*r^α):
    Summable (fun z:ℂ=>(mult f z:ℝ)*‖z‖^(-p)):=by
  obtain ⟨r0,hr0,hzero⟩:=source_zero_radius f hf h0
  exact source_generic (fun z=>(mult f z:ℝ)) (fun z=>by positivity) α p C r0 hα hp hC hr0 (fun z hz=>by rw [hzero z hz];simp) hCount
#print axioms source_zero_radius
#print axioms source_finite_shell
#print axioms source_generic
#print axioms source_weighted
end
end LeeYangHadamardSummable