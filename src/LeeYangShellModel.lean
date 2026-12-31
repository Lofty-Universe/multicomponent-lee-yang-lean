import LeeYangShellEnergy
import LeeYangShellWeightsExact
open Set
namespace LeeYangShellModel
noncomputable section
open LeeYangShellWeightsExact
def a (L k x:ℝ):ℝ:=(x^2-k*(k+1))/L^3
def h (L x:ℝ)(W:ℝ→ℝ)(u:ℝ):ℝ:=W (r L u*x)/W x
def hp (L x:ℝ)(W Wp:ℝ→ℝ)(u:ℝ):ℝ:=(-x/L)*Wp (r L u*x)/W x
def hpp (L x:ℝ)(W Wpp:ℝ→ℝ)(u:ℝ):ℝ:=(-x/L)^2*Wpp (r L u*x)/W x
theorem source_hDeriv (L x:ℝ)(W Wp:ℝ→ℝ)
    (hd:∀z,HasDerivAt W (Wp z) z)(u:ℝ):
    HasDerivAt (h L x W) (hp L x W Wp u) u:=by
  have hr:HasDerivAt (fun v=>r L v*x) ((-1/L)*x) u:=(rDeriv L u).mul_const x
  convert ((hd (r L u*x)).comp u hr).div_const (W x) using 1
  all_goals first | rfl | (funext v; rfl) | (unfold hp; ring)
theorem source_hpDeriv (L x:ℝ)(W Wp Wpp:ℝ→ℝ)
    (hd:∀z,HasDerivAt Wp (Wpp z) z)(u:ℝ):
    HasDerivAt (hp L x W Wp) (hpp L x W Wpp u) u:=by
  have hr:HasDerivAt (fun v=>r L v*x) ((-1/L)*x) u:=(rDeriv L u).mul_const x
  convert (((hd (r L u*x)).comp u hr).const_mul (-x/L)).div_const (W x) using 1
  all_goals first | rfl | (funext v; rfl) | (unfold hpp; ring)
theorem source_ode (L x:ℝ)(W Wpp:ℝ→ℝ)(hL:0<L)(hx:0<x)(u:ℝ)(hu:u<L)
    (hW:∀z>0,Wpp z= -(1-L^2*(L^2+1)/z^2)*W z):
    hpp L x W Wpp u= -L*(a L (L^2) x-D L u)*h L x W u:=by
  have hr:0<r L u:=by unfold r; exact sub_pos.mpr ((div_lt_one hL).mpr hu)
  have hrx:0<r L u*x:=mul_pos hr hx
  unfold hpp h a D
  rw [hW _ hrx]
  field_simp [hL.ne',hx.ne',hr.ne']
  <;> ring
theorem source_factor (L x:ℝ)(k:ℕ)(W G:ℝ→ℝ)(hWx:W x≠0)
    (hW:∀z,W z=z^(k+1)*G (z^2)) (u:ℝ):
    h L x W u=(r L u)^(k+1)*(x^(k+1)*G ((r L u*x)^2)/W x):=by
  unfold h
  rw [hW (r L u*x),mul_pow]
  ring
theorem source_energy_cont (L x:ℝ)(k:ℕ)(W Wp G:ℝ→ℝ)
    (hL:0<L)(hk:1≤k)(hWx:W x≠0)(hWp:Continuous Wp)(hG:Continuous G)
    (hW:∀z,W z=z^(k+1)*G (z^2)):
    ContinuousOn (LeeYangShellEnergy.E L (a L (L^2) x) (h L x W) (hp L x W Wp) (D L)) (Icc 0 L):=by
  let A:ℝ→ℝ:=fun u=>x^(k+1)*G ((r L u*x)^2)/W x
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
  have hAc:Continuous A:=by unfold A; fun_prop
  have hfac(u:ℝ):h L x W u=(r L u)^(k+1)*A u:=source_factor L x k W G hWx hW u
  have hh:Continuous (h L x W):=by
    have heq : h L x W=fun u=>(r L u)^(k+1)*A u:=funext hfac
    rw [heq]; exact (hr.pow _).mul hAc
  have hpcont:Continuous (hp L x W Wp):=by unfold hp; fun_prop
  have hD (u:ℝ)(hu:u∈Icc 0 L):
      D L u*(h L x W u)^2=
        (1+1/L^2)*L*((r L u)^(2*k)-(r L u)^(2*(k+1)))*(A u)^2:=by
    rw [hfac,D,mul_pow,←pow_mul]
    by_cases hru:r L u=0
    · simp [hru,zero_pow (show 2*k≠0 by omega),zero_pow (show (k+1)*2≠0 by omega),zero_pow (show 2*(k+1)≠0 by omega)]
    · have he : (k+1)*2=2*k+2:=by omega
      have he' : 2*(k+1)=2*k+2:=by omega
      rw [he,he',pow_add]
      field_simp [hru]
      <;> ring
  have hdc:ContinuousOn (fun u=>D L u*(h L x W u)^2) (Icc 0 L):=by
    apply ContinuousOn.congr (f:=fun u=>(1+1/L^2)*L*((r L u)^(2*k)-(r L u)^(2*(k+1)))*(A u)^2)
    · exact (((continuous_const.mul ((hr.pow _).sub (hr.pow _))).mul (hAc.pow 2))).continuousOn
    · intro u hu; exact hD u hu
  have heq : LeeYangShellEnergy.E L (a L (L^2) x) (h L x W) (hp L x W Wp) (D L)=
      fun u=>(hp L x W Wp u)^2/L+a L (L^2) x*(h L x W u)^2-D L u*(h L x W u)^2:=by
    funext u; unfold LeeYangShellEnergy.E; ring
  rw [heq]
  exact (((hpcont.pow 2).div_const L).continuousOn.add (continuous_const.mul (hh.pow 2)).continuousOn).sub hdc
#print axioms source_hDeriv
#print axioms source_hpDeriv
#print axioms source_ode
#print axioms source_energy_cont
end
end LeeYangShellModel
