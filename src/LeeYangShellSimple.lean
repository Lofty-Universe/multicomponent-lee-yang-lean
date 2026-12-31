import LeeYangShellRatio
open Set
namespace LeeYangShellSimple
noncomputable section
theorem source_nonzero (x:ℝ)(k:ℕ)(W Wp G:ℝ→ℝ)(hx:0<x)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hG:Differentiable ℝ G)
    (hWd:∀z,HasDerivAt W (Wp z) z)
    (hSimple:∀z>0,G z=0→deriv G z≠0)(hstat:Wp x=0):W x≠0:=by
  intro hbad
  have hG0:G (x^2)=0:=by
    have hh:=hW x
    rw [hbad] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hx.ne')
  have hDg:HasDerivAt (fun z=>G (z^2)) (deriv G (x^2)*(2*x)) x:=by
    have h2:HasDerivAt (fun z:ℝ=>z^2) (2*x) x:=by
      convert (hasDerivAt_id x).pow 2 using 1 <;> first | rfl | (funext z; rfl) | norm_num
    exact ((hG (x^2)).hasDerivAt).comp x h2
  have hw:=((hasDerivAt_id x).pow (k+1)).mul hDg
  have heq : W=(fun z=>z^(k+1))*(fun z=>G (z^2)):=funext hW
  have hw0:=hWd x
  rw [heq] at hw0
  have he:=hw0.deriv.symm.trans hw.deriv
  rw [hstat,hG0] at he
  simp only [mul_zero,zero_add] at he
  have hn: x^(k+1)*(deriv G (x^2)*(2*x))≠0:=mul_ne_zero (pow_ne_zero _ hx.ne')
    (mul_ne_zero (hSimple (x^2) (by positivity) hG0) (by positivity))
  exact hn he.symm
theorem source_sign (m L x:ℝ)(k:ℕ)(W Wp Wpp G:ℝ→ℝ)
    (hm:1000000≤m)(hLeq:L=10^(12*m^2))(hk:(k:ℝ)=L^2)(hk1:1≤k)
    (hx:0<x)
    (hW:∀z,W z=z^(k+1)*G (z^2))(hG:Differentiable ℝ G)
    (hWd:∀z,HasDerivAt W (Wp z) z)(hWpd:∀z,HasDerivAt Wp (Wpp z) z)
    (hWpp:Continuous Wpp)(hSimple:∀z>0,G z=0→deriv G z≠0)(hstat:Wp x=0)
    (hODE:∀z>0,Wpp z= -(1-L^2*(L^2+1)/z^2)*W z):
    0<LeeYangShellRatio.F L m G (x^2)/G (x^2):=
  LeeYangShellRatio.source_sign m L x k W Wp Wpp G hm hLeq hk hk1 hx
    (source_nonzero x k W Wp G hx hW hG hWd hSimple hstat) hstat hW hG hWd hWpd hWpp hODE
#print axioms source_nonzero
#print axioms source_sign
end
end LeeYangShellSimple
