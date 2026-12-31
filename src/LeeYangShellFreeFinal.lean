import LeeYangShellSimple
import LeeYangShellInterlace
import LeeYangShellGenus
import LeeYangShellConjugate
import LeeYangShellContinuous
import LeeYangShellSelectZeros
open Set MeasureTheory
namespace LeeYangShellFreeFinal
noncomputable section
open LeeYangShellComplexF LeeYangShellRatio LeeYangShellProduct
-- Cited source inputs are precisely Bessel product, ordered simple exhaustive
-- zeros, differential equation; and Hadamard genus-zero product over all F zeros.
theorem source_free (m L:ℝ)(k:ℕ)(ξ:ℕ→ℝ)(G:ℂ→ℂ)(W Wp Wpp:ℝ→ℝ)
    (hm:1000000≤m)(hLeq:L=10^(12*m^2))(hk:(k:ℝ)=L^2)(hk1:1≤k)
    (hξ:∀i,0<ξ i)(hmono:StrictMono ξ)(hG:Product ξ G)(hc:Continuous G)
    (hzeros:∀i,G (ξ i:ℂ)=0)
    (honly:∀z:ℝ,G (z:ℂ)=0→∃j,z=ξ j)
    (hGd:Differentiable ℝ (fun z:ℝ=>(G (z:ℂ)).re))
    (hSimple:∀z:ℝ,0<z→(G (z:ℂ)).re=0→deriv (fun z:ℝ=>(G (z:ℂ)).re) z≠0)
    (hW:∀z,W z=z^(k+1)*(G ((z^2:ℝ):ℂ)).re)
    (hWd:∀z,HasDerivAt W (Wp z) z)(hWpd:∀z,HasDerivAt Wp (Wpp z) z)
    (hWpp:Continuous Wpp)(hODE:∀z>0,Wpp z= -(1-L^2*(L^2+1)/z^2)*W z)
    (hGenus:∃q:ℕ→ℂ,LeeYangShellGenus.Genus q (Fc L m G) ∧
      (∀i,Fc L m G (q i)=0) ∧ ∀z,Fc L m G z=0→∃i,q i=z):
    ∀z:ℂ,Fc L m G z=0→0<z.re ∧ z.im=0:=by
  have hLm:10*m≤L:=by rw [hLeq]; exact LeeYangShellSign.source_L_bound m hm
  have hL:10≤L:=by linarith
  have hm0:0≤m:=by linarith
  have hmL:m<L:=by linarith
  let Fr:ℝ→ℝ:=F L m (fun z=>(G (z:ℂ)).re)
  have hFr:Continuous Fr:=by
    have hEq:Fr=fun z:ℝ=>(Fc L m G (z:ℂ)).re:=by funext z; rw [source_real_transfer L m ξ G hξ hG z,Complex.ofReal_re]
    rw [hEq]
    exact Complex.continuous_re.comp ((LeeYangShellContinuous.source_continuous L m G hm0 hc).comp Complex.continuous_ofReal)
  have hSign(x:ℝ)(hx:0<x)(hstat:Wp x=0):0<Fr (x^2)/(G ((x^2:ℝ):ℂ)).re:=
    LeeYangShellSimple.source_sign m L x k W Wp Wpp (fun z=>(G (z:ℂ)).re)
      hm hLeq hk hk1 hx hW hGd hWd hWpd hWpp hSimple hstat hODE
  obtain ⟨x,hx,hxs⟩:=LeeYangShellInterlace.source_alternate ξ G Fr W Wp k hξ hmono hzeros hG honly hW hWd hSign
  obtain ⟨b,hb,hbr⟩:=LeeYangShellInterlace.source_roots ξ Fr x hFr hx hxs
  obtain ⟨q,hqGen,hqRoot,hqCover⟩:=hGenus
  have hRight(z:ℂ)(hz:Fc L m G z=0):0<z.re:=by
    by_contra! hbad
    exact LeeYangShellComplexF.source_nonzero L m ξ G hL hm0 hmL hξ hG hc z hbad hz
  have hCompare(t:ℝ)(ht:0<t):‖Fc L m G (-(t:ℂ))‖≤‖G (-(t:ℂ))‖:=by
    have hneg:=source_negative L m ξ G hL hm0 hmL hξ hG hc t ht.le
    have heF:Fc L m G (-(t:ℂ))=((Fc L m G (-(t:ℂ))).re:ℂ):=by
      rw [←Complex.ofReal_neg,source_real_transfer L m ξ G hξ hG (-t),Complex.ofReal_re]
    have heG:G (-(t:ℂ))=((G (-(t:ℂ))).re:ℂ):=by
      apply Complex.ext
      · simp
      · rw [←Complex.ofReal_neg]; simpa using source_real ξ G hξ hG (-t)
    calc
      _ = ‖((Fc L m G (-(t:ℂ))).re:ℂ)‖:=congrArg norm heF
      _ = (Fc L m G (-(t:ℂ))).re:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hneg.1.le]
      _ ≤ (G (-(t:ℂ))).re:=hneg.2
      _ = ‖((G (-(t:ℂ))).re:ℂ)‖:=by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [source_real_neg ξ G hξ hG t ht.le])]
      _ = _:= (congrArg norm heG).symm
  intro a ha
  refine ⟨hRight a ha,?_⟩
  by_contra hnon
  have ha0:a≠0:=by intro he; exact hnon (by rw [he]; simp)
  have hbar:Fc L m G (star a)=0:=by rw [LeeYangShellConjugate.source_Fconj ξ G hG L m a,ha]; simp
  have hbs(n:ℕ):Fc L m G (b n:ℂ)=0:=by
    rw [source_real_transfer L m ξ G hξ hG (b n)]
    exact_mod_cast (hbr n).2.2
  obtain ⟨sel,hsel,ha1,ha2,hselb⟩:=LeeYangShellSelectZeros.source_select q (Fc L m G) a b hnon hb ha hbar hbs hqCover
  exact LeeYangShellGenus.source_no_pair ξ b q G (Fc L m G) hξ (fun n=>(hbr n).1)
    (fun n=>(hbr n).2.1.le) hG hqGen (fun i=>hRight (q i) (hqRoot i)) hCompare
    a ha0 sel hsel ha1 ha2 hselb
#print axioms source_free
end
end LeeYangShellFreeFinal
