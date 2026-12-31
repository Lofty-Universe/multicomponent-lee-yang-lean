import LeeYangPerturb
import LeeYangHeatTruncation
import LeeYangRootCoeff
open LeeYangPerturb LeeYangLineDeriv LeeYangTopLine LeeYangHeatAlgebra LeeYangHeatTop LeeYangChangeDirection LeeYangRootFactor Polynomial Set Filter
open scoped Classical Topology
namespace LeeYangBoundaryPreserve
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_limit_split {d:ℕ}(p:ℝ→Polynomial ℝ)
 (hm:∀a,(p a).Monic)(hd:∀a,(p a).natDegree=d)
 (hs:∀a:ℝ,0 < a→(p a).Splits)
 (hCoeff:∀k:ℕ,Tendsto (fun a=>(p a).coeff k) (𝓝[>] (0:ℝ)) (𝓝 ((p 0).coeff k))):
 (p 0).Splits:=by
 have hR:∀a:ℝ,∃r:Fin d→ℝ,0 < a→Monotone r∧poly r=p a:=by
   intro a
   by_cases ha:0 < a
   · obtain ⟨r,hr,hEq⟩:=source_factor (p a) (hm a) (hs a ha) d (hd a)
     exact ⟨r,fun _=>⟨hr,hEq⟩⟩
   · exact ⟨fun _=>0,fun h=>False.elim (ha h)⟩
 choose r hr using hR
 have hEv:∀ᶠ a:ℝ in 𝓝[>] (0:ℝ),0 < a:=self_mem_nhdsWithin
 have hM:∀ᶠ a in 𝓝[>] (0:ℝ),Monotone (r a):=hEv.mono fun a ha=>(hr a ha).1
 have hC:∀k:ℕ,k≤d→Tendsto (fun a=>(poly (r a)).coeff k) (𝓝[>] (0:ℝ)) (𝓝 ((p 0).coeff k)):=by
   intro k hk
   apply (hCoeff k).congr'
   filter_upwards [hEv] with a ha
   rw [(hr a ha).2]
 obtain ⟨z,_,hz,_⟩:=LeeYangRootCoeff.source_limit (𝓝[>] (0:ℝ)) r (p 0) ((hd 0).le) hM hC
 rw [←hz]
 apply Polynomial.splits_iff_card_roots.mpr
 rw [source_roots,source_degree]
 simp
theorem source_line_top {m:ℕ}(s:ℝ)(q:ℕ)(v x w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(hw:MvPolynomial.eval w (top p)≠0):
 (line x w (E s q v u p)).natDegree=p.totalDegree∧(line x w (E s q v u p)).leadingCoeff=MvPolynomial.eval w (top p):=by
 by_cases hp:0 < p.totalDegree
 · have ht:top p≠0:=by intro h;rw [h,map_zero] at hw;exact hw rfl
   obtain ⟨hd,he⟩:=source_E_top s q v u p hp ht
   have hNZ:MvPolynomial.eval w (top (E s q v u p))≠0:=by rwa [he]
   have hdeg:=source_degree_exact x w (E s q v u p) hNZ
   exact ⟨hdeg.trans hd,by rw [leadingCoeff,hdeg,source_top_coeff,he]⟩
 · rw [LeeYangHeatTruncation.source_E_small s q v u p (by omega)]
   have hdeg:=source_degree_exact x w p hw
   exact ⟨hdeg,by rw [leadingCoeff,hdeg,source_top_coeff]⟩
theorem source_preserve {m:ℕ}(s:ℝ)(q:ℕ)(v w0 x w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))
 (hw:MvPolynomial.eval w (top p)≠0)
 (hHeat:∀ε:ℝ,0 < ε→(line x w (E s q (direction v w0 ε) u p)).Splits):
 (line x w (E s q v u p)).Splits∧(line x w (E s q v u p)).natDegree=p.totalDegree:=by
 let c:=MvPolynomial.eval w (top p)
 let f:=fun ε:ℝ=>line x w (E s q (direction v w0 ε) u p)
 let g:=fun ε:ℝ=>C c⁻¹*f ε
 have hf:∀ε:ℝ,(f ε).natDegree=p.totalDegree∧(f ε).leadingCoeff=c:=fun ε=>source_line_top s q _ x w u p hw
 have hm:∀ε:ℝ,(g ε).Monic:=by
   intro ε
   unfold g Monic
   rw [leadingCoeff_mul,leadingCoeff_C,(hf ε).2,inv_mul_cancel₀ hw]
 have hd:∀ε:ℝ,(g ε).natDegree=p.totalDegree:=fun ε=>by unfold g;rw [natDegree_C_mul (inv_ne_zero hw),(hf ε).1]
 have hs:∀ε:ℝ,0 < ε→(g ε).Splits:=fun ε he=>(hHeat ε he).C_mul _
 have hCoeff:∀k:ℕ,Tendsto (fun ε=>(g ε).coeff k) (𝓝[>] (0:ℝ)) (𝓝 ((g 0).coeff k)):=by
   intro k
   simp only [g,coeff_C_mul,f]
   have h0:direction v w0 0=v:=by simp [direction]
   rw [h0]
   exact tendsto_const_nhds.mul (source_coeff_limit s q v w0 x w u p k)
 have hg:=source_limit_split g hm hd hs hCoeff
 have hsplit:(f 0).Splits:=by
   apply Polynomial.splits_iff_card_roots.mpr
   have h:=hg.natDegree_eq_card_roots
   unfold g at h
   rw [natDegree_C_mul (inv_ne_zero hw),roots_C_mul _ (inv_ne_zero hw)] at h
   exact h.symm
 have hEq:f 0=line x w (E s q v u p):=by simp [f,direction]
 rw [hEq] at hsplit
 exact ⟨hsplit,(source_line_top s q v x w u p hw).1⟩
#print axioms source_limit_split
#print axioms source_preserve
end
end LeeYangBoundaryPreserve

