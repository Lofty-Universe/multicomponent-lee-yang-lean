import LeeYangRolleStrict
import LeeYangLineContinuity
import LeeYangRootCoeff
open LeeYangLineDeriv LeeYangRootFactor LeeYangRolleStrict LeeYangLineContinuity Polynomial Filter Set Finset
open scoped Classical BigOperators Topology
namespace LeeYangRolleLimit
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
theorem source_poly_line {d:ℕ}(r:Fin d→ℝ):
 poly r=line (fun i=>-r i) (fun _=>1) (∏i:Fin d,(MvPolynomial.X i:MvPolynomial (Fin d) ℝ)):=by
 unfold poly
 rw [map_prod]
 apply Finset.prod_congr rfl
 intro i _
 rw [source_line_X,map_neg,map_one,one_mul,sub_eq_add_neg,add_comm]
attribute [local irreducible] LeeYangLineDeriv.line
theorem source_poly_coeff_cont {d:ℕ}(k:ℕ):Continuous (fun r:Fin d→ℝ=>(poly r).coeff k):=by
 let p:MvPolynomial (Fin d) ℝ:=∏i:Fin d,MvPolynomial.X i
 let f:(Fin d→ℝ)×(Fin d→ℝ)→ℝ:=fun z=>(line z.1 z.2 p).coeff k
 let g:(Fin d→ℝ)→(Fin d→ℝ)×(Fin d→ℝ):=fun r=>((fun i=>-r i),fun _=>1)
 have hf:Continuous f:=source_coeff_cont p k
 have hg:Continuous g:=(continuous_pi fun i=>(continuous_apply i).neg).prodMk continuous_const
 have he:(fun r:Fin d→ℝ=>(poly r).coeff k)=f ∘ g:=by funext r;exact congrArg (fun q:Polynomial ℝ=>q.coeff k) (source_poly_line r)
 rw [he]
 exact hf.comp hg
theorem source_dpoly_coeff_cont {d:ℕ}(k:ℕ):Continuous (fun r:Fin (d+1)→ℝ=>(dpoly r).coeff k):=by
 simp only [dpoly,coeff_C_mul,coeff_derivative]
 exact continuous_const.mul ((source_poly_coeff_cont _).mul continuous_const)
def perturb {d:ℕ}(r:Fin (d+1)→ℝ)(ε:ℝ):Fin (d+1)→ℝ:=fun i=>r i+ε*(i.val:ℝ)
theorem source_strict_perturb {d:ℕ}(r:Fin (d+1)→ℝ)(hr:Monotone r)(ε:ℝ)(he:0<ε):StrictMono (perturb r ε):=by
 intro i j hij
 have h1:=hr hij.le
 have h2:((i.val:ℕ):ℝ)<j.val:=by exact_mod_cast hij
 exact add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 he)
theorem source_perturb_limit {d:ℕ}(r:Fin (d+1)→ℝ):Tendsto (perturb r) (𝓝[>] (0:ℝ)) (𝓝 r):=by
 apply tendsto_pi_nhds.mpr
 intro i
 have h:Continuous (fun ε:ℝ=>r i+ε*(i.val:ℝ)):=continuous_const.add (continuous_id.mul continuous_const)
 have H:Tendsto (fun ε:ℝ=>r i+ε*(i.val:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (r i+0*(i.val:ℝ))):=(h.tendsto 0).mono_left nhdsWithin_le_nhds
 simpa only [perturb,zero_mul,add_zero] using H
theorem source_interlace {d:ℕ}(r:Fin (d+1)→ℝ)(hr:Monotone r):
 ∃s:Fin d→ℝ,Monotone s∧poly s=dpoly r∧∀i,r i.castSucc≤s i∧s i≤r i.succ:=by
 have he:∀ε:ℝ,∃s:Fin d→ℝ,Monotone s∧(0<ε→poly s=dpoly (perturb r ε)∧∀i,(perturb r ε) i.castSucc<s i∧s i<(perturb r ε) i.succ):=by
   intro ε
   by_cases h:0<ε
   · obtain ⟨s,hs,hp,hI⟩:=source_strict (perturb r ε) (source_strict_perturb r hr ε h)
     exact ⟨s,hs.monotone,fun _=>⟨hp,hI⟩⟩
   · exact ⟨fun _=>0,monotone_const,fun h'=>False.elim (h h')⟩
 choose s hs using he
 have hevent:∀ᶠε:ℝ in 𝓝[>] 0,0<ε:=self_mem_nhdsWithin
 have hCoeff:∀k≤d,Tendsto (fun ε=>(poly (s ε)).coeff k) (𝓝[>] (0:ℝ)) (𝓝 ((dpoly r).coeff k)):=by
   intro k hk
   have H:=((source_dpoly_coeff_cont (d:=d) k).tendsto r).comp (source_perturb_limit r)
   exact H.congr' (hevent.mono fun ε he=>congrArg (fun p:Polynomial ℝ=>p.coeff k) (((hs ε).2 he).1.symm))
 obtain ⟨u,hu,hEq,hLim⟩:=LeeYangRootCoeff.source_limit (𝓝[>] (0:ℝ)) s (dpoly r) (source_dpoly_degree r).le (Eventually.of_forall fun ε=>(hs ε).1) hCoeff
 refine ⟨u,hu,hEq,?_⟩
 intro i
 have hU:=((continuous_apply i).tendsto u).comp hLim
 have hL:=((continuous_apply i.castSucc).tendsto r).comp (source_perturb_limit r)
 have hR:=((continuous_apply i.succ).tendsto r).comp (source_perturb_limit r)
 exact ⟨le_of_tendsto_of_tendsto hL hU (hevent.mono fun ε h=>( (hs ε).2 h).2 i |>.1.le), le_of_tendsto_of_tendsto hU hR (hevent.mono fun ε h=>( (hs ε).2 h).2 i |>.2.le)⟩
#print axioms source_interlace
end
end LeeYangRolleLimit


