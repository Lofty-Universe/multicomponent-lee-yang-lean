import LeeYangRootFactor
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
open Polynomial Finset Set LeeYangRootFactor
open scoped Classical BigOperators
namespace LeeYangRolleStrict
noncomputable section
theorem source_factor_of_roots {d:ℕ}(p:Polynomial ℝ)(hp:p.Monic)(hd:p.natDegree=d)(r:Fin d→ℝ)
 (hr:Function.Injective r)(hRoot:∀i,p.eval (r i)=0):poly r=p:=by
 let l:Multiset ℝ:=↑(List.ofFn r)
 have hnd:l.Nodup:=Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hr)
 have hle:l≤p.roots:= (Multiset.le_iff_subset hnd).mpr (by
   intro z hz
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz
   exact Polynomial.mem_roots hp.ne_zero |>.mpr (hRoot i))
 have hcard:p.roots.card≤l.card:=by simpa [l,hd] using Polynomial.card_roots' p
 have he:l=p.roots:=Multiset.eq_of_le_of_card_le hle hcard
 have hs:p.Splits:=Polynomial.splits_iff_card_roots.mpr (by rw [←he];simp [l,hd])
 rw [hs.eq_prod_roots_of_monic hp,←he]
 unfold poly l
 rw [←List.prod_ofFn]
 change (List.ofFn ((fun a:ℝ=>X-C a) ∘ r)).prod=_
 rw [←List.map_ofFn]
 rfl
def dpoly {d:ℕ}(r:Fin (d+1)→ℝ):Polynomial ℝ:=C (((d+1:ℕ):ℝ)⁻¹)*(poly r).derivative
theorem source_dpoly_monic {d:ℕ}(r:Fin (d+1)→ℝ):(dpoly r).Monic:=by
 unfold dpoly Monic
 rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_derivative,(source_monic r).leadingCoeff,source_degree,one_mul]
 exact inv_mul_cancel₀ (by positivity)
theorem source_dpoly_degree {d:ℕ}(r:Fin (d+1)→ℝ):(dpoly r).natDegree=d:=by
 unfold dpoly
 rw [natDegree_C_mul (by positivity),natDegree_derivative,source_degree]
 omega
theorem source_strict {d:ℕ}(r:Fin (d+1)→ℝ)(hr:StrictMono r):
 ∃s:Fin d→ℝ,StrictMono s∧poly s=dpoly r∧∀i,r i.castSucc<s i∧s i<r i.succ:=by
 have hRoot:∀i:Fin (d+1),(poly r).eval (r i)=0:=fun i=>by rw [source_eval];exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
 have h:∀i:Fin d,∃s:ℝ,r i.castSucc<s∧s<r i.succ∧(dpoly r).eval s=0:=by
   intro i
   have hlt:r i.castSucc<r i.succ:=hr i.castSucc_lt_succ
   obtain ⟨s,hs,hzero⟩:=exists_hasDerivAt_eq_zero hlt (poly r).continuousOn ((hRoot _).trans (hRoot _).symm) (fun x _=>(poly r).hasDerivAt x)
   exact ⟨s,hs.1,hs.2,by simp [dpoly,hzero]⟩
 choose s hs using h
 have hm:StrictMono s:=by
   intro i j hij
   exact (hs i).2.1.trans ((hr.monotone (show i.succ≤j.castSucc by exact_mod_cast (Nat.succ_le_of_lt hij))).trans_lt (hs j).1)
 exact ⟨s,hm,source_factor_of_roots _ (source_dpoly_monic r) (source_dpoly_degree r) s hm.injective (fun i=>(hs i).2.2),fun i=>⟨(hs i).1,(hs i).2.1⟩⟩
#print axioms source_strict
#print axioms source_dpoly_degree
end
end LeeYangRolleStrict


