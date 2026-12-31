import LeeYangRootCoeff
import LeeYangImplicitRoot
open Filter Set Polynomial LeeYangRootFactor
open scoped Topology Classical ContDiff
namespace LeeYangRootFamily
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
theorem source_continuousOn {E:Type}[TopologicalSpace E]{d:ℕ}(S:Set E)(P:E→Polynomial ℝ)(r:E→Fin d→ℝ)
 (hR:∀x∈S,Monotone (r x)∧poly (r x)=P x)
 (hC:∀k≤d,ContinuousOn (fun x=>(P x).coeff k) S):
 ContinuousOn r S:=by
 intro a ha
 letI:NeBot (𝓝[S] a):=nhdsWithin_neBot_of_mem ha
 have hmem:∀ᶠx in 𝓝[S] a,x∈S:=self_mem_nhdsWithin
 have hm:∀ᶠx in 𝓝[S] a,Monotone (r x):=hmem.mono fun x hx=>(hR x hx).1
 have hd:(P a).natDegree≤d:=by rw [←(hR a ha).2,source_degree]
 have hCoeff:∀k≤d,Tendsto (fun x=>(poly (r x)).coeff k) (𝓝[S] a) (𝓝 ((P a).coeff k)):=by
   intro k hk
   have ht:Tendsto (fun x=>(P x).coeff k) (𝓝[S] a) (𝓝 ((P a).coeff k)):=hC k hk a ha
   exact ht.congr' (hmem.mono fun x hx=>congrArg (fun q:Polynomial ℝ=>q.coeff k) (hR x hx).2.symm)
 obtain ⟨b,hb,hEq,hlim⟩:=LeeYangRootCoeff.source_limit (𝓝[S] a) r _ hd hm hCoeff
 have he:b=r a:=source_inj b (r a) hb (hR a ha).1 (hEq.trans (hR a ha).2.symm)
 change Tendsto r (𝓝[S] a) (𝓝 (r a))
 rw [←he]
 exact hlim
theorem source_smoothOn {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]{d:ℕ}
 (S O:Set E)(hO:IsOpen O)(hOS:O⊆S)(f:E×ℝ→ℝ)(r:E→Fin d→ℝ)(n:ℕ∞ω)(hn:n≠0)
 (hR:ContinuousOn r S)(hf:ContDiff ℝ n f)
 (hRoot:∀x∈S,∀i,f (x,r x i)=0)(hDeriv:∀x∈O,∀i,fderiv ℝ f (x,r x i) (0,1)≠0):
 ∀i,ContDiffOn ℝ n (fun x=>r x i) O:=by
 intro i x hx
 have hS:S∈𝓝 x:=Filter.mem_of_superset (hO.mem_nhds hx) hOS
 have hcont:ContinuousAt (fun x=>r x i) x:=((continuous_apply i).continuousAt.comp_continuousWithinAt (hR x (hOS hx))).continuousAt hS
 have hR':∀ᶠa in 𝓝 x,f (a,r a i)=0:=(show ∀ᶠa in 𝓝 x,a∈S from hS).mono fun a ha=>hRoot a ha i
 exact (LeeYangImplicitRoot.source_root_smooth f (fun a=>r a i) x n hn (hf.contDiffAt) hcont (hRoot x (hOS hx) i) hR' (hDeriv x hx i)).contDiffWithinAt
#print axioms source_continuousOn
#print axioms source_smoothOn
end
end LeeYangRootFamily


