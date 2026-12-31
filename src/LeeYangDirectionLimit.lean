import LeeYangTopLine
import LeeYangRootCoeff
import LeeYangRootRescale
import LeeYangScaleLimit
import LeeYangScaledEq
import Mathlib.Topology.Algebra.Order.Field
open LeeYangLineDeriv LeeYangTopLine LeeYangRootFactor LeeYangRootRescale LeeYangScaleLimit LeeYangScaledEq Filter Set Polynomial
open scoped Classical BigOperators Topology
namespace LeeYangDirectionLimit
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_monic (p:Poly (ι:=ι))(x v:ι→ℝ)(hNorm:MvPolynomial.eval v (top p)=1):
 (line x v p).Monic:=by
 unfold Monic leadingCoeff
 rw [source_degree_exact x v p (by rw [hNorm];norm_num),source_top_coeff,hNorm]
theorem source_roots (p:Poly (ι:=ι))(x v:ι→ℝ)(hNorm:MvPolynomial.eval v (top p)=1)(hSplit:(line x v p).Splits):
 ∃r:Fin p.totalDegree→ℝ,Monotone r∧poly r=line x v p:=
 source_factor _ (source_monic p x v hNorm) hSplit p.totalDegree (source_degree_exact x v p (by rw [hNorm];norm_num))
theorem source_top_limit (p:Poly (ι:=ι))(x w v:ι→ℝ)
 (r:ℝ→Fin p.totalDegree→ℝ)(hr:∀a,Monotone (r a)∧poly (r a)=line (fun i=>x i+a*w i) v p)
 (l:Filter ℝ)[NeBot l](hl:Tendsto (fun a:ℝ=>a⁻¹) l (𝓝 0))(hn:∀ᶠa in l,a≠0):
 ∃b:Fin p.totalDegree→ℝ,Monotone b∧poly b=line w v (top p)∧Tendsto (fun a=>rescale a (r a)) l (𝓝 b):=by
 have hd:(line w v (top p)).natDegree≤p.totalDegree:=(source_line_degree w v (top p)).trans (MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le
 have hm:∀ᶠa in l,Monotone (rescale a (r a)):=Eventually.of_forall fun a=>source_monotone a _ (hr a).1
 have hEq:∀ᶠa in l,poly (rescale a (r a))=LeeYangScaleZero.scaled p x w v a⁻¹:=hn.mono fun a ha=>by
   rw [source_rescale_line p x w v a ha _ (hr a).2,source_scaled_eq p x w v a ha]
 have hCoeff:∀k≤p.totalDegree,Tendsto (fun a=>(poly (rescale a (r a))).coeff k) l (𝓝 ((line w v (top p)).coeff k)):=by
   intro k hk
   exact (LeeYangScaleLimit.source_limit l _ hl p x w v k).congr' (hEq.mono fun a h=>congrArg (fun q:Polynomial ℝ=>q.coeff k) h.symm)
 exact LeeYangRootCoeff.source_limit l _ _ hd hm hCoeff
attribute [local irreducible] LeeYangLineDeriv.line
theorem source_root_cont (p:Poly (ι:=ι))(x w v:ι→ℝ)
 (r:ℝ→Fin p.totalDegree→ℝ)(hr:∀a,Monotone (r a)∧poly (r a)=line (fun i=>x i+a*w i) v p):
 Continuous r:=by
 apply continuous_iff_continuousAt.mpr
 intro a0
 have hm:∀ᶠa in 𝓝 a0,Monotone (r a):=Eventually.of_forall fun a=>(hr a).1
 have hd:(line (fun i=>x i+a0*w i) v p).natDegree≤p.totalDegree:=source_line_degree _ _ _
 have h0:∀i:ι,Continuous (fun a:ℝ=>x i+a*w i):=fun i=>continuous_const.add (continuous_id.mul continuous_const)
 have hArg:Continuous (fun a:ℝ=>((fun i:ι=>x i+a*w i),v)):=(continuous_pi h0).prodMk continuous_const
 have hCoeff:∀k≤p.totalDegree,Tendsto (fun a=>(poly (r a)).coeff k) (𝓝 a0) (𝓝 ((line (fun i=>x i+a0*w i) v p).coeff k)):=by
   intro k hk
   have H:=((LeeYangLineContinuity.source_coeff_cont p k).comp hArg).continuousAt (x:=a0)
   exact H.congr' (Eventually.of_forall fun a=>congrArg (fun q:Polynomial ℝ=>q.coeff k) (hr a).2.symm)
 obtain ⟨b,hb,hEq,hLim⟩:=LeeYangRootCoeff.source_limit (𝓝 a0) r _ hd hm hCoeff
 have he:b=r a0:=source_inj b (r a0) hb (hr a0).1 (hEq.trans (hr a0).2.symm)
 change Tendsto r (𝓝 a0) (𝓝 (r a0))
 rw [←he]
 exact hLim
#print axioms source_top_limit
#print axioms source_root_cont
end
end LeeYangDirectionLimit


