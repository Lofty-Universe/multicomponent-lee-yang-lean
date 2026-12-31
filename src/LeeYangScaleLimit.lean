import LeeYangScaleZero
import LeeYangLineContinuity
open LeeYangScaleZero LeeYangLineContinuity LeeYangLineDeriv LeeYangTopLine Filter Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangScaleLimit
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_scaled_coeff (p:Poly (ι:=ι))(x w v:ι→ℝ)(ε:ℝ)(k:ℕ):
 (scaled p x w v ε).coeff k=∑ j∈Finset.range (p.totalDegree+1),ε^(p.totalDegree-j)*(line (fun i=>w i+ε*x i) v (MvPolynomial.homogeneousComponent j p)).coeff k:=by
 unfold scaled
 rw [Polynomial.finset_sum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 exact coeff_C_mul _
attribute [local irreducible] LeeYangLineDeriv.line
theorem source_line_limit {α:Type}(l:Filter α)(e:α→ℝ)(he:Tendsto e l (𝓝 0))(p:Poly (ι:=ι))(x w v:ι→ℝ)(k:ℕ):
 Tendsto (fun a=>(line (fun i=>w i+e a*x i) v p).coeff k) l (𝓝 ((line w v p).coeff k)):=by
 let z:α→(ι→ℝ)×(ι→ℝ):=fun a=>((fun i=>w i+e a*x i),v)
 have h1:∀i:ι,Tendsto (fun a=>w i+e a*x i) l (𝓝 (w i)):=fun i=>by simpa only [zero_mul,add_zero] using (tendsto_const_nhds.add (he.mul tendsto_const_nhds) : Tendsto (fun a=>w i+e a*x i) l (𝓝 (w i+0*x i)))
 have h2:Tendsto (fun a=>fun i:ι=>w i+e a*x i) l (𝓝 w):=tendsto_pi_nhds.mpr h1
 have hz:Tendsto z l (𝓝 (w,v)):=h2.prodMk_nhds tendsto_const_nhds
 let f:(ι→ℝ)×(ι→ℝ)→ℝ:=fun a=>(line a.1 a.2 p).coeff k
 have hf:Continuous f:=source_coeff_cont p k
 change Tendsto (f ∘ z) l (𝓝 (f (w,v)))
 exact (hf.tendsto (w,v)).comp hz
theorem source_limit {α:Type}(l:Filter α)(e:α→ℝ)(he:Tendsto e l (𝓝 0))(p:Poly (ι:=ι))(x w v:ι→ℝ)(k:ℕ):
 Tendsto (fun a=>(scaled p x w v (e a)).coeff k) l (𝓝 ((line w v (top p)).coeff k)):=by
 let f:ℕ→α→ℝ:=fun j a=>e a^(p.totalDegree-j)*(line (fun i=>w i+e a*x i) v (MvPolynomial.homogeneousComponent j p)).coeff k
 let g:ℕ→ℝ:=fun j=>0^(p.totalDegree-j)*(line w v (MvPolynomial.homogeneousComponent j p)).coeff k
 have hfg:∀j,Tendsto (f j) l (𝓝 (g j)):=fun j=>(he.pow _).mul (source_line_limit l e he _ x w v k)
 have H:=tendsto_finset_sum (Finset.range (p.totalDegree+1)) (fun j _=>hfg j)
 have heq:∑j∈Finset.range (p.totalDegree+1),g j=(line w v (top p)).coeff k:=by
   rw [←source_scaled_zero p x w v,source_scaled_coeff]
   apply Finset.sum_congr rfl
   intro j _
   simp only [g,zero_mul,add_zero]
 rw [heq] at H
 exact H.congr fun a=>(source_scaled_coeff p x w v (e a) k).symm
#print axioms source_limit
end
end LeeYangScaleLimit


