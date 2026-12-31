import LeeYangHeatAlgebra
import LeeYangGaussianWeight
import LeeYangHeatTop
import LeeYangChangeDirection
import Mathlib.Analysis.Convex.Topology
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangTopLine LeeYangChangeDirection Filter Set Polynomial Finset
open scoped Classical Topology
namespace LeeYangPerturb
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
def direction (v w:ι→ℝ)(ε:ℝ):ι→ℝ:=v+ε•w
theorem source_interior (K:Set (ι→ℝ))(hK:Cone K)(hOpen:IsOpen K)(x w:ι→ℝ)(hx:x∈closure K)(hw:w∈K)(ε:ℝ)(he:0 < ε):
 x+ε•w∈K:=by
 have hew:ε•w∈K:=hK.2 ε he w hw
 have hint:ε•w∈interior K:=by rw [hOpen.interior_eq];exact hew
 have hm:=hK.1.combo_closure_interior_mem_interior hx hint (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
 rw [hOpen.interior_eq] at hm
 have H:=hK.2 2 (by norm_num) _ hm
 convert H using 1
 funext i
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 ring
theorem source_ball {m:ℕ}(K:Set (ι→ℝ))(hK:Cone K)(hOpen:IsOpen K)(v w:ι→ℝ)(u:Fin m→ι→ℝ)(hw:w∈K)
 (hBall:∀b:Fin m→ℝ,LeeYangGaussianWeight.normSq b≤1→v+(fun i=>∑j,b j*u j i)∈closure K)
 (ε:ℝ)(he:0 < ε):
 ∀b:Fin m→ℝ,LeeYangGaussianWeight.normSq b≤1→direction v w ε+(fun i=>∑j,b j*u j i)∈K:=by
 intro b hb
 have h:=source_interior K hK hOpen _ w (hBall b hb) hw ε he
 convert h using 1
 funext i
 simp only [direction,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 ring
def lineCoeff (x w:ι→ℝ)(k:ℕ):Poly (ι:=ι)→ₗ[ℝ]ℝ where
 toFun p:=(line x w p).coeff k
 map_add' p q:=by rw [map_add,coeff_add]
 map_smul' c p:=by
   rw [MvPolynomial.smul_eq_C_mul,map_mul,source_line_C,coeff_C_mul]
   rfl
def Good (f:ℝ→Poly (ι:=ι)):Prop:=∀a:Poly (ι:=ι)→ₗ[ℝ]ℝ,Continuous (fun t=>a (f t))
theorem source_D_cont (v:ℝ→ι→ℝ)(hv:∀i,Continuous (fun t=>v t i))(f:ℝ→Poly (ι:=ι))(hf:Good f):
 Good (fun t=>D (v t) (f t)):=by
 intro a
 have he:(fun t=>a (D (v t) (f t)))=fun t=>∑i,v t i*a (MvPolynomial.pderiv i (f t)):=by
   funext t
   unfold D
   rw [map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [←MvPolynomial.smul_eq_C_mul,map_smul]
   rfl
 rw [he]
 apply continuous_finset_sum
 intro i _
 exact (hv i).mul (hf (a.comp (MvPolynomial.pderiv i).toLinearMap))
theorem source_L_cont {m:ℕ}(v:ℝ→ι→ℝ)(hv:∀i,Continuous (fun t=>v t i))(u:Fin m→ι→ℝ)(f:ℝ→Poly (ι:=ι))(hf:Good f):
 Good (fun t=>L (v t) u (f t)):=by
 intro a
 have he:(fun t=>a (L (v t) u (f t)))=fun t=>(∑j,a (D (u j) (D (u j) (f t))))-a (D (v t) (D (v t) (f t))):=by funext t;unfold L;rw [map_sub,map_sum]
 rw [he]
 apply Continuous.sub
 · apply continuous_finset_sum
   intro j _
   exact source_D_cont (fun _=>u j) (fun _=>continuous_const) _ (source_D_cont (fun _=>u j) (fun _=>continuous_const) f hf) a
 · exact source_D_cont v hv _ (source_D_cont v hv f hf) a
theorem source_iter_cont {m:ℕ}(v:ℝ→ι→ℝ)(hv:∀i,Continuous (fun t=>v t i))(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
 Good (fun t=>((L (v t) u)^[j]) p):=by
 induction j with
 | zero=>intro a;change Continuous (fun _:ℝ=>a p);exact continuous_const
 | succ j ih=>
   simp only [Function.iterate_succ_apply']
   exact source_L_cont v hv u _ ih
theorem source_E_cont {m:ℕ}(s:ℝ)(q:ℕ)(v:ℝ→ι→ℝ)(hv:∀i,Continuous (fun t=>v t i))(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
 Good (fun t=>E s q (v t) u p):=by
 intro a
 have he:(fun t=>a (E s q (v t) u p))=fun t=>∑j∈range (q+1),(s^j/(j.factorial:ℝ))*a (((L (v t) u)^[j]) p):=by
   funext t
   unfold E
   rw [map_sum]
   apply Finset.sum_congr rfl
   intro j _
   rw [←MvPolynomial.smul_eq_C_mul,map_smul]
   rfl
 rw [he]
 exact continuous_finset_sum _ fun j _=>continuous_const.mul (source_iter_cont v hv u p j a)
theorem source_coeff_limit {m:ℕ}(s:ℝ)(q:ℕ)(v w0 x w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(k:ℕ):
 Tendsto (fun ε:ℝ=>(line x w (E s q (direction v w0 ε) u p)).coeff k) (𝓝[>] (0:ℝ))
 (𝓝 ((line x w (E s q v u p)).coeff k)):=by
 have hCont:Continuous (fun ε:ℝ=>(line x w (E s q (direction v w0 ε) u p)).coeff k):=
   source_E_cont s q (direction v w0) (fun i=>by change Continuous (fun ε:ℝ=>v i+ε*w0 i);exact continuous_const.add (continuous_id.mul continuous_const)) u p (lineCoeff x w k)
 have h0:direction v w0 0=v:=by simp [direction]
 have h: Tendsto (fun ε:ℝ=>(line x w (E s q (direction v w0 ε) u p)).coeff k) (𝓝 (0:ℝ)) (𝓝 ((line x w (E s q v u p)).coeff k)):=by simpa only [h0] using hCont.tendsto (0:ℝ)
 exact h.mono_left nhdsWithin_le_nhds
#print axioms source_ball
#print axioms source_coeff_limit
end
end LeeYangPerturb

