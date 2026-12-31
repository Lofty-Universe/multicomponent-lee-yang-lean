import LeeYangSpinCone
import LeeYangChangeDirection
import Mathlib.Analysis.Normed.Lp.PiLp
open LeeYangSpinCone LeeYangEdgeDirection LeeYangChangeDirection Set Filter Finset
open scoped Classical Topology
namespace LeeYangSpinConeGeometry
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def transVec (a0:Fin n)(x:Pos V n→ℝ)(i:V):PiLp 2 (fun _:Fin n=>ℝ):=
 WithLp.toLp 2 (fun a=>if a=a0 then 0 else x (i,a))
theorem source_norm (a0:Fin n)(x:Pos V n→ℝ)(i:V):
 ‖transVec a0 x i‖=Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2):=by
 rw [PiLp.norm_eq_of_L2]
 congr 1
 rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a0)]
 simp only [transVec,WithLp.ofLp_toLp,if_true,norm_zero,zero_pow (by norm_num: (2:ℕ)≠0),add_zero]
 apply Finset.sum_congr rfl
 intro a ha
 simp [transVec,(Finset.mem_erase.mp ha).1,Real.norm_eq_abs,sq_abs]
theorem source_add (a0:Fin n)(x y:Pos V n→ℝ)(i:V):
 transVec a0 (x+y) i=transVec a0 x i+transVec a0 y i:=by
 ext a
 by_cases ha:a=a0 <;> simp [transVec,ha]
theorem source_smul (a0:Fin n)(x:Pos V n→ℝ)(i:V)(c:ℝ):
 transVec a0 (c•x) i=c•transVec a0 x i:=by
 ext a
 by_cases ha:a=a0 <;> simp [transVec,ha]
theorem source_mem (a0:Fin n)(x:Pos V n→ℝ):x∈K a0↔∀i:V,‖transVec a0 x i‖<x (i,a0):=by
 unfold K
 simp only [Set.mem_setOf_eq,source_norm]
theorem source_open (a0:Fin n):IsOpen (K (V:=V) a0):=by
 have he:K (V:=V) a0=⋂i:V,{x:Pos V n→ℝ|Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2)<x (i,a0)}:=by ext w;simp [K]
 rw [he]
 apply isOpen_iInter_of_finite
 intro i
 apply isOpen_lt
 · exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun a _=>(continuous_apply (i,a)).pow 2)
 · exact continuous_apply _
theorem source_cone (a0:Fin n):Cone (K (V:=V) a0):=by
 constructor
 · intro x hx y hy a b ha hb hab
   rw [source_mem] at hx hy ⊢
   intro i
   rw [source_add,source_smul,source_smul]
   calc
     ‖a•transVec a0 x i+b•transVec a0 y i‖≤‖a•transVec a0 x i‖+‖b•transVec a0 y i‖:=norm_add_le _ _
     _=a*‖transVec a0 x i‖+b*‖transVec a0 y i‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
     _<(a•x+b•y) (i,a0):=by
       change a*‖transVec a0 x i‖+b*‖transVec a0 y i‖<a*x (i,a0)+b*y (i,a0)
       have hpos:0 < a ∨ 0 < b:=by by_contra! hh;linarith
       rcases hpos with hp|hp
       · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) hp) (mul_le_mul_of_nonneg_left (hy i).le hb)
       · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i).le ha) (mul_lt_mul_of_pos_left (hy i) hp)
 · intro c hc x hx
   rw [source_mem] at hx ⊢
   intro i
   change ‖transVec a0 (c•x) i‖ < c*x (i,a0)
   rw [source_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
   exact mul_lt_mul_of_pos_left (hx i) hc
def axis (a0:Fin n):Pos V n→ℝ:=fun a=>if a.2=a0 then 1 else 0
theorem source_axis (a0:Fin n):axis (V:=V) a0∈K a0:=by
 intro i
 have hzero:(∑a∈Finset.univ.erase a0,(axis (V:=V) a0 (i,a))^2)=0:=by
   apply Finset.sum_eq_zero
   intro a ha
   simp [axis,(Finset.mem_erase.mp ha).1]
 rw [hzero]
 simp [axis]
theorem source_closed_mem (a0:Fin n)(x:Pos V n→ℝ)
 (h:∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2)≤x (i,a0)):
 x∈closure (K a0):=by
 let f:=fun ε:ℝ=>x+ε•axis (V:=V) a0
 have hf:Continuous f:=continuous_const.add (continuous_id.smul continuous_const)
 have hF:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x):=by
   have H:=hf.tendsto (0:ℝ)
   simp [f] at H
   exact H.mono_left nhdsWithin_le_nhds
 apply mem_closure_of_tendsto hF
 have hevent:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),ε∈Ioi (0:ℝ):=self_mem_nhdsWithin
 filter_upwards [hevent] with ε he
 intro i
 have ht:∑a∈Finset.univ.erase a0,(f ε (i,a))^2=∑a∈Finset.univ.erase a0,(x (i,a))^2:=by
   apply Finset.sum_congr rfl
   intro a ha
   simp [f,axis,(Finset.mem_erase.mp ha).1]
 rw [ht]
 have hpos:0 < ε:=he
 simpa [f,axis] using lt_of_le_of_lt (h i) (lt_add_of_pos_right _ hpos)
#print axioms source_cone
#print axioms source_open
#print axioms source_closed_mem
end
end LeeYangSpinConeGeometry

