import LeeYangSphereGenericMoments
open MeasureTheory Finset Set Polynomial
namespace LeeYangSphereMomentRecurrence
open LeeYangSphereGenericMoments LeeYangSphereSource LeeYangRadialDirection LeeYangWeightGrowth
noncomputable section
variable {n:ℕ}
def cross (μ:Measure (Fin n→ℝ))(a b:Fin n)(d i:ℕ):ℝ:=∫x,(x b)^i*(x a)^(d-i)∂μ
def polyL (μ:Measure (Fin n→ℝ))(a b:Fin n)(j:ℕ):Polynomial ℝ:=∑i∈range (2*j+1),C ((Nat.choose (2*j) i:ℝ)*cross μ a b (2*j) i)*X^i
def polyR (μ:Measure (Fin n→ℝ))(a:Fin n)(j:ℕ):Polynomial ℝ:=∑i∈range (j+1),C ((Nat.choose j i:ℝ)*mom μ a (2*j))*X^(2*i)
theorem source_L (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](R:ℝ)(hR:0≤R)(hS:∀ᵐ x∂μ,sqNorm x=R^2)(a b:Fin n)(j:ℕ)(t:ℝ):
    (polyL μ a b j).eval t=∫x,(x a+t*x b)^(2*j)∂μ:=by
  unfold polyL cross
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow]
  simp_rw [←integral_const_mul,←integral_mul_const]
  rw [←integral_finsetSum _ (fun i _=>source_integrable μ R hR hS _ (by fun_prop))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    rw [show x a + t*x b=t*x b+x a by ring,add_pow]
    apply sum_congr rfl
    intro i hi
    rw [mul_pow]
    ring)
theorem source_R (μ:Measure (Fin n→ℝ))(a:Fin n)(j:ℕ)(t:ℝ):
    (polyR μ a j).eval t=(1+t^2)^j*mom μ a (2*j):=by
  unfold polyR
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow]
  rw [show 1+t^2=t^2+1 by ring,add_pow,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [pow_mul]
  ring
theorem source_cross (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](R:ℝ)(hR:0≤R)(hS:sphere μ R)(a b:Fin n)(hab:a≠b)(j:ℕ):
    mom μ a (2*j+2)=((2*j+1:ℕ):ℝ)*cross μ a b (2*j+2) 2:=by
  let k:=j+1
  have hP:polyL μ a b k=polyR μ a k:=Polynomial.funext (fun t=>by rw [source_L μ R hR hS.2,source_mix_actual μ hS.1 a b hab,source_R])
  have hC:=congrArg (fun p:Polynomial ℝ=>p.coeff 2) hP
  have hL:(polyL μ a b k).coeff 2=(Nat.choose (2*k) 2:ℝ)*cross μ a b (2*k) 2:=by
    unfold polyL
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single 2]
    · rw [Polynomial.coeff_C_mul_X_pow];simp
    · intro i hi hne
      rw [Polynomial.coeff_C_mul_X_pow];simp [Ne.symm hne]
    · intro hn
      exact (hn (mem_range.mpr (by unfold k;omega))).elim
  have hR':(polyR μ a k).coeff 2=(k:ℝ)*mom μ a (2*k):=by
    unfold polyR
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single 1]
    · rw [Polynomial.coeff_C_mul_X_pow];simp
    · intro i hi hne
      have hi':2≠2*i:=by omega
      rw [Polynomial.coeff_C_mul_X_pow];simp [hi']
    · intro hn
      exact (hn (mem_range.mpr (by unfold k;omega))).elim
  rw [hL,hR',Nat.cast_choose_two] at hC
  have hk:0<(k:ℝ):=by unfold k;positivity
  have hEq:((2*k:ℕ):ℝ)*(((2*k:ℕ):ℝ)-1)/2=(k:ℝ)*(2*(k:ℝ)-1):=by push_cast;ring
  rw [hEq] at hC
  have H:=mul_left_cancel₀ hk.ne' (show (k:ℝ)*((2*(k:ℝ)-1)*cross μ a b (2*k) 2)=(k:ℝ)*mom μ a (2*k) by simpa only [mul_assoc] using hC)
  have hK:2*k=2*j+2:=by unfold k;omega
  rw [hK] at H
  have hp:2*(k:ℝ)-1=((2*j+1:ℕ):ℝ):=by unfold k;push_cast;ring
  rw [hp] at H
  exact H.symm
theorem source_recurrence (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](R:ℝ)(hR:0≤R)(hS:sphere μ R)(a:Fin n)(j:ℕ):
    ((2*j+n:ℕ):ℝ)*mom μ a (2*j+2)=((2*j+1:ℕ):ℝ)*R^2*mom μ a (2*j):=by
  have hSum:(∑b:Fin n,cross μ a b (2*j+2) 2)=R^2*mom μ a (2*j):=by
    unfold cross mom
    rw [←integral_finsetSum _ (fun b _=>source_integrable μ R hR hS.2 _ (by fun_prop)),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hS.2] with x hx
    have hD:2*j+2-2=2*j:=by omega
    simp_rw [hD,←sum_mul]
    change sqNorm x * (x a)^(2*j)=R^2*(x a)^(2*j)
    rw [hx]
  have ha:cross μ a a (2*j+2) 2=mom μ a (2*j+2):=by
    unfold cross mom
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by dsimp only;rw [←pow_add,show 2+(2*j+2-2)=2*j+2 by omega])
  rw [←sum_erase_add _ _ (mem_univ a),ha] at hSum
  have hAll:(∑ b∈univ.erase a,((2*j+1:ℕ):ℝ)*cross μ a b (2*j+2) 2)=∑ b∈univ.erase a,mom μ a (2*j+2):=by
    apply sum_congr rfl
    intro b hb
    exact (source_cross μ R hR hS a b (mem_erase.mp hb).1.symm j).symm
  rw [←mul_sum,sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul] at hAll
  have hn:0<n:=Fin.pos a
  have hn':((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  push_cast at *
  rw [hn'] at hAll
  linear_combination (2*(j:ℝ)+1)*hSum - hAll
#print axioms source_L
#print axioms source_R
#print axioms source_cross
#print axioms source_recurrence
end
end LeeYangSphereMomentRecurrence
