import LeeYangGaussianWeight
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset Matrix
namespace LeeYangRadialEnergy
open LeeYangGaussianWeight
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def radius (x : Fin n→ℝ) : ℝ := Real.sqrt (∑ a,x a^2)
def sqSize (x : V→Fin n→ℝ) : ℝ := ∑ i, ∑ a,x i a^2
def opnorm (A : V→V→ℝ) : ℝ := ‖(Matrix.toEuclideanLin (A : Matrix V V ℝ)).toContinuousLinearMap‖
theorem source_radius_sq (x : Fin n→ℝ) : radius x ^ 2 = ∑ a,x a^2 := Real.sq_sqrt (sum_nonneg (fun a _=>sq_nonneg _))
theorem source_quad (A : V→V→ℝ) (r : V→ℝ) :
    (∑ i:V,∑ j:V,A i j*r i*r j) ≤ opnorm A * ∑ i,r i^2 := by
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 r
  let L := (Matrix.toEuclideanLin (A : Matrix V V ℝ)).toContinuousLinearMap
  have hn : ‖x‖^2 = ∑ i,r i^2 := by simp [EuclideanSpace.norm_sq_eq,x,Real.norm_eq_abs,sq_abs]
  have hL (i : V) : L x i = ∑ j,A i j*r j := by
    change (Matrix.toEuclideanLin (A : Matrix V V ℝ) x) i = _
    rfl
  have hd : (∑ i:V,∑ j:V,A i j*r i*r j) = ∑ i:V,r i*L x i := by
    apply sum_congr rfl
    intro i _
    rw [hL,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hd]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset V) r (fun i=>L x i)
  calc
    _ ≤ Real.sqrt (∑ i,r i^2)*Real.sqrt (∑ i,(L x i)^2) := hc
    _ = ‖x‖*‖L x‖ := by rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]; simp [x,Real.norm_eq_abs,sq_abs]
    _ ≤ ‖x‖*(‖L‖*‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _)
    _ = _ := by unfold opnorm; rw [←hn]; ring
theorem source_U (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a, |J i j a|≤A i j) (x : V→Fin n→ℝ) :
    U J x ≤ (opnorm A/2)*sqSize x := by
  have hedge (i j : V) : (∑ a:Fin n,J i j a*x i a*x j a) ≤ A i j*radius (x i)*radius (x j) := by
    calc
      _ ≤ ∑ a:Fin n,A i j*(|x i a| * |x j a|) := sum_le_sum (fun a _=>by
        calc
          _ ≤ |J i j a*x i a*x j a| := le_abs_self _
          _ = |J i j a| * (|x i a| * |x j a|) := by rw [abs_mul,abs_mul];ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hJ i j a) (by positivity))
      _ = A i j*(∑ a:Fin n,|x i a| * |x j a|) := by rw [mul_sum]
      _ ≤ A i j*(radius (x i)*radius (x j)) := by
        apply mul_le_mul_of_nonneg_left _ (hA i j)
        simpa [radius,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin n)) (fun a=>|x i a|) (fun a=>|x j a|)
      _ = _ := by ring
  have htot : (∑ i:V,∑ j:V,∑ a:Fin n,J i j a*x i a*x j a) ≤ ∑ i:V,∑ j:V,A i j*radius (x i)*radius (x j) := sum_le_sum (fun i _=>sum_le_sum (fun j _=>hedge i j))
  have hquad := source_quad A (fun i=>radius (x i))
  simp only [source_radius_sq] at hquad
  unfold U sqSize
  linarith
#print axioms source_quad
#print axioms source_U
end
end LeeYangRadialEnergy
