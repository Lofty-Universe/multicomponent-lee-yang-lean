import LeeYangHeatInduction
import LeeYangCriticalPositive
import LeeYangCriticalZero
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangTopLine LeeYangCriticalPoly LeeYangChangeDirection LeeYangHeatInduction LeeYangGaussianWeight LeeYangCriticalModel LeeYangGradient LeeYangActualSlope Polynomial Set
open scoped Classical BigOperators
namespace LeeYangHeatOriginal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]

theorem source_posGate {m:ℕ}(K:Set (ι→ℝ))(v:ι→ℝ)(u:Fin m→ι→ℝ):PosGate K v u:=by
  intro p q d x ρ hd hcut hBall hDer hCon hSmooth hRoot hSign hInitial a hs i
  let R:ℝ→(Fin m→ℝ)→ℝ:=fun r y=>ρ (r,y) i
  let c:ℝ:=(-1:ℝ)^(d-i.val)
  have hR:ContDiffOn ℝ ⊤ (ρfun R) (domain m):=by
    exact (hSmooth i).mono (fun z hz=>hz.1)
  have hC:ContinuousOn (ρfun R) (Icc 0 a.1 ×ˢ (Set.univ:Set (Fin m→ℝ))):=by
    have h:= (continuous_apply i).comp_continuousOn hCon
    exact h.mono (fun z hz=>hz.1.1)
  have hCrit:∀r,0≤r→∀y,MvPolynomial.eval (rootPoint x v u R r y) (D v (E r q v u p))=0:=by
    intro r hr y
    exact hRoot (r,y) hr i
  have hSign':∀r,0<r→∀y,-c*MvPolynomial.eval (rootPoint x v u R r y) (D v (D v (E r q v u p)))=|MvPolynomial.eval (rootPoint x v u R r y) (D v (D v (E r q v u p)))|:=by
    intro r hr y
    have h := (hSign (r,y) hr i).1
    change c*(-Ftt q x v u p r y (R r y))=|Ftt q x v u p r y (R r y)| at h
    change -c*Ftt q x v u p r y (R r y)=|Ftt q x v u p r y (R r y)|
    rw [neg_mul,←mul_neg]
    exact h
  have hNZ:∀r,0<r→∀y,MvPolynomial.eval (rootPoint x v u R r y) (D v (D v (E r q v u p)))≠0:=by
    intro r hr y
    exact abs_pos.mp (hSign (r,y) hr i).2
  have h0:∀y,0≤M q x v u p c R 0 y:=fun y=>hInitial y i
  have hSlope:∀r,0<r→∀y,normSq (grad R r y)<1:=by
    intro r hr y
    apply source_slope_actual q x v u p R hR r hr y (hCrit r hr.le)
    intro b hb
    exact hDer r hr _ _ (hBall b hb)
  have hPos:0<M q x v u p c R a.1 a.2:=by
    cases m with
    | zero=>exact LeeYangCriticalZero.source_positive_zero a.1 hs q x v u p c R a.2 hcut hR hC hCrit hSign' hNZ h0
    | succ m=>exact LeeYangCriticalPositive.source_positive_succ a.1 hs q x v u p c R a.2 hcut hR hC hCrit hSlope hSign' hNZ h0
  exact hPos

theorem source_heat {m:ℕ}(K:Set (ι→ℝ))(hK:Cone K)(v:ι→ℝ)(hv:v∈K)(u:Fin m→ι→ℝ)
 (hBall:∀b:Fin m→ℝ,normSq b≤1→v+(fun i=>∑j,b j*u j i)∈K)
 (p:Poly (ι:=ι))(hTop:∀w∈K,MvPolynomial.eval w (top p)≠0)(hSplit:∀x,(line x v p).Splits):
 ∀s:ℝ,0 < s→∀x w,w∈K→(line x w (E s (p.totalDegree/2) v u p)).Splits∧(line x w (E s (p.totalDegree/2) v u p)).roots.Nodup∧(line x w (E s (p.totalDegree/2) v u p)).natDegree=p.totalDegree:=
 LeeYangHeatInduction.source_cut K hK v hv u hBall (source_posGate K v u) p hTop hSplit
#print axioms source_posGate
#print axioms source_heat
end
end LeeYangHeatOriginal
