import LeeYangSpinAllLines
open Polynomial BigOperators Finset
namespace LeeYangSpinTop
open LeeYangLineDeriv LeeYangSpinPoly LeeYangSpinCone LeeYangSpinAllLines LeeYangTopLine LeeYangEdgeDirection
noncomputable section
variable {V I:Type}[Fintype V][DecidableEq V][Fintype I]{n:ℕ}
theorem source_at_zero (a0:Fin n)(site:I→V)(b:I→ℝ)(C0:ℝ)(w:Pos V n→ℝ):
    (line (fun _:Pos V n=>0) w (P a0 site b C0)).eval 0=C0:=by
  unfold P LeeYangSpinPoly.factor Q
  simp [source_line_C,source_line_X,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_finsetSum]
theorem source_top (a0:Fin n)(site:I→V)(b:I→ℝ)(hb:∀j,0≤b j)(C0:ℝ)(hC:0<C0):
    ∀w∈K a0,MvPolynomial.eval w (top (P a0 site b C0))≠0:=by
  intro w hw
  obtain ⟨_,hd,_⟩:=source_lines a0 site b hb C0 hC (fun _:Pos V n=>0) w hw
  have hn:line (fun _:Pos V n=>0) w (P a0 site b C0)≠0:=by
    intro he
    have H:=source_at_zero a0 site b C0 w
    have he0:C0=0:=by simpa [he] using H.symm
    exact hC.ne' he0
  rw [←source_top_coeff (fun _:Pos V n=>0) w (P a0 site b C0),←hd]
  exact Polynomial.leadingCoeff_ne_zero.mpr hn
#print axioms source_at_zero
#print axioms source_top
end
end LeeYangSpinTop
