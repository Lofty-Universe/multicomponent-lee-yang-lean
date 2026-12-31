import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
open Set Finset
namespace LeeYangHadamardRadius
theorem source_radius {ι:Type*}(s:Finset ι)(ρ:ι→ℝ)(T:ℝ)(hT:0<T):
    ∃R:ℝ,T≤R∧R≤2*T∧∀i∈s,T/(3*((s.card:ℝ)+1))≤|R-ρ i|:=by
  classical
  let N:=s.card
  let L:=T/((N:ℝ)+1)
  let δ:=L/3
  have hL:0<L:=by unfold L;positivity
  let rad:Fin (N+1)→ℝ:=fun j=>T+(j.val:ℝ)*L
  have hr:∀j,T≤rad j∧rad j≤2*T:=by
    intro j
    have hj:(j.val:ℝ)≤(N:ℝ):=by exact_mod_cast (show j.val≤N by omega)
    have he:((N:ℝ)+1)*L=T:=by unfold L;field_simp
    unfold rad
    constructor
    · linarith [mul_nonneg (show 0≤(j.val:ℝ) by positivity) hL.le]
    · nlinarith [mul_le_mul_of_nonneg_right hj hL.le]
  by_contra! h
  have hBad:∀j:Fin (N+1),∃i:s,|rad j-ρ i.val|<δ:=by
    intro j
    obtain ⟨i,hi,hbad⟩:=h (rad j) (hr j).1 (hr j).2
    refine ⟨⟨i,hi⟩,?_⟩
    exact hbad.trans_eq (by unfold δ L N;field_simp <;> ring)
  choose f hf using hBad
  have hInjective:Function.Injective f:=by
    intro i j hij
    by_contra! hne
    have hgap: L≤|rad i-rad j|:=by
      unfold rad
      rw [show T+(i.val:ℝ)*L-(T+(j.val:ℝ)*L)=((i.val:ℝ)-(j.val:ℝ))*L by ring,abs_mul,abs_of_pos hL]
      apply le_mul_of_one_le_left hL.le
      have hh:i.val≠j.val:=fun hz=>hne (Fin.ext hz)
      rcases lt_or_gt_of_ne hh with hh|hh
      · have H : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
        rw [abs_of_nonpos (by linarith)];linarith
      · have H : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
        rw [abs_of_nonneg (by linarith)];linarith
    have he:ρ (f i).val=ρ (f j).val:=congrArg (fun x:s=>ρ x.val) hij
    have H:|rad i-rad j|≤|rad i-ρ (f i).val|+|rad j-ρ (f j).val|:=by
      rw [he,←abs_neg (rad j-ρ (f j).val)]
      rw [show rad i-rad j=(rad i-ρ (f j).val)+(-(rad j-ρ (f j).val)) by ring]
      exact abs_add_le _ _
    have H1:=hf i
    have H2:=hf j
    unfold δ at H1 H2
    linarith
  have H:=Fintype.card_le_of_injective f hInjective
  simp [N] at H
#print axioms source_radius
end LeeYangHadamardRadius