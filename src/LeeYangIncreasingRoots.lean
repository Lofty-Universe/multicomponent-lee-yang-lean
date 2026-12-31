import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
open Set Finset
namespace LeeYangIncreasingRoots
noncomputable section
structure Good (S:Set ℝ):Prop where
  positive : ∀x∈S,0<x
  infinite : S.Infinite
  finite_below : ∀a:ℝ,(S∩Iic a).Finite
theorem source_next(S:Set ℝ)(hS:Good S)(a:ℝ):
 ∃x:ℝ,x∈S∧a<x∧∀y∈S,a<y→x≤y:=by
 have hE:∃w∈S,a<w:=by
   by_contra! H
   apply hS.infinite
   exact (hS.finite_below a).subset (fun x hx=>⟨hx,H x hx⟩)
 obtain ⟨w,hw,haw⟩:=hE
 have hT:(S∩Ioc a w).Finite:=(hS.finite_below w).subset (fun x hx=>⟨hx.1,hx.2.2⟩)
 let t:=hT.toFinset
 have hw' :w∈t:=by simpa [t] using (show w∈S∩Ioc a w from ⟨hw,haw,le_rfl⟩)
 have hn:t.Nonempty:=⟨w,hw'⟩
 let x:=t.min' hn
 have hx:x∈t:=min'_mem t hn
 have hx':x∈S∩Ioc a w:=by simpa [t] using hx
 refine ⟨x,hx'.1,hx'.2.1,?_⟩
 intro y hy hay
 by_cases hyw:y≤w
 · have hyt:y∈t:=by simpa [t] using (show y∈S∩Ioc a w from ⟨hy,hay,hyw⟩)
   exact min'_le _ _ hyt
 · exact hx'.2.2.trans (le_of_not_ge hyw)
def next(S:Set ℝ)(hS:Good S)(a:ℝ):ℝ:=(source_next S hS a).choose
theorem source_next_spec(S:Set ℝ)(hS:Good S)(a:ℝ):
 next S hS a∈S∧a<next S hS a∧∀y∈S,a<y→next S hS a≤y:=(source_next S hS a).choose_spec
def seq(S:Set ℝ)(hS:Good S):ℕ→ℝ
 | 0=>next S hS 0
 | n+1=>next S hS (seq S hS n)
theorem source_mem(S:Set ℝ)(hS:Good S)(n:ℕ):seq S hS n∈S:=by
 cases n with
 | zero => exact (source_next_spec S hS 0).1
 | succ n => exact (source_next_spec S hS (seq S hS n)).1
theorem source_mono(S:Set ℝ)(hS:Good S):StrictMono (seq S hS):=strictMono_nat_of_lt_succ (fun n=>(source_next_spec S hS (seq S hS n)).2.1)
theorem source_complete(S:Set ℝ)(hS:Good S)(z:ℝ)(hz:z∈S):∃n,seq S hS n=z:=by
 by_contra! H
 have hLt:∀n,seq S hS n<z:=by
   intro n
   induction n with
   | zero =>
     have he:seq S hS 0≤z:=(source_next_spec S hS 0).2.2 z hz (hS.positive z hz)
     exact lt_of_le_of_ne he (H 0)
   | succ n ih =>
     have he:seq S hS (n+1)≤z:=(source_next_spec S hS (seq S hS n)).2.2 z hz ih
     exact lt_of_le_of_ne he (H (n+1))
 exact (infinite_of_injective_forall_mem (source_mono S hS).injective (fun n=>(show seq S hS n∈S∩Iic z from ⟨source_mem S hS n,(hLt n).le⟩))) (hS.finite_below z)
#print axioms source_complete
end
end LeeYangIncreasingRoots
