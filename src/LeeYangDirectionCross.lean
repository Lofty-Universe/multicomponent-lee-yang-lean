import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Real.Lemmas
open Filter Set Polynomial Finset
namespace LeeYangDirectionCross
noncomputable section
theorem source_curve_crossings {d:ℕ}(r:Fin d→ℝ→ℝ)(p:Polynomial ℝ)
    (hCont:∀i,Continuous (r i))
    (hLeft:∀i,Tendsto (r i) atBot atTop)(hRight:∀i,Tendsto (r i) atTop atBot)
    (hDistinct:∀a,Function.Injective (fun i=>r i a))
    (hRoot:∀a i,r i a=0→p.eval a=0):
    ∃a:Fin d→ℝ,Function.Injective a∧∀i,p.eval (a i)=0:=by
  have hExist(i:Fin d):∃a,r i a=0:=by
    obtain ⟨l,hl⟩:∃l:ℝ,0≤r i l:=((hLeft i).eventually (eventually_ge_atTop (0:ℝ))).exists
    have hEv:∀ᶠ x:ℝ in atTop,r i x≤0∧l≤x:=
      ((hRight i).eventually (eventually_le_atBot (0:ℝ))).and (eventually_ge_atTop l)
    obtain ⟨u,hu,hlu⟩:=hEv.exists
    have hIV:=intermediate_value_Icc' hlu (hCont i).continuousOn
    have hz:(0:ℝ)∈Icc (r i u) (r i l):=⟨hu,hl⟩
    obtain ⟨a,ha,ha0⟩:=hIV hz
    exact ⟨a,ha0⟩
  choose a ha using hExist
  refine ⟨a,?_,fun i=>hRoot _ i (ha i)⟩
  intro i j hij
  apply hDistinct (a i)
  change r i (a i)=r j (a i)
  rw [ha i,hij,ha j]
theorem source_degree_crossing {d:ℕ}(r:Fin d→ℝ→ℝ)(p:Polynomial ℝ)
    (hp:p≠0)(hd:p.natDegree=d)
    (hCont:∀i,Continuous (r i))
    (hLeft:∀i,Tendsto (r i) atBot atTop)(hRight:∀i,Tendsto (r i) atTop atBot)
    (hDistinct:∀a,Function.Injective (fun i=>r i a))
    (hRoot:∀a i,r i a=0→p.eval a=0):
    p.roots.toFinset.card=d:=by
  obtain ⟨a,ha,hR⟩:=source_curve_crossings r p hCont hLeft hRight hDistinct hRoot
  apply le_antisymm
  · exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
      |> (fun h=>h.trans_eq hd)
  · have hSub:Finset.univ.image a⊆p.roots.toFinset:=by
      intro z hz
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hR i))
    have hcard:=Finset.card_le_card hSub
    simpa [Finset.card_image_of_injective _ ha] using hcard
#print axioms source_curve_crossings
#print axioms source_degree_crossing
end
end LeeYangDirectionCross
