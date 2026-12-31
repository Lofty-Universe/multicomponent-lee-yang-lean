import LeeYangShellGenus
open Set
namespace LeeYangShellSelectZeros
noncomputable section
def pickValue (a:ℂ)(b:ℕ→ℝ):ℕ→ℂ
  | 0 => a
  | 1 => star a
  | n+2 => (b n:ℂ)
theorem source_inj (a:ℂ)(b:ℕ→ℝ)(ha:a.im≠0)(hb:StrictMono b):
    Function.Injective (pickValue a b):=by
  intro i j h
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · rcases j with _|j
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha (by linarith))
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha hh)
  · rcases i with _|i
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha (by linarith))
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha hh.symm)
  · rcases i with _|i <;> rcases j with _|j
    · rfl
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha (by linarith))
    · have hh:=congrArg Complex.im h
      simp [pickValue] at hh
      exact False.elim (ha (by linarith))
    · have hh:=congrArg Complex.re h
      simp [pickValue] at hh
      have he:=hb.injective hh
      omega
theorem source_select (q:ℕ→ℂ)(F:ℂ→ℂ)(a:ℂ)(b:ℕ→ℝ)
    (ha:a.im≠0)(hb:StrictMono b)
    (ha0:F a=0)(ha1:F (star a)=0)(hbs:∀n,F (b n:ℂ)=0)
    (hCover:∀z,F z=0→∃i,q i=z):
    ∃sel:ℕ→ℕ,Function.Injective sel ∧ q (sel 0)=a ∧ q (sel 1)=star a ∧
      ∀n,q (sel (n+2))=(b n:ℂ):=by
  have hroot(i:ℕ):F (pickValue a b i)=0:=by
    rcases i with _|i
    · exact ha0
    · rcases i with _|i
      · exact ha1
      · exact hbs i
  choose sel hsel using fun i=>hCover (pickValue a b i) (hroot i)
  refine ⟨sel,?_,hsel 0,hsel 1,fun n=>hsel (n+2)⟩
  intro i j h
  apply source_inj a b ha hb
  rw [←hsel i,←hsel j,h]
#print axioms source_inj
#print axioms source_select
end
end LeeYangShellSelectZeros
