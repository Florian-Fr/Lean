module

public import TopComb.ShellableCount.Decode
public import TopComb.ShellableCount.Tree

/-!
# Reading a rooted tree from a word

A breadth-first list puts children in lexicographic order of parent number
and port. In two identical words these ordered lists agree. This recovers
the parent assignment without storing facet numbers in the alphabet.
-/

@[expose] public section

namespace TopComb.ShellableCount

/-- A word of local symbols with empty positions available for padding. -/
abbrev Tape (d M : ℕ) := Fin M → Option (Symbol d)

namespace Net

variable {V W : Type} {d M : ℕ}

/-- Breadth-first numbering compatible with a given word. -/
structure Reading (A : Net V d) (f : Tape d M) where
  /-- Position of each facet in the word. -/
  num : V → Fin M
  inj : Function.Injective num
  here : ∀ v, f (num v) = some (A.symbol v)
  full : ∀ i, f i ≠ none → ∃ v, num v = i
  start : (num A.root).val = 0
  sorted : ∀ u v, u ≠ A.root → v ≠ A.root →
    (num u < num v ↔ num (A.par u) < num (A.par v) ∨
      (num (A.par u) = num (A.par v) ∧ A.port u < A.port v))

theorem exists_reading [Finite V] (A : Net V d) (h : Nat.card V ≤ M) :
    ∃ f : Tape d M, Nonempty (A.Reading f) := by
  classical
  obtain ⟨q,hq,hlt⟩ := tree_order A.rank A.root A.par A.port A.root_eq A.earlier
    (fun _ _ => A.port_unique)
  let f (i : Fin M) := if hi : i.val < Nat.card V then
      some (A.symbol (q.symm ⟨i.val,hi⟩)) else none
  let num (v : V) := Fin.castLE h (q v)
  refine ⟨f,⟨⟨num, (Fin.castLEEmb h).injective.comp q.injective, ?_, ?_, hq, ?_⟩⟩⟩
  · intro v
    simp [num,f]
  · intro i hi
    by_cases hi' : i.val < Nat.card V
    · exact ⟨q.symm ⟨i.val, hi'⟩, by simp [num]⟩
    simp [f, hi'] at hi
  · intro u v hu hv
    simpa [num] using hlt u v hu hv

namespace Reading

variable {A : Net V d} {B : Net W d} {f : Tape d M}

/-- Matching positions define a bijection of the facets. -/
theorem match_num (a : A.Reading f) (b : B.Reading f) :
    ∃ e : V ≃ W, ∀ v, b.num (e v) = a.num v := by
  choose g hg using fun v =>
    b.full (a.num v) (by rw [a.here]; exact Option.some_ne_none _)
  have hi : Function.Injective g := by
    intro u v he
    apply a.inj
    rw [← hg, ← hg, he]
  have hs : Function.Surjective g := by
    intro w
    obtain ⟨v,hv⟩ := a.full (b.num w) (by rw [b.here]; exact Option.some_ne_none _)
    exact ⟨v,b.inj ((hg v).trans hv)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩, hg⟩

/-- Identical words synchronize the facet trees. -/
theorem sync [Finite V] (a : A.Reading f) (b : B.Reading f) :
    ∃ e : V ≃ W, A.Sync B e := by
  classical
  obtain ⟨e,he⟩ := a.match_num b
  have hroot : e A.root = B.root :=
    b.inj (Fin.ext (by rw [he,a.start,b.start]))
  have hdata (v) : A.symbol v = B.symbol (e v) := by
    apply Option.some.inj
    rw [← a.here,← b.here,he]
  let U := {v : V // v ≠ A.root}
  have hex (x : U) : ∃ y : U, B.par (e y.val) = e (A.par x.val) ∧
      B.port (e y.val) = A.port x.val := by
    have hc : A.ChildAt (A.par x.val) (A.port x.val) := ⟨x.val,x.property,rfl,rfl⟩
    obtain ⟨w,hw,hp,hi⟩ := (childAt_iff (hdata _)).mp hc
    obtain ⟨y,rfl⟩ := e.surjective w
    exact ⟨⟨y,fun h => hw (h ▸ hroot)⟩, hp, hi⟩
  choose g hg using hex
  let : LinearOrder U := LinearOrder.lift' (fun x => a.num x.val)
    (fun _ _ h => Subtype.ext (a.inj h))
  have hn (x : U) : e (g x).val ≠ B.root := by
    rw [← hroot]
    exact e.injective.ne (g x).property
  have hm : StrictMono g := by
    intro x y hxy
    change a.num (g x).val < a.num (g y).val
    rw [← he, ← he, b.sorted _ _ (hn x) (hn y), (hg x).1, (hg y).1,
      (hg x).2, (hg y).2, he, he, ← a.sorted _ _ x.property y.property]
    exact hxy
  refine ⟨e, hroot, ?_, hdata⟩
  intro v
  by_cases hv : v = A.root
  · rw [hv,A.root_eq,hroot,B.root_eq]
  have hp := (hg ⟨v,hv⟩).1
  rw [hm.eq_id] at hp
  exact hp.symm

end Reading
end Net
end TopComb.ShellableCount
