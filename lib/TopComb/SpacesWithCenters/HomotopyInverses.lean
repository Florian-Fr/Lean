module

public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences from one-sided homotopy inverses

* `TopComb.SpacesWithCenters.IsHomotopyEquiv f`: the continuous map `f` has a two-sided homotopy
  inverse. Such a map is the underlying map of a `ContinuousMap.HomotopyEquiv`
  (`IsHomotopyEquiv.nonempty_homotopyEquiv`), and homotopy equivalences compose
  (`IsHomotopyEquiv.comp`).
* `IsHomotopyEquiv.of_left_right`: a map with a left and a right homotopy inverse is a homotopy
  equivalence, as used in Proposition 5.1 and Theorems 6.1 and 9.1 of R. Komendarczyk, *Homotopy
  stability and Vietoris–Rips reconstruction for spaces with centers*, arXiv:2612.46767.
* `IsHomotopyEquiv.of_comp_left`, `IsHomotopyEquiv.homotopic_of_comp_left`: consequences for maps
  followed by a homotopy equivalence.
-/

@[expose] public section

open ContinuousMap

namespace TopComb.SpacesWithCenters

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map is a homotopy equivalence if it has a two-sided homotopy inverse. -/
def IsHomotopyEquiv (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp f).Homotopic (ContinuousMap.id X) ∧
    (f.comp g).Homotopic (ContinuousMap.id Y)

namespace IsHomotopyEquiv

theorem exists_homotopyEquiv {f : C(X, Y)} (hf : IsHomotopyEquiv f) :
    ∃ e : HomotopyEquiv X Y, e.toFun = f := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨⟨f, g, h1, h2⟩, rfl⟩

theorem nonempty_homotopyEquiv {f : C(X, Y)} (hf : IsHomotopyEquiv f) :
    Nonempty (HomotopyEquiv X Y) :=
  hf.exists_homotopyEquiv.nonempty

theorem _root_.ContinuousMap.HomotopyEquiv.isHomotopyEquiv (e : HomotopyEquiv X Y) :
    IsHomotopyEquiv e.toFun := ⟨e.invFun, e.left_inv, e.right_inv⟩

variable (X) in
theorem id : IsHomotopyEquiv (ContinuousMap.id X) :=
  ⟨ContinuousMap.id X, Homotopic.refl _, Homotopic.refl _⟩

theorem comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsHomotopyEquiv g) (hf : IsHomotopyEquiv f) :
    IsHomotopyEquiv (g.comp f) := by
  obtain ⟨e, rfl⟩ := hf.exists_homotopyEquiv
  obtain ⟨e', rfl⟩ := hg.exists_homotopyEquiv
  exact (e.trans e').isHomotopyEquiv

/-- A map with a left homotopy inverse `l` and a right homotopy inverse `r` is a homotopy
equivalence. -/
theorem of_left_right {f : C(X, Y)} {l r : C(Y, X)}
    (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : IsHomotopyEquiv f := by
  refine ⟨r, ?_, hr⟩
  -- `r ≃ l ∘ f ∘ r ≃ l`
  have h : r.Homotopic l := by
    have h1 : ((l.comp f).comp r).Homotopic r := by
      simpa using hl.comp (Homotopic.refl r)
    have h2 : (l.comp (f.comp r)).Homotopic l := by
      simpa using (Homotopic.refl l).comp hr
    exact h1.symm.trans h2
  exact (h.comp (Homotopic.refl f)).trans hl

/-- If `u ∘ f` is homotopic to a homotopy equivalence and `f` has a right homotopy inverse, then
`f` is a homotopy equivalence. -/
theorem of_comp_left {f : C(X, Y)} {u : C(Y, Z)} {i : C(X, Z)} {r : C(Y, X)}
    (hi : IsHomotopyEquiv i) (hu : (u.comp f).Homotopic i)
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : IsHomotopyEquiv f := by
  obtain ⟨j, hj, -⟩ := hi
  refine of_left_right (l := j.comp u) ?_ hr
  exact ((Homotopic.refl j).comp hu).trans hj

/-- Maps that become homotopic after a homotopy equivalence are homotopic. -/
theorem homotopic_of_comp_left {i : C(Y, Z)} (hi : IsHomotopyEquiv i) {f g : C(X, Y)}
    (h : (i.comp f).Homotopic (i.comp g)) : f.Homotopic g := by
  obtain ⟨j, hj, -⟩ := hi
  have h1 : ∀ f : C(X, Y), (j.comp (i.comp f)).Homotopic f := fun f => by
    simpa using hj.comp (Homotopic.refl f)
  exact ((h1 f).symm.trans ((Homotopic.refl j).comp h)).trans (h1 g)

end IsHomotopyEquiv

end TopComb.SpacesWithCenters
