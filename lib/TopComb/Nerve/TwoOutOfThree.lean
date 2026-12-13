module

public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences: two out of three

Small lemmas on homotopy equivalences, shared by the fiber lemma (`TopComb.Nerve.FiberLemma`) and
the functorial nerve lemma (`TopComb.Nerve.Functorial`).

## Main results

* `TopComb.Nerve.exists_homotopyEquiv_of_homotopic`: a map homotopic to a homotopy equivalence
  is a homotopy equivalence.
* `TopComb.Nerve.exists_homotopyEquiv_of_homotopic_comp`: if `g ∘ f` is homotopic to a homotopy
  equivalence and `g` is one, then so is `f`.
* `TopComb.Nerve.exists_homotopyEquiv_of_comp_left`,
  `TopComb.Nerve.exists_homotopyEquiv_of_comp_right`: two-out-of-three for homotopy
  equivalences.
-/

@[expose] public section

open scoped ContinuousMap

namespace TopComb.Nerve

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map homotopic to (the forward map of) a homotopy equivalence is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_homotopic (e : X ≃ₕ Y) (f : C(X, Y))
    (h : f.Homotopic e.toFun) : ∃ e' : X ≃ₕ Y, ⇑e'.toFun = ⇑f :=
  ⟨{ toFun := f
     invFun := e.invFun
     left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
     right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv }, rfl⟩

/-- **Two out of three.** If `g ∘ f` is homotopic to a homotopy equivalence and `g` is a homotopy
equivalence, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_homotopic_comp (g : Y ≃ₕ Z) (h : X ≃ₕ Z) (f : C(X, Y))
    (H : (g.toFun.comp f).Homotopic h.toFun) : ∃ e : X ≃ₕ Y, ⇑e.toFun = ⇑f := by
  refine exists_homotopyEquiv_of_homotopic (h.trans g.symm) f ?_
  have h₁ : f.Homotopic ((g.invFun.comp g.toFun).comp f) := by
    have := g.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)
    rwa [ContinuousMap.id_comp] at this
  exact h₁.trans ((ContinuousMap.Homotopic.refl g.invFun).comp H)

/-- **Two-out-of-three, left cancellation.** If `g` and `g ∘ f` are homotopy equivalences, so is
`f`. -/
theorem exists_homotopyEquiv_of_comp_left {f : C(X, Y)} {g : C(Y, Z)}
    (hg : ∃ e : Y ≃ₕ Z, e.toFun = g) (hgf : ∃ e : X ≃ₕ Z, e.toFun = g.comp f) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨eg, rfl⟩ := hg
  obtain ⟨egf, hegf⟩ := hgf
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_homotopic_comp eg egf f (hegf ▸ .refl _)
  exact ⟨e, DFunLike.coe_injective he⟩

/-- **Two-out-of-three, right cancellation.** If `f` and `g ∘ f` are homotopy equivalences, so is
`g`. -/
theorem exists_homotopyEquiv_of_comp_right {f : C(X, Y)} {g : C(Y, Z)}
    (hf : ∃ e : X ≃ₕ Y, e.toFun = f) (hgf : ∃ e : X ≃ₕ Z, e.toFun = g.comp f) :
    ∃ e : Y ≃ₕ Z, e.toFun = g := by
  obtain ⟨ef, rfl⟩ := hf
  obtain ⟨egf, hegf⟩ := hgf
  have h1 : (ef.symm.trans egf).toFun = g.comp (ef.toFun.comp ef.invFun) := by
    refine ContinuousMap.ext fun b ↦ ?_
    change egf.toFun (ef.invFun b) = g (ef.toFun (ef.invFun b))
    rw [hegf]
    rfl
  have hg : g.Homotopic (ef.symm.trans egf).toFun := by
    rw [h1]
    simpa only [ContinuousMap.comp_id] using
      ((ContinuousMap.Homotopic.refl g).comp ef.right_inv).symm
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_homotopic (ef.symm.trans egf) g hg
  exact ⟨e, DFunLike.coe_injective he⟩

end TopComb.Nerve
