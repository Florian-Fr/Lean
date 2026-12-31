module

public import TopComb.RealPyramid.Visibility

/-!
# Recovering the real barcode with multiplicities

Restrict the canonical real decomposition along the sampling map.
Uniqueness for a finite linear order supplies an equivalence of
occurrences. The cell comparisons determine the whole real interval
of each occurrence.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k) [IsPointwiseFinite V]
variable {I : Type} (b : I → Bar)

theorem matching (h : Constructible S V) (hi : ∀ i, (b i).Interior n)
    (D : IntervalDecomposition ((Sample.times (n := n) S.mono.monotone).toFunctor ⋙ V)
      (fun i => support (b i) n)) :
    ∃ e : I ≃ BarIndex V, ∀ i, barcode V (e i) = lifetime S (b i) := by
  let L := (Sample.times (n := n) S.mono.monotone).toFunctor
  obtain ⟨e,he⟩ := D.exists_equiv (pullback L (intervalDecomposition V))
  let e₁ : {i // (support (b i) n).Nonempty} ≃ I :=
    Equiv.subtypeUnivEquiv (fun i => Pyramid.nonempty (b i) (hi i))
  let e₂ : {a // (L.obj ⁻¹' barcode V a).Nonempty} ≃ BarIndex V :=
    Equiv.subtypeUnivEquiv (seen S V h)
  refine ⟨e₁.symm.trans (e.trans e₂),fun i => recover S V h _ _ (hi i) ?_⟩
  exact he (e₁.symm i)

variable {X : Type u} [TopologicalSpace X] (f : Height X (S.s n))
    (D : Diagrams k f.val S.mono.monotone n)

/-- Occurrences from the sweep contributing to extended degree p. -/
abbrev Color {f : X → ℝ} {s : ℕ → ℝ} {hs : Monotone s} (B : Diagrams k f hs n) (p : ℕ) :=
  {z // p = (parse B z).shifted}

/-- The real-parameter conclusion, on canonical bar indices. -/
theorem recover_extended (h : Correspondence f S.mono.monotone D)
    (p : ℕ) [IsPointwiseFinite (f.extended k p)]
    (hs : Constructible S (f.extended k p)) :
    ∃ e : Color D p ≃ BarIndex (f.extended k p),
      ∀ z, barcode (f.extended k p) (e z) = lifetime S (parse D z.val) :=
  matching S _ (fun z : Color D p => parse D z.val) hs
    (fun z => h.1 z.val) (h.2 p).some

/-- A real interval decomposition in the original occurrence labels. -/
def realDecomposition (h : Correspondence f S.mono.monotone D)
    (p : ℕ) [IsPointwiseFinite (f.extended k p)]
    (hs : Constructible S (f.extended k p)) :
    IntervalDecomposition (f.extended k p)
      (fun z : Color D p => lifetime S (parse D z.val)) := by
  let e := (recover_extended S f D h p hs).choose
  refine (intervalDecomposition _).reindex e.symm ?_
  intro i
  have he : barcode (f.extended k p) (e (e.symm i)) =
      lifetime S (parse D (e.symm i).val) :=
    (recover_extended S f D h p hs).choose_spec (e.symm i)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

end TopComb.RealPyramid
