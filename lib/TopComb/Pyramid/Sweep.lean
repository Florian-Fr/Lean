module

public import TopComb.Pyramid.Labels

/-!
# Lifting the level-set decomposition to the entire array

A thin band represents exactly one position of the initial sweep.
The relabelled bases yield the first two rows of the array, to which
the triangular iteration applies.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}

open TopComb.ZigzagDistance TopComb.PersistenceModules

variable {hs : Monotone s} (D : Diagrams k f hs n)

/-- A sweep vertex, with the cut indices exposed. -/
def transport (x : Band n) (he : x.left = i) (hf : x.right = j) :
    Slice k (parse D) f s i j := by
  subst i j
  exact sweepFrame D x

theorem transport_fits (x y : Band n) (hi : x.left = i) (hj : x.right = j)
    (ha : y.left = a) (hb : y.right = b) (hu : a ≤ i) (hv : j ≤ b) :
    Fits hs (transport D x hi hj) (transport D y ha hb) hu hv := by
  subst i j a b
  exact sweep_fits D (show x ≤ y from ⟨hu,hv⟩)

/-- Width zero and width one are the level sets and the elementary slabs. -/
def firstRows : Rows k (parse D) f hs n 1 where
  get i j h hn hw := transport D (⟨i+j,by omega⟩ : Band n)
    (by simp only [Band.left]; omega) (by simp only [Band.right]; omega)
  link i j h hn hw := ⟨transport_fits D _ _ _ _ _ _ _ _,transport_fits D _ _ _ _ _ _ _ _⟩

/-- The whole triangle, including both filtrations along its boundary. -/
def gridOf (h : ExactTiles k f hs n) : Grid k (parse D) f hs n :=
  pyramid (firstRows D) h

/-- The level-set diagrams at the traversal positions, in all degrees. -/
def diagrams (hp : ∀ p, IsPointwiseFinite (homology k p (sweep f n hs))) :
    Diagrams k f hs n := by
  intro p
  have := hp p
  exact levelBarcode k p f n hs (t := fun i => (i : ℝ)) (fun _ _ h => Nat.cast_lt.mpr h)

end TopComb.Pyramid
