module

public import TopComb.ThinBands.Sweep

/-!
# Only degree zero occurs in an elementary graph sweep

Every barcode occurrence contributes a nonzero vector at each
occupied position. The outer samples are empty, and the inner
positions have no homology in positive degree.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

open CategoryTheory.Limits TopComb.ZigzagDistance

variable {G : Network.{u}} {u : G.Space} {n p : ℕ} {s : ℕ → ℝ}
  {hs : Monotone s} {k : Type u} [Field k] {τ : Band n → ℝ}

/-- The occupied position supports a nonzero class. -/
theorem occupied
    (D : Barcode τ (homology k p (sweep (fun x => dist x u) n hs)))
    (z : D.Label) (x : Band n) (hx : τ x ∈ Icc (D.point z).birth (D.point z).death) :
    ¬ IsZero ((homology k p (sweep (fun x => dist x u) n hs)).obj x) := by
  intro h
  have := ModuleCat.subsingleton_of_isZero h
  exact (D.decomposition.basis x).ne_zero ⟨z,hx⟩ (Subsingleton.elim _ _)

/-- No nonzero degree can contribute an occurrence to an elementary sweep. -/
theorem degree_zero
    (h : ∀ i < n, (G.exceptional u ∩ Icc (s i) (s (i+1))).Subsingleton)
    (D : Barcode τ (homology k p (sweep (fun x => dist x u) n hs)))
    (z : D.Label) : p = 0 := by
  obtain ⟨x,hx⟩ := D.birth z
  by_contra hn
  exact occupied D z x ⟨hx.ge,hx.le.trans (D.point z).ordered⟩
    (sweep_vanish G u h hs k (Nat.pos_of_ne_zero hn) x)

/-- At the two outside samples there are no level-set points. -/
theorem empty_at_end (hl : s 0 < 0) (hr : G.height < s n)
    (x : Band n) (hx : x.index = 0 ∨ x.index = 2*n) :
    IsEmpty {v : G.Space // dist v u ∈ Band.slab s x} := by
  constructor
  rintro ⟨v,hv⟩
  rcases hx with he | he
  · have hy : x.right = 0 := by unfold Band.right; omega
    have hu : dist v u ≤ s x.right := hv.2
    rw [hy] at hu
    exact hl.not_ge (dist_nonneg.trans hu)
  have hy : x.left = n := by unfold Band.left; omega
  have hu : s x.left ≤ dist v u := hv.1
  rw [hy] at hu
  exact hr.not_ge (hu.trans (G.bound v u))

theorem interior
    (h : ∀ i < n, (G.exceptional u ∩ Icc (s i) (s (i+1))).Subsingleton)
    (hl : s 0 < 0) (hr : G.height < s n)
    (D : Barcode τ (homology k p (sweep (fun x => dist x u) n hs)))
    (z : D.Label) (x : Band n) (hx : τ x ∈ Icc (D.point z).birth (D.point z).death) :
    0 < x.index ∧ x.index < 2*n := by
  obtain rfl := degree_zero h D z
  by_contra hn
  have hem := empty_at_end (u := u) hl hr x (by have := x.bound; omega)
  apply occupied D z x hx
  exact isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of k k)
    (TopCat.of {v : G.Space // dist v u ∈ Band.slab s x})

end TopComb.ThinBands
