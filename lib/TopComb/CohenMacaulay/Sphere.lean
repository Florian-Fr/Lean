module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TopComb.CohenMacaulay.Basic
public import TopComb.Dimension.Sphere

/-!
# Combinatorial spheres and balls are Cohen–Macaulay

A combinatorial `n`-sphere is a complex that is stellar equivalent to the boundary of a simplex of
dimension `n + 1`, a combinatorial `n`-ball is a complex that is stellar equivalent to a simplex of
dimension `n`, and in a combinatorial `n`-manifold the links of the vertices are combinatorial
spheres or balls of dimension `n - 1`.

* `TopComb.isHomotopyCohenMacaulay_of_isCombinatorialSphere`,
  `TopComb.isHomotopyCohenMacaulay_of_isCombinatorialBall`: **combinatorial spheres and balls are
  homotopy Cohen–Macaulay**.
* `TopComb.isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold`: a combinatorial `n`-manifold is
  homotopy Cohen–Macaulay if and only if it is `(n - 1)`-connected.
* `TopComb.isCohenMacaulay_iff_of_isCombinatorialManifold`: it is Cohen–Macaulay over `R` if and
  only if its reduced homology with coefficients in `R` vanishes below the degree `n`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- A combinatorial `n`-sphere is `(n - 1)`-connected. -/
theorem isConnBelow_poly_of_isCombinatorialSphere (h : IsCombinatorialSphere K n) :
    IsConnBelow n (Nerve.Poly K) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_sphere
    (A := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top K)
  exact (IsConnBelow.homeomorph_iff e n).2 (isConnBelow_sphere_of_finrank (by simp))

/-- A combinatorial ball is contractible. -/
theorem isConnBelow_poly_of_isCombinatorialBall (h : IsCombinatorialBall K n) (m : ℕ) :
    IsConnBelow m (Nerve.Poly K) :=
  have : ContractibleSpace (Nerve.Poly K) := h.contractibleSpace
    (A := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top K)
  IsConnBelow.of_contractibleSpace m

/-- The links of the nonempty faces of a combinatorial manifold are highly connected. -/
theorem isConnBelow_poly_link_of_isCombinatorialManifold (h : IsCombinatorialManifold K n)
    {σ τ : Finset ι} (hσ : σ ∈ K) (hτ : τ ∈ link K σ) :
    IsConnBelow (τ.card - 1) (Nerve.Poly (link K σ)) := by
  have h₁ := card_le_of_mem_link h.isPure hτ
  have h₂ := card_pos.2 ((link K σ).isRelLowerSet_faces hτ).1
  rcases h.isCombinatorialSphere_or_isCombinatorialBall_link hσ (by omega) with h' | h'
  · exact (isConnBelow_poly_of_isCombinatorialSphere h').mono (by omega)
  · exact isConnBelow_poly_of_isCombinatorialBall h' _

/-- A combinatorial `n`-manifold is homotopy Cohen–Macaulay if and only if it is
`(n - 1)`-connected. -/
theorem isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold (h : IsCombinatorialManifold K n)
    (hne : K ≠ ⊥) : IsHomotopyCohenMacaulay K ↔ IsConnBelow n (Nerve.Poly K) := by
  constructor
  · intro h'
    obtain ⟨τ, hτ, hτn⟩ := exists_mem_link_card_eq h.isPure hne empty_mem_augFaces (Nat.zero_le n)
    rw [link_empty] at hτ
    have := h'.isConnBelow hτ
    rwa [hτn] at this
  · intro h' σ hσ τ hτ
    rcases hσ with rfl | hσ
    · rw [link_empty] at hτ ⊢
      exact h'.mono (by have := h.isPure.card_le hτ; omega)
    · exact isConnBelow_poly_link_of_isCombinatorialManifold h hσ hτ

/-- A combinatorial `n`-manifold is Cohen–Macaulay over `R` if and only if its reduced homology with
coefficients in `R` vanishes in all degrees below `n`. The vertex set may be any set that is small,
for instance finite or countable, or in `Type`. -/
theorem isCohenMacaulay_iff_of_isCombinatorialManifold [Small.{0} ι] {R : Type*} [CommRing R]
    (h : IsCombinatorialManifold K n) (hne : K ≠ ⊥) :
    IsCohenMacaulay R K ↔ IsAcyclicBelow R K (n + 1) := by
  constructor
  · intro h'
    obtain ⟨τ, hτ, hτn⟩ := exists_mem_link_card_eq h.isPure hne empty_mem_augFaces (Nat.zero_le n)
    rw [link_empty] at hτ
    have := h'.isAcyclicBelow hτ
    rwa [hτn] at this
  · intro h' σ hσ τ hτ
    rcases hσ with rfl | hσ
    · rw [link_empty] at hτ ⊢
      exact h'.mono (h.isPure.card_le hτ)
    · have h₁ := isAcyclicBelow_of_isConnBelow (R := R)
        (isConnBelow_poly_link_of_isCombinatorialManifold h hσ hτ)
      rwa [Nat.sub_add_cancel (card_pos.2 ((link K σ).isRelLowerSet_faces hτ).1)] at h₁

/-- **Combinatorial spheres are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_of_isCombinatorialSphere (h : IsCombinatorialSphere K n) :
    IsHomotopyCohenMacaulay K := by
  rcases eq_or_ne K ⊥ with rfl | hne
  · exact isHomotopyCohenMacaulay_bot
  · exact (isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold h.isCombinatorialManifold hne).2
      (isConnBelow_poly_of_isCombinatorialSphere h)

/-- **Combinatorial balls are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_of_isCombinatorialBall (h : IsCombinatorialBall K n) :
    IsHomotopyCohenMacaulay K := by
  rcases eq_or_ne K ⊥ with rfl | hne
  · exact isHomotopyCohenMacaulay_bot
  · exact (isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold h.isCombinatorialManifold hne).2
      (isConnBelow_poly_of_isCombinatorialBall h n)

end TopComb
