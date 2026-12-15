module

public import EuclideanRips.Crosspolytope
public import EuclideanRips.Links
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Rips complexes that are normal pseudomanifolds

Section 6 of arXiv:1602.04131. The vertex links of a planar Rips complex that is a
`2`-dimensional normal pseudomanifold are squares `O_1` (`links_two`), so by the crosspolytope
characterization (`exists_crossBoundary_of_links`) the complex is the octahedron.

* `proposition_6_2`: Proposition 6.2, a planar Rips complex at scale `1` that is a
  `2`-dimensional normal pseudomanifold is the octahedron `O_2` on `6` points.
* `theorem_6_3`: Theorem 6.3, a planar Rips complex at scale `1` that is a `d`-dimensional
  normal pseudomanifold, `d ≥ 2`, is isomorphic to `O_d`.
* `theorem_IV`: Theorem IV, the same for induced subcomplexes of planar Rips complexes.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb
open TopComb.Pseudomanifold (IsNormalPseudomanifold)

namespace EuclideanRips

local notation "E2" => EuclideanSpace ℝ (Fin 2)

open Classical in
/-- Proposition 6.2 of arXiv:1602.04131: a planar Rips complex at scale `1` that is a
`2`-dimensional normal pseudomanifold has `6` vertices and is isomorphic to the octahedron
`O_2`. -/
theorem proposition_6_2 (X : Finset E2) (hX : IsNormalPseudomanifold (Rips X 1) 2) :
    X.card = 6 ∧ ∃ f : Fin 3 × Bool ↪ E2, Finset.univ.map f = X ∧
      Rips X 1 = (Nerve.crossBoundary 3).map f := by
  obtain ⟨f, hfX, hf⟩ :=
    exists_crossBoundary_of_links le_rfl X hX.isConnectedComplex (links_two X hX)
  refine ⟨?_, f, hfX, hf⟩
  rw [← hfX, Finset.card_map, Finset.card_univ]
  rfl

open Classical in
/-- Theorem 6.3 of arXiv:1602.04131: a planar Rips complex at scale `1` that is a
`d`-dimensional normal pseudomanifold, `d ≥ 2`, is isomorphic to `O_d`. -/
theorem theorem_6_3 {d : ℕ} (hd : 2 ≤ d) (X : Finset E2)
    (hX : IsNormalPseudomanifold (Rips X 1) d) :
    ∃ f : Fin (d + 1) × Bool ↪ E2, Finset.univ.map f = X ∧
      Rips X 1 = (Nerve.crossBoundary (d + 1)).map f := by
  induction d, hd using Nat.le_induction generalizing X with
  | base => exact (proposition_6_2 X hX).2
  | succ d hd ih =>
    refine exists_crossBoundary_of_links (by omega) X hX.isConnectedComplex fun v hv => ?_
    exact ih _ (isNormalPseudomanifold_linkPts (by omega) hX hv)

open Classical in
/-- Theorem IV of arXiv:1602.04131: an induced subcomplex of a planar Rips complex that is a
`d`-dimensional normal pseudomanifold, `d ≥ 2`, is isomorphic to `O_d`. -/
theorem theorem_IV {d : ℕ} (hd : 2 ≤ d) (X : Finset E2) (K : PreAbstractSimplicialComplex E2)
    (hKX : K ≤ Rips X 1) (hind : ∀ σ ∈ Rips X 1, (∀ x ∈ σ, ({x} : Finset E2) ∈ K) → σ ∈ K)
    (hK : IsNormalPseudomanifold K d) :
    ∃ f : Fin (d + 1) × Bool ↪ E2, K = (Nerve.crossBoundary (d + 1)).map f := by
  have hKY : K = Rips (X.filter fun x => ({x} : Finset E2) ∈ K) 1 := by
    apply SetLike.ext
    intro σ
    constructor
    · intro hσ
      obtain ⟨hne, hσX, hpw⟩ := hKX hσ
      refine ⟨hne, fun x hx => Finset.mem_filter.2 ⟨hσX hx, ?_⟩, hpw⟩
      exact (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hx)
        (Finset.singleton_nonempty x)
    · intro hσ
      refine hind σ (Rips_mono (Finset.filter_subset _ X) 1 hσ) fun x hx => ?_
      exact (Finset.mem_filter.1 (hσ.2.1 hx)).2
  rw [hKY] at hK ⊢
  obtain ⟨f, -, hf⟩ := theorem_6_3 hd _ hK
  exact ⟨f, hf⟩

end EuclideanRips
