module

public import TopComb.Carriers.VertexCarrier
public import TopComb.Simplicial.EdgePathCocycle
public import TopComb.StrictImplications.AcyclicComplex
public import TopComb.StrictImplications.MaskLinks
public import TopComb.StrictImplications.TwoDimensional

/-!
# An acyclic complex that is not simply connected

* `TopComb.StrictImplications.edgeCocycleProd_eq_one`: in a simply connected complex the product of
  a cocycle along a closed path of edges is trivial.
* `TopComb.StrictImplications.not_simplyConnectedSpace_acyclicComplex`,
  `TopComb.StrictImplications.not_contractibleSpace_acyclicComplex`: the complex
  `TopComb.StrictImplications.acyclicComplex` is not simply connected, so it is not contractible.
  The proof is a cocycle on the edges with values in the permutations of five points whose product
  along the closed path `0, 1, 3, 0` is not the identity.
* `TopComb.StrictImplications.isCohenMacaulay_acyclicComplex`,
  `TopComb.StrictImplications.not_isHomotopyCohenMacaulay_acyclicComplex`: the links of the vertices
  are connected, so the complex is Cohen–Macaulay over the integers, but it is not homotopy
  Cohen–Macaulay.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb.StrictImplications

/-! ### A criterion for spaces that are not simply connected -/

/-- The product of a cocycle along a closed path of edges is trivial if the space of the complex is
simply connected. -/
theorem edgeCocycleProd_eq_one {ι : Type*} {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]
    {w : ι → ι → G} (hw : IsEdgeCocycle K w) [SimplyConnectedSpace K.Realization] {v : ι}
    (p : K.EdgePath v v) : edgeCocycleProd w p = 1 := by
  have h : (AbstractSimplicialComplex.EdgePathClass.mk p : K.EdgePathGroup v) = 1 :=
    (K.edgePathGroupMulEquivFundamentalGroup v).injective (Subsingleton.elim _ _)
  rw [← hw.edgePathGroupHom_mk p, h, map_one]

/-! ### The fundamental group -/

/-- The values of a cocycle on the edges `{a, b}` with `a < b`, as maps of five points. On the edges
that are not listed the value is the identity. -/
def acyclicLabels : List ((Fin 10 × Fin 10) × (Fin 5 → Fin 5)) :=
  [((1, 3), ![3, 2, 4, 1, 0]), ((1, 6), ![3, 2, 4, 1, 0]), ((1, 9), ![4, 0, 1, 2, 3]),
   ((2, 3), ![1, 4, 3, 0, 2]), ((2, 4), ![1, 4, 3, 0, 2]), ((2, 5), ![3, 2, 0, 4, 1]),
   ((2, 6), ![1, 4, 3, 0, 2]), ((2, 7), ![2, 0, 4, 1, 3]), ((3, 7), ![4, 3, 1, 0, 2]),
   ((3, 8), ![1, 2, 3, 4, 0]), ((4, 8), ![3, 0, 4, 2, 1]), ((4, 9), ![1, 3, 0, 4, 2]),
   ((5, 6), ![4, 3, 0, 2, 1]), ((5, 8), ![2, 4, 1, 0, 3]), ((6, 7), ![3, 2, 0, 4, 1]),
   ((6, 9), ![2, 4, 3, 1, 0]), ((7, 8), ![2, 4, 1, 0, 3]), ((7, 9), ![1, 3, 0, 4, 2]),
   ((8, 9), ![4, 0, 1, 2, 3])]

/-- The map of five points for a pair of vertices. For `b < a` it is the fourth power of the map
for `(b, a)`, which is the inverse, since the maps in the list have order five. -/
def acyclicLabel (a b : Fin 10) : Fin 5 → Fin 5 :=
  if a ≤ b then (acyclicLabels.lookup (a, b)).getD id
  else ((acyclicLabels.lookup (b, a)).getD id)^[4]

theorem acyclicLabel_acyclicLabel (a b : Fin 10) (x : Fin 5) :
    acyclicLabel a b (acyclicLabel b a x) = x := by
  revert a b x
  decide +kernel

/-- The cocycle on the edges with values in the permutations of five points. -/
def acyclicCocycle (a b : Fin 10) : Equiv.Perm (Fin 5) where
  toFun := acyclicLabel a b
  invFun := acyclicLabel b a
  left_inv := acyclicLabel_acyclicLabel b a
  right_inv := acyclicLabel_acyclicLabel a b

theorem isEdgeCocycle_acyclicCocycle : IsEdgeCocycle acyclicComplex acyclicCocycle := by
  have key : ∀ i, ∀ a ∈ acyclicTriangles i, ∀ b ∈ acyclicTriangles i, ∀ c ∈ acyclicTriangles i,
      ∀ x, acyclicLabel a b (acyclicLabel b c x) = acyclicLabel a c x := by decide +kernel
  intro a b c h
  obtain ⟨σ, hσ, ha, hb, hc⟩ := AbstractSimplicialComplex.isTriangle_iff _ |>.1 h
  obtain ⟨-, i, hi⟩ := mem_acyclicComplex.1 hσ
  exact Equiv.ext (key i a (hi ha) b (hi hb) c (hi hc))

/-- **The complex is not simply connected.** -/
theorem not_simplyConnectedSpace_acyclicComplex :
    ¬ SimplyConnectedSpace acyclicComplex.Realization := by
  intro _
  have hedge : ∀ {a b : Fin 10}, (∃ i, a ∈ acyclicTriangles i ∧ b ∈ acyclicTriangles i) →
      acyclicComplex.IsEdge a b := fun ⟨i, ha, hb⟩ =>
    (AbstractSimplicialComplex.isEdge_iff _).2
      ⟨_, mem_acyclicComplex.2 ⟨⟨_, ha⟩, i, Subset.rfl⟩, ha, hb⟩
  let p : acyclicComplex.EdgePath 0 0 := .cons (v := 1) (hedge (by decide +kernel))
    (.cons (v := 3) (hedge (by decide +kernel)) (.cons (hedge (by decide +kernel)) .nil))
  have h := edgeCocycleProd_eq_one isEdgeCocycle_acyclicCocycle p
  have h' : acyclicCocycle 0 1 * (acyclicCocycle 1 3 * (acyclicCocycle 3 0 * 1)) = 1 := h
  have h₀ := DFunLike.congr_fun h' 0
  revert h₀
  change acyclicLabel 0 1 (acyclicLabel 1 3 (acyclicLabel 3 0 0)) ≠ 0
  decide +kernel

/-- **An acyclic complex need not be contractible.** -/
theorem not_contractibleSpace_acyclicComplex :
    ¬ ContractibleSpace (Nerve.Poly acyclicComplex.toPreAbstractSimplicialComplex) := by
  rw [Carriers.contractibleSpace_poly_self_iff]
  intro _
  exact not_simplyConnectedSpace_acyclicComplex inferInstance

/-! ### Cohen–Macaulay properties -/

/-- **The complex is Cohen–Macaulay over the integers**, and so over every commutative ring. -/
theorem isCohenMacaulay_acyclicComplex :
    IsCohenMacaulay ℤ acyclicComplex.toPreAbstractSimplicialComplex := by
  refine isCohenMacaulay_of_link_singleton (fun σ hσ => ?_) (isAcyclicBelow_acyclicComplex 3)
    fun v _ => ?_
  · obtain ⟨-, i, hi⟩ := mem_acyclicComplex.1 hσ
    exact (card_le_card hi).trans (card_acyclicTriangles i).le
  · have h₁ : ∀ v : Fin 10, checkConnected 10 (linkMasks acyclicMasks v) = true := by
      decide +kernel
    have h₂ : ∀ v : Fin 10, ∃ g ∈ linkMasks acyclicMasks v, ∃ a, a ∈ maskFace 10 g := by
      decide +kernel
    rw [acyclicComplex_eq_ofMasks, link_ofMasks]
    obtain ⟨g, hg, a, ha⟩ := h₂ v
    exact isAcyclicBelow_two_iff.2 ⟨⟨a, mem_ofMasks.2 ⟨singleton_nonempty a, g, hg,
      singleton_subset_iff.2 ha⟩⟩, reflTransGen_ofMasks (h₁ v)⟩

/-- **Cohen–Macaulay complexes over the integers need not be homotopy Cohen–Macaulay.** -/
theorem not_isHomotopyCohenMacaulay_acyclicComplex :
    ¬ IsHomotopyCohenMacaulay acyclicComplex.toPreAbstractSimplicialComplex := by
  intro h
  have ht : acyclicTriangles 0 ∈ acyclicComplex.toPreAbstractSimplicialComplex :=
    mem_acyclicComplex.2 ⟨card_pos.1 (by rw [card_acyclicTriangles]; omega), 0, Subset.rfl⟩
  have h₁ := h.isConnBelowDim _ ht
  rw [card_acyclicTriangles, ← IsConnBelow.homeomorph_iff
    (Nerve.realizationHomeomorph acyclicComplex)] at h₁
  exact not_simplyConnectedSpace_acyclicComplex (isConnBelow_two_iff_simplyConnectedSpace.1 h₁)

end TopComb.StrictImplications
