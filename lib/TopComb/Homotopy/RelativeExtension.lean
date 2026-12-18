module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.Extension
public import TopComb.CellAction.EquivariantExtension

@[expose] public section

/-!
# Extension of maps from a subcomplex into an `(n - 1)`-connected space

Let `K` be an abstract simplicial complex of dimension at most `n` (on any vertex type; it need
not be finite or locally finite) and let `P` be a subcomplex, given as a precomplex (a family of
nonempty finite sets closed under nonempty subsets; faces of `P` outside `K` play no role). If
`Y` is `(n - 1)`-connected, every map from the polyhedron of `P` inside `|K|` (the points whose
support is a face of `P`) to `Y` extends to `|K|`
(`TopComb.HomotopyExtension.exists_extension_of_isConnBelow`). The same holds for a map out of
the realization of a subcomplex `K₀ ≤ K`, extended along the realization of the inclusion
(`TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow`).

The proof orders the vertices (by a well-order, which the statements do not mention), so that
`|K|` carries the CW structure `realizationCWComplex` whose `m`-cells are the faces with `m + 1`
vertices. The points with support in `P` form a subcomplex (`supportSubcomplex`), `|K|` is a CW
complex relative to it, and every cell has dimension at most `n`. The boundary sphere of an
`m`-cell, `m ≤ n`, has only null-homotopic maps into `Y`
(`TopComb.CellAction.exists_extension_of_isConnBelow`), so TauCeti's extension lemma
`TauCeti.exists_extension_of_nullhomotopic` applies.

This is the extension step in the proof of Bredon, *Introduction to Compact Transformation
Groups*, Lemma II.9.1 (p. 104; the step is on p. 105): a map of the subpolyhedron `|K(𝒰|A)|` of
the `n`-dimensional polyhedron `|K(𝒰)|` into an `(n - 1)`-connected polyhedron extends to
`|K(𝒰)|`.
-/

noncomputable section

open Set Topology Metric Topology.RelCWComplex

namespace TopComb.HomotopyExtension

open AbstractSimplicialComplex

variable {ι : Type*}

section Order

variable [LinearOrder ι] (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι)

attribute [local instance] realizationCWComplex

omit [LinearOrder ι] in
/-- **Supports are nonempty.** The support of a point of a realization is nonempty. -/
theorem support_nonempty (x : K.Realization) : x.1.support.Nonempty :=
  K.isRelLowerSet_faces.prop_of_mem (support_mem K x)

/-- **The polyhedron of a precomplex as a CW subcomplex.** For linearly ordered vertices, the
points of `|K|` whose support is a face of a precomplex `P` form a subcomplex of the CW structure
`realizationCWComplex K`; its cells are the faces of `K` that are faces of `P`. -/
def supportSubcomplex : CWComplex.Subcomplex (univ : Set K.Realization) :=
  CWComplex.Subcomplex.mk' _ {x : K.Realization | x.1.support ∈ P}
    (fun n => {c | (realizationCellEquiv K n c).1.1 ∈ P})
    (fun n c => by
      intro x hx
      have h := closedCell_realizationCellEquiv_symm K (realizationCellEquiv K n c)
      rw [Equiv.symm_apply_apply] at h
      have hx' : x ∈ ({x : Realization K | x.1.support ⊆ (realizationCellEquiv K n c).1.1} :
          Set _) := h ▸ hx
      exact P.isRelLowerSet_faces.mem_of_le c.2 hx' (support_nonempty K x))
    (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, c, hx⟩
        have h := openCell_realizationCellEquiv_symm K (realizationCellEquiv K n c)
        rw [Equiv.symm_apply_apply] at h
        have hx' : x ∈ ({x : Realization K | x.1.support = (realizationCellEquiv K n c).1.1} :
            Set _) := h ▸ hx
        change x.1.support ∈ P
        rw [show x.1.support = _ from hx']
        exact c.2
      · intro hx
        have hface : x.1.support ∈ K := support_mem K x
        let n := x.1.support.card - 1
        have hcard : x.1.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr (support_nonempty K x))).symm
        let c : RealizationCell K n := ⟨⟨x.1.support, hface⟩, hcard⟩
        refine ⟨n, ⟨(realizationCellEquiv K n).symm c, by
          change ((realizationCellEquiv K n) ((realizationCellEquiv K n).symm c)).1.1 ∈ P
          rw [Equiv.apply_symm_apply]
          exact hx⟩, ?_⟩
        have h := openCell_realizationCellEquiv_symm K c
        change x ∈ RelCWComplex.openCell n ((realizationCellEquiv K n).symm c)
        rw [h]
        rfl)

/-- **Points of the support subcomplex.** The points of `supportSubcomplex K P` are the points
whose support is a face of `P`. -/
theorem coe_supportSubcomplex :
    ((supportSubcomplex K P : CWComplex.Subcomplex (univ : Set K.Realization)) :
      Set K.Realization) = {x : K.Realization | x.1.support ∈ P} := rfl

variable {P}

/-- **Extension into an `(n - 1)`-connected space, ordered vertices.** For linearly ordered
vertices and faces with at most `n + 1` vertices, every map from the polyhedron of a precomplex
`P` in `|K|` to an `(n - 1)`-connected space extends to `|K|`. -/
theorem exists_extension_of_isConnBelow_of_linearOrder {n : ℕ}
    (hK : ∀ σ ∈ K, σ.card ≤ n + 1)
    {Y : Type*} [TopologicalSpace Y] (hY : TopologicalSpace.IsConnBelow n Y)
    (f : C({x : K.Realization // x.1.support ∈ P}, Y)) :
    ∃ F : C(K.Realization, Y), ∀ x, F x.1 = f x := by
  let E := supportSubcomplex K P
  have hnull : ∀ m, Nonempty (@cell _ _ (univ : Set K.Realization) _ E.relCWComplex m) →
      ∀ g : C(sphere (0 : Fin m → ℝ) 1, Y), g.Nullhomotopic := by
    rintro m ⟨c₀⟩ g
    let c : RealizationCell K m := realizationCellEquiv K m (E.relCWComplexCellEquiv m c₀).1
    have hm : m ≤ n := by
      have h1 := c.2
      have h2 := hK _ c.1.2
      omega
    obtain ⟨ψ, hψ⟩ := TopComb.CellAction.exists_extension_of_isConnBelow hY hm g
    refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).2
      ⟨ψ.comp ⟨Subtype.val, continuous_subtype_val⟩, fun y => ?_⟩
    exact hψ y.1 y.2
  obtain ⟨F, hF⟩ := @TauCeti.exists_extension_of_nullhomotopic _ _ _ (univ : Set K.Realization)
    (E : Set K.Realization) E.relCWComplex Y _ hnull f
  exact ⟨F.comp ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩, fun x => hF x⟩

end Order

variable (K : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}

/-- **Extension from a subcomplex into an `(n - 1)`-connected space**, for a complex whose faces
have at most `n + 1` vertices: every map from the polyhedron of a precomplex `P` in `|K|` (the
points whose support is a face of `P`) to an `(n - 1)`-connected space extends to `|K|`. -/
theorem exists_extension_of_isConnBelow_of_card_le {n : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ n + 1)
    {Y : Type*} [TopologicalSpace Y] (hY : TopologicalSpace.IsConnBelow n Y)
    (f : C({x : K.Realization // x.1.support ∈ P}, Y)) :
    ∃ F : C(K.Realization, Y), ∀ x, F x.1 = f x := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact exists_extension_of_isConnBelow_of_linearOrder K hK hY f

/-- **Extension from a subcomplex into an `(n - 1)`-connected space.** Let `K` be a simplicial
complex of dimension at most `n` and `P` a subcomplex, given as a precomplex. If `Y` is
`(n - 1)`-connected, every map from the polyhedron of `P` in `|K|` (the points whose support is a
face of `P`) to `Y` extends to `|K|`.

This is the extension step of Bredon, *Introduction to Compact Transformation Groups*,
Lemma II.9.1 (p. 104). -/
theorem exists_extension_of_isConnBelow {n : ℕ} (hK : K.dimension ≤ n)
    {Y : Type*} [TopologicalSpace Y] (hY : TopologicalSpace.IsConnBelow n Y)
    (f : C({x : K.Realization // x.1.support ∈ P}, Y)) :
    ∃ F : C(K.Realization, Y), ∀ x, F x.1 = f x := by
  refine exists_extension_of_isConnBelow_of_card_le K (fun σ hσ => ?_) hY f
  have h := (dimension_le_iff.1 hK) σ hσ
  have h' : σ.card - 1 ≤ n := by exact_mod_cast h
  omega

/-- **Extension from the realization of a subcomplex into an `(n - 1)`-connected space.** If
`K₀ ≤ K`, `K` has dimension at most `n` and `Y` is `(n - 1)`-connected, every map
`|K₀| → Y` is the restriction of a map `|K| → Y` along the realization of the inclusion. -/
theorem exists_extension_realizationMap_of_isConnBelow {K₀ : AbstractSimplicialComplex ι}
    (h : K₀ ≤ K) {n : ℕ} (hK : K.dimension ≤ n)
    {Y : Type*} [TopologicalSpace Y] (hY : TopologicalSpace.IsConnBelow n Y)
    (f : C(K₀.Realization, Y)) :
    ∃ F : C(K.Realization, Y), F.comp ⟨realizationMap h, continuous_realizationMap h⟩ = f := by
  -- The realization of the inclusion is a homeomorphism onto the polyhedron of `K₀` in `|K|`.
  have hemb := isClosedEmbedding_realizationMap h
  let S : Set K.Realization := {x | x.1.support ∈ K₀.toPreAbstractSimplicialComplex}
  have hr : range (realizationMap h) = S := by
    ext x
    exact mem_range_realizationMap h x
  let e : K₀.Realization ≃ₜ S := (hemb.toIsEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)
  obtain ⟨F, hF⟩ :=
    exists_extension_of_isConnBelow K hK hY (f.comp (e.symm : C(S, K₀.Realization)))
  refine ⟨F, ContinuousMap.ext fun y => ?_⟩
  have := hF (e y)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    Homeomorph.symm_apply_apply] at this
  exact this

end TopComb.HomotopyExtension
