module

public import TopComb.Carriers.Fibers
public import TopComb.ConnectedMaps.Criterion

/-!
# The fiber theorem for highly connected fibers

Let `f` be a simplicial map from a simplicial complex `K` to a poset `P`, that is, a simplicial map
from `K` to the order complex of `P`. If the fibers `f⁻¹(P_{≥ x})` are `k`-connected for all `x`,
then the map `|K| → |Δ(P)|` is `(k + 1)`-connected: it induces isomorphisms on the homotopy groups
`π_j` for `j ≤ k` and a surjection for `j = k + 1`. In particular `K` is `k`-connected if and only
if `P` is. The complex `K` and the poset `P` are arbitrary.

In the statements `n` is `k + 1`, and `IsConnBelow n` is `(n - 1)`-connectedness.

* `TopComb.ConnectedMaps.isNConnected_realizationMap_of_isConnBelow_Ici`, `…_Iic`: the fiber
  theorem for simplicial maps and the fibers over `P_{≥ x}` or `P_{≤ x}`.
* `TopComb.ConnectedMaps.isNConnected_orderComplexMap_of_isConnBelow_Ici`, `…_Iic`: the fiber
  theorem for order-preserving maps of posets.
* `TopComb.ConnectedMaps.isNConnected_realizationMap_of_isConnBelow_preimage`: simplicial maps of
  complexes with highly connected preimages of simplices.

The theorems for contractible fibers are in `TopComb.Carriers.Fibers`. For the proof, `K` is a full
subcomplex of the *mapping cylinder* `TopComb.ConnectedMaps.cylinder f`, which is homotopy
equivalent to `Δ(P)`, and the criterion of `TopComb.ConnectedMaps.Criterion` applies to this
subcomplex.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128, Proposition 7.6.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 10.5 (ii).
* A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102 (2003), 88–93.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open TopologicalSpace TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.ConnectedMaps

variable {V W P Q : Type*} [PartialOrder P] [PartialOrder Q]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-! ### Connectivity of full subcomplexes of order complexes -/

/-- The complex of all chains in a set `S` has the connectivity of the order complex of `S`. -/
theorem isConnBelow_poly_fullSub_iff {S : Set P} {m : ℕ} :
    IsConnBelow m (Poly (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)) ↔
      IsConnBelow m (orderComplex S).Realization := by
  classical
  have h := orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ S))
  have hr : range (OrderEmbedding.subtype (· ∈ S)) = S := Subtype.range_coe
  rw [hr] at h
  exact (IsConnBelow.homeomorph_iff h m).symm

/-- A poset and its dual have the same connectivity. -/
theorem isConnBelow_orderComplex_orderDual_iff {m : ℕ} :
    IsConnBelow m (orderComplex Pᵒᵈ).Realization ↔ IsConnBelow m (orderComplex P).Realization := by
  classical
  exact IsConnBelow.homeomorph_iff (orderComplexDualHomeomorph P).symm m

/-! ### The mapping cylinder of a simplicial map to a poset -/

section Cylinder

variable [DecidableEq P]

/-- The mapping cylinder of a simplicial map `f` from a complex to a poset `P`. Its vertices are
those of the complex and the elements of `P`; its faces are the unions `σ ∪ τ` of a face `σ` and a
chain `τ`, one of which may be empty, with `t ≤ f v` for `v ∈ σ` and `t ∈ τ`. -/
def cylinder (f : SimplicialMap K.toPreAbstractSimplicialComplex
    (orderComplex P).toPreAbstractSimplicialComplex) : AbstractSimplicialComplex (V ⊕ P) where
  faces := {ρ | ρ.Nonempty ∧ (ρ.toLeft.Nonempty → ρ.toLeft ∈ K) ∧
    (∀ s ∈ ρ.toRight, ∀ t ∈ ρ.toRight, s ≤ t ∨ t ≤ s) ∧
      ∀ v ∈ ρ.toLeft, ∀ t ∈ ρ.toRight, t ≤ f v}
  isRelLowerSet_faces := fun ρ hρ => ⟨hρ.1, fun ρ' h hne => by
    have hl : ρ'.toLeft ⊆ ρ.toLeft := fun v hv =>
      Finset.mem_toLeft.2 (h (Finset.mem_toLeft.1 hv))
    have hr : ρ'.toRight ⊆ ρ.toRight := fun v hv =>
      Finset.mem_toRight.2 (h (Finset.mem_toRight.1 hv))
    exact ⟨hne, fun h' => (K.isRelLowerSet_faces (hρ.2.1 (h'.mono hl))).2 hl h',
      fun s hs t ht => hρ.2.2.1 s (hr hs) t (hr ht),
      fun v hv t ht => hρ.2.2.2 v (hl hv) t (hr ht)⟩⟩
  singleton_mem := by
    rintro (v | t)
    · have h : ({.inl v} : Finset (V ⊕ P)).toLeft = {v} := by ext; simp
      have h' : ({.inl v} : Finset (V ⊕ P)).toRight = ∅ := by ext; simp
      refine ⟨Finset.singleton_nonempty _, fun _ => ?_, ?_, ?_⟩
      · rw [h]
        exact K.singleton_mem v
      · simp [h']
      · simp [h']
    · have h : ({.inr t} : Finset (V ⊕ P)).toLeft = ∅ := by ext; simp
      have h' : ({.inr t} : Finset (V ⊕ P)).toRight = {t} := by ext; simp
      refine ⟨Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · simp [h]
      · simp [h']
      · simp [h]

variable (f : SimplicialMap K.toPreAbstractSimplicialComplex
  (orderComplex P).toPreAbstractSimplicialComplex)

theorem mem_cylinder {ρ : Finset (V ⊕ P)} : ρ ∈ cylinder f ↔ ρ.Nonempty ∧
    (ρ.toLeft.Nonempty → ρ.toLeft ∈ K) ∧ (∀ s ∈ ρ.toRight, ∀ t ∈ ρ.toRight, s ≤ t ∨ t ≤ s) ∧
      ∀ v ∈ ρ.toLeft, ∀ t ∈ ρ.toRight, t ≤ f v := Iff.rfl

/-- The retraction of the mapping cylinder to the order complex. -/
def cylinderProj : SimplicialMap (cylinder f).toPreAbstractSimplicialComplex
    (orderComplex P).toPreAbstractSimplicialComplex where
  toFun := Sum.elim f id
  map_face' {ρ} hρ := by
    obtain ⟨hne, hl, hr, hlr⟩ := hρ
    refine mem_orderComplex_iff'.2 ⟨hne.image _, ?_⟩
    have hK : ∀ v ∈ ρ.toLeft, ∀ w ∈ ρ.toLeft, f v ≤ f w ∨ f w ≤ f v := fun v hv w hw =>
      (mem_orderComplex_iff'.1 (f.map_face (hl ⟨v, hv⟩))).2 _ (Finset.mem_image_of_mem f hv) _
        (Finset.mem_image_of_mem f hw)
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    rcases x with v | s <;> rcases y with w | t
    · exact hK v (Finset.mem_toLeft.2 hx) w (Finset.mem_toLeft.2 hy)
    · exact .inr (hlr v (Finset.mem_toLeft.2 hx) t (Finset.mem_toRight.2 hy))
    · exact .inl (hlr w (Finset.mem_toLeft.2 hy) s (Finset.mem_toRight.2 hx))
    · exact hr s (Finset.mem_toRight.2 hx) t (Finset.mem_toRight.2 hy)

variable [DecidableEq V]

/-- The inclusion of the complex into the mapping cylinder. -/
def cylinderInl : SimplicialMap K.toPreAbstractSimplicialComplex
    (cylinder f).toPreAbstractSimplicialComplex where
  toFun := Sum.inl
  map_face' {σ} hσ := by
    have h1 : (σ.image (Sum.inl : V → V ⊕ P)).toLeft = σ := by ext; simp
    have h2 : (σ.image (Sum.inl : V → V ⊕ P)).toRight = ∅ := by ext; simp
    refine ⟨(K.isRelLowerSet_faces hσ).1.image _, fun _ => ?_, ?_, ?_⟩
    · rw [h1]
      exact hσ
    · simp [h2]
    · simp [h2]

theorem cylinderProj_comp_cylinderInl : (cylinderProj f).comp (cylinderInl f) = f :=
  DFunLike.ext _ _ fun _ => SimplicialMap.comp_apply _ _ _

/-- The part of the cylinder over `P_{≥ x}` is a cone with apex `x`. -/
theorem contractibleSpace_cylinder_Ici (x : P) :
    ContractibleSpace (Poly (fullSub (cylinder f).toPreAbstractSimplicialComplex
      (cylinderProj f ⁻¹' Ici x))) := by
  refine contractibleSpace_poly_top_of_isCone (v := .inr x)
    ⟨⟨(cylinder f).singleton_mem _, ?_⟩, fun ρ hρ => ⟨?_, ?_⟩⟩
  · rw [Finset.coe_singleton, singleton_subset_iff]
    exact le_refl x
  · obtain ⟨⟨hne, hl, hr, hlr⟩, hx⟩ := hρ
    have h1 : (insert (.inr x) ρ).toLeft = ρ.toLeft := by ext; simp
    have h2 : (insert (.inr x) ρ).toRight = insert x ρ.toRight := by ext; simp
    have hxr : ∀ t ∈ ρ.toRight, x ≤ t := fun t ht => hx (Finset.mem_toRight.1 ht)
    have hxl : ∀ v ∈ ρ.toLeft, x ≤ f v := fun v hv => hx (Finset.mem_toLeft.1 hv)
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
    · rw [h1]
      exact hl
    · rw [h2]
      intro s hs t ht
      rcases Finset.mem_insert.1 hs with hs' | hs'
      · rcases Finset.mem_insert.1 ht with ht' | ht'
        · exact .inl (hs'.trans ht'.symm).le
        · exact .inl (hs'.trans_le (hxr t ht'))
      · rcases Finset.mem_insert.1 ht with ht' | ht'
        · exact .inr (ht'.trans_le (hxr s hs'))
        · exact hr s hs' t ht'
    · rw [h1, h2]
      intro v hv t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hxl v hv
      · exact hlr v hv t ht
  · rw [Finset.coe_insert]
    exact insert_subset (le_refl x) hρ.2

/-- The mapping cylinder is homotopy equivalent to the order complex. -/
theorem isWeakHomotopyEquivalence_cylinderProj :
    (cylinderProj f).realizationMap.IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_realizationMap_of_contractible_Ici (cylinderProj f)
    (contractibleSpace_cylinder_Ici f)
  rw [← he]
  exact e.isWeakHomotopyEquivalence

end Cylinder

/-! ### The fiber theorem -/

section Simplicial

variable [DecidableEq P]

/-- **The fiber theorem for highly connected fibers** (D. Quillen, *Homotopy properties of the poset
of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), Proposition 7.6; for simplicial maps,
A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.5 (ii) and p. 1850).
Let `f : K → Δ(P)` be a simplicial map from a simplicial complex to the order complex of a poset. If
for every `x ∈ P` the subcomplex of `K` that is induced on the vertices `v` with `x ≤ f v` is
`(n - 1)`-connected, then `|f|` is an `n`-connected map. Both `K` and `P` may be infinite. -/
theorem isNConnected_realizationMap_of_isConnBelow_Ici {n : ℕ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (hf : ∀ x, IsConnBelow n (Poly (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' Ici x)))) :
    f.realizationMap.IsNConnected n := by
  classical
  have hcomp : f.realizationMap =
      (cylinderProj f).realizationMap.comp (cylinderInl f).realizationMap := by
    rw [← SimplicialMap.realizationMap_comp, cylinderProj_comp_cylinderInl]
  rw [hcomp, (isWeakHomotopyEquivalence_cylinderProj f).isNConnected_comp_iff]
  have hinl : Function.Injective (cylinderInl f) := Sum.inl_injective
  refine isNConnected_realizationMap_of_injective _ hinl (fun σ hσ => ?_) ?_
  · have h1 : (σ.image (Sum.inl : V → V ⊕ P)).toLeft = σ := by ext; simp
    have h2 := hσ.2.1
    rw [show σ.image (cylinderInl f) = σ.image Sum.inl from rfl, h1] at h2
    exact h2 (Finset.image_nonempty.1 hσ.1)
  -- the vertices of the cylinder over the elements above the smallest element of the chain
  let S : Face (cylinder f) →o Set (V ⊕ P) :=
    ⟨fun ρ => {y | y ∈ ρ.1 ∨ ∃ t ∈ ρ.1.toRight, t ≤ cylinderProj f y}, fun ρ ρ' h y hy =>
      hy.imp (fun h' => h h') fun ⟨t, ht, hty⟩ =>
        ⟨t, Finset.mem_toRight.2 (h (Finset.mem_toRight.1 ht)), hty⟩⟩
  have hSx : ∀ ρ : Face (cylinder f), ¬ (ρ.1 : Set (V ⊕ P)) ⊆ range (cylinderInl f) →
      ∃ x, S ρ = cylinderProj f ⁻¹' Ici x := by
    intro ρ hρ
    obtain ⟨y, hy, hyr⟩ := not_subset.1 hρ
    obtain ⟨-, -, hr, hlr⟩ := ρ.2
    have hne : ρ.1.toRight.Nonempty := by
      rcases y with v | t
      · exact absurd ⟨v, rfl⟩ hyr
      · exact ⟨t, Finset.mem_toRight.2 hy⟩
    obtain ⟨x, hx, hmin⟩ := ρ.1.toRight.exists_minimal hne
    have hx' : ∀ t ∈ ρ.1.toRight, x ≤ t := fun t ht =>
      (hr x hx t ht).elim id fun h => hmin ht h
    refine ⟨x, Set.ext fun z => ⟨?_, fun h => .inr ⟨x, hx, h⟩⟩⟩
    rintro (hz | ⟨t, ht, htz⟩)
    · rcases z with v | t
      · exact hlr v (Finset.mem_toLeft.2 hz) x hx
      · exact hx' t (Finset.mem_toRight.2 hz)
    · exact (hx' t ht).trans htz
  refine isNConnected_poly_fullSub_of_vertexSets (range (cylinderInl f)) S (fun ρ v hv => .inl hv)
    (fun ρ hρ hc => ?_) fun ρ hρ _ => ?_
  · obtain ⟨x, hx⟩ := hSx ρ hρ
    rw [hx]
    have hmap : (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' Ici x)).map
        (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ P) =
        fullSub (cylinder f).toPreAbstractSimplicialComplex
          (cylinderProj f ⁻¹' Ici x ∩ range (cylinderInl f)) := by
      refine SetLike.ext fun τ => ?_
      rw [mem_map_iff]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨(cylinderInl f).map_face hσ.1, ?_⟩
        rw [Finset.coe_image]
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hσ.2 hv, v, rfl⟩
      · rintro ⟨hτ, hr⟩
        have h1 : τ.toLeft.image (Sum.inl : V → V ⊕ P) = τ := by
          ext y
          constructor
          · intro hy
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
            exact Finset.mem_toLeft.1 hv
          · intro hy
            obtain ⟨v, rfl⟩ := (hr hy).2
            exact Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 hy)
        have hne : τ.toLeft.Nonempty := by
          have := hτ.1
          rw [← h1] at this
          exact Finset.image_nonempty.1 this
        exact ⟨τ.toLeft, ⟨hτ.2.1 hne, fun v hv => (hr (Finset.mem_toLeft.1 hv)).1⟩, h1⟩
    rw [← hmap]
    exact ((IsConnBelow.homeomorph_iff (relabelHomeomorph _ _) _).1 (hf x)).mono (by omega)
  · obtain ⟨x, hx⟩ := hSx ρ hρ
    rw [hx]
    have := contractibleSpace_cylinder_Ici f x
    exact IsConnBelow.of_contractibleSpace _

/-- **The fiber theorem for highly connected lower fibers.** Let `f : K → Δ(P)` be a simplicial map
from a simplicial complex to the order complex of a poset. If for every `x ∈ P` the subcomplex of
`K` that is induced on the vertices `v` with `f v ≤ x` is `(n - 1)`-connected, then `|f|` is an
`n`-connected map. Both `K` and `P` may be infinite. -/
theorem isNConnected_realizationMap_of_isConnBelow_Iic {n : ℕ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (hf : ∀ x, IsConnBelow n (Poly (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' Iic x)))) :
    f.realizationMap.IsNConnected n := by
  have h := isNConnected_realizationMap_of_isConnBelow_Ici ((orderComplexToDual P).comp f)
    (n := n) fun x => by
      rw [SimplicialMap.coe_comp, coe_orderComplexToDual]
      exact hf (OrderDual.ofDual x)
  rw [SimplicialMap.realizationMap_comp] at h
  exact ((orderComplexDualHomeomorph P).toHomotopyEquiv.isWeakHomotopyEquivalence
    |>.isNConnected_comp_iff).1 h

/-! ### Order-preserving maps -/

/-- **The fiber lemma for highly connected upper fibers** (D. Quillen, *Homotopy properties of the
poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), Proposition 7.6). Let `f : Q → P`
be an order-preserving map of posets such that for every `y ∈ P` the order complex of
`{x | y ≤ f x}` is `(n - 1)`-connected. Then the map of order complexes is `n`-connected. -/
theorem isNConnected_orderComplexMap_of_isConnBelow_Ici {n : ℕ} (f : Q →o P)
    (hf : ∀ y, IsConnBelow n (orderComplex {x : Q // y ≤ f x}).Realization) :
    (orderComplexMap f).realizationMap.IsNConnected n :=
  isNConnected_realizationMap_of_isConnBelow_Ici (orderComplexMap f) fun y => by
    rw [coe_orderComplexMap]
    exact isConnBelow_poly_fullSub_iff.2 (hf y)

/-- **The fiber lemma for highly connected lower fibers** (D. Quillen, *Homotopy properties of the
poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), Proposition 7.6). Let `f : Q → P`
be an order-preserving map of posets such that for every `y ∈ P` the order complex of
`{x | f x ≤ y}` is `(n - 1)`-connected. Then the map of order complexes is `n`-connected. -/
theorem isNConnected_orderComplexMap_of_isConnBelow_Iic {n : ℕ} (f : Q →o P)
    (hf : ∀ y, IsConnBelow n (orderComplex {x : Q // f x ≤ y}).Realization) :
    (orderComplexMap f).realizationMap.IsNConnected n :=
  isNConnected_realizationMap_of_isConnBelow_Iic (orderComplexMap f) fun y => by
    rw [coe_orderComplexMap]
    exact isConnBelow_poly_fullSub_iff.2 (hf y)

end Simplicial

/-! ### Preimages of simplices -/

/-- **Simplicial maps with highly connected preimages of simplices.** Let `φ : K → L` be a
simplicial map of simplicial complexes such that for every face `τ` of `L` the subcomplex `φ⁻¹(τ)`
of `K` is `(n - 1)`-connected. Then `|φ|` is an `n`-connected map. Both complexes may be
infinite. -/
theorem isNConnected_realizationMap_of_isConnBelow_preimage [DecidableEq W] {n : ℕ}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : ∀ τ ∈ L, IsConnBelow n (Poly (fullSub K.toPreAbstractSimplicialComplex
      (φ ⁻¹' (τ : Set W))))) : φ.realizationMap.IsNConnected n := by
  classical
  have h := isNConnected_orderComplexMap_of_isConnBelow_Iic (n := n) (faceOrderHom φ) fun τ =>
    (IsConnBelow.homeomorph_iff (fiberHomeomorph φ τ) _).2 (hφ τ.1 τ.2)
  have hK := (barycentricSubdivisionRealizationHomeomorph K).toHomotopyEquiv
    |>.isWeakHomotopyEquivalence
  have hL := (barycentricSubdivisionRealizationHomeomorph L).toHomotopyEquiv
    |>.isWeakHomotopyEquivalence
  exact hK.isNConnected_comp_iff'.1 ((hL.isNConnected_comp_iff.2 h).of_homotopic
    (homotopic_realizationMap_comp_barycentricSubdivision φ).symm)

end TopComb.ConnectedMaps
