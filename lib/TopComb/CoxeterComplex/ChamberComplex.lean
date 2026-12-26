module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TopComb.Nerve.Polyhedron

/-!
# Simplicial complexes of chambers and coset complexes

Coxeter complexes, buildings and coset geometries are described by a set `C` of chambers and, for
every `i` in a set `B` of types, an equivalence relation `r i` on `C`: two chambers are equivalent
for `r i` if they have the same vertex of type `i`.

* `TopComb.ChamberSystem.Vertex r`: the vertices are the pairs of a type `i` and an equivalence
  class of `r i`.
* `TopComb.ChamberSystem.complex r`: a nonempty finite set of vertices is a face if its elements are
  vertices of one chamber.
* `TopComb.ChamberSystem.face r c I`: the face with the vertices of the chamber `c` whose types are
  in `I`. Every face has this form (`TopComb.ChamberSystem.exists_eq_face`), and inclusions of faces
  are described by `TopComb.ChamberSystem.face_subset_face_iff`.
* `TopComb.ChamberSystem.isPure_complex`: for `n + 1` types the complex is pure of dimension `n`;
  its facets are the sets `face r c univ`.
* `TopComb.ChamberSystem.vertexEquiv`, `TopComb.ChamberSystem.mem_complex_map_iff` and
  `TopComb.ChamberSystem.nonempty_homeomorph`: a surjective map of chambers that respects and
  reflects the relations induces an isomorphism of complexes.
* `TopComb.cosetComplex H`: the **coset complex** of a family of subgroups `H i` of a group `G`. The
  vertices are the cosets `g H i`, and vertices span a simplex if the cosets have a common element.
  The group acts on it (`TopComb.smul_mem_cosetComplex_iff`), transitively on the facets, and the
  stabilizer of the face `g (⋂ i ∈ I, H i)` is the conjugate of `⋂ i ∈ I, H i` by `g`
  (`TopComb.mem_stabilizer_cosetFace_iff`).

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
* H. Abels and S. Holz, *Higher generation by subgroups*, J. Algebra 160 (1993), 310–341.
-/

@[expose] public section

open Finset

namespace TopComb

namespace ChamberSystem

section Basic

variable {B C : Type*} (r : B → Setoid C)

/-- The vertices of type `i` are the equivalence classes of the relation `r i`. -/
abbrev Vertex : Type _ := Σ i, Quotient (r i)

/-- The vertex of type `i` of the chamber `c`. -/
def vertexAt (c : C) (i : B) : Vertex r := ⟨i, Quotient.mk (r i) c⟩

@[simp] theorem vertexAt_fst (c : C) (i : B) : (vertexAt r c i).1 = i := rfl

variable {r}

@[simp]
theorem vertexAt_eq_vertexAt_iff {c d : C} {i j : B} :
    vertexAt r c i = vertexAt r d j ↔ i = j ∧ r i c d := by
  constructor
  · intro h
    obtain rfl : i = j := congrArg Sigma.fst h
    exact ⟨rfl, Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk i) (Quotient.sound h)

theorem exists_eq_vertexAt (v : Vertex r) : ∃ c, v = vertexAt r c v.1 := by
  obtain ⟨i, q⟩ := v
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  exact ⟨c, rfl⟩

theorem vertexAt_injective (c : C) : Function.Injective (vertexAt r c) := fun _ _ h =>
  (vertexAt_eq_vertexAt_iff.mp h).1

variable (r)

/-- **The simplicial complex of a chamber system**: a nonempty finite set of vertices is a face if
all its elements are vertices of one chamber. -/
def complex : AbstractSimplicialComplex (Vertex r) where
  faces := {σ | σ.Nonempty ∧ ∃ c, ∀ v ∈ σ, v = vertexAt r c v.1}
  isRelLowerSet_faces _ hσ :=
    ⟨hσ.1, fun _ hτ hne => ⟨hne, hσ.2.imp fun _ h v hv => h v (hτ hv)⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, (exists_eq_vertexAt v).imp fun c h w hw => by
    rw [mem_singleton.mp hw]
    exact h⟩

/-- The face of the chamber `c` with the set of types `I`. -/
def face (c : C) (I : Finset B) : Finset (Vertex r) := I.map ⟨vertexAt r c, vertexAt_injective c⟩

variable {r}

theorem mem_complex_iff {σ : Finset (Vertex r)} :
    σ ∈ complex r ↔ σ.Nonempty ∧ ∃ c, ∀ v ∈ σ, v = vertexAt r c v.1 := Iff.rfl

theorem mem_face {c : C} {I : Finset B} {v : Vertex r} :
    v ∈ face r c I ↔ v.1 ∈ I ∧ v = vertexAt r c v.1 := by
  rw [face, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, h⟩
    exact ⟨v.1, hi, h.symm⟩

@[simp]
theorem vertexAt_mem_face {c d : C} {I : Finset B} {i : B} :
    vertexAt r d i ∈ face r c I ↔ i ∈ I ∧ r i d c := by
  rw [mem_face, vertexAt_fst, vertexAt_eq_vertexAt_iff]
  exact and_congr_right fun _ => and_iff_right rfl

@[simp] theorem card_face (c : C) (I : Finset B) : (face r c I).card = I.card := card_map _

@[simp]
theorem face_nonempty {c : C} {I : Finset B} : (face r c I).Nonempty ↔ I.Nonempty := map_nonempty

/-- **Inclusions of faces.** The face of `c` of type `I` is contained in the face of `d` of type `J`
if and only if `I ⊆ J` and `c`, `d` have the same vertices of the types in `I`. -/
theorem face_subset_face_iff {c d : C} {I J : Finset B} :
    face r c I ⊆ face r d J ↔ I ⊆ J ∧ ∀ i ∈ I, r i c d := by
  constructor
  · intro h
    have h' (i : B) (hi : i ∈ I) : i ∈ J ∧ r i c d :=
      vertexAt_mem_face.mp (h (vertexAt_mem_face.mpr ⟨hi, (r i).refl c⟩))
    exact ⟨fun i hi => (h' i hi).1, fun i hi => (h' i hi).2⟩
  · rintro ⟨hIJ, h⟩ v hv
    obtain ⟨hi, hv⟩ := mem_face.mp hv
    rw [hv]
    exact vertexAt_mem_face.mpr ⟨hIJ hi, h _ hi⟩

theorem face_eq_face_iff {c d : C} {I J : Finset B} :
    face r c I = face r d J ↔ I = J ∧ ∀ i ∈ I, r i c d := by
  constructor
  · intro h
    have h₁ := face_subset_face_iff.mp h.subset
    exact ⟨h₁.1.antisymm (face_subset_face_iff.mp h.superset).1, h₁.2⟩
  · rintro ⟨rfl, h⟩
    exact (face_subset_face_iff.mpr ⟨subset_rfl, h⟩).antisymm
      (face_subset_face_iff.mpr ⟨subset_rfl, fun i hi => (r i).symm (h i hi)⟩)

theorem face_mem_complex {c : C} {I : Finset B} (hI : I.Nonempty) : face r c I ∈ complex r :=
  ⟨face_nonempty.mpr hI, c, fun _ hv => (mem_face.mp hv).2⟩

/-- Every face is the set of the vertices of a chamber whose types are in a nonempty set `I`. -/
theorem exists_eq_face {σ : Finset (Vertex r)} (hσ : σ ∈ complex r) :
    ∃ (c : C) (I : Finset B), I.Nonempty ∧ σ = face r c I := by
  classical
  obtain ⟨hne, c, hc⟩ := hσ
  refine ⟨c, σ.image Sigma.fst, hne.image _, ext fun v => ⟨fun hv =>
    mem_face.mpr ⟨mem_image_of_mem _ hv, hc v hv⟩, fun hv => ?_⟩⟩
  obtain ⟨hi, hv⟩ := mem_face.mp hv
  obtain ⟨w, hw, hwv⟩ := mem_image.mp hi
  rwa [hv, ← hwv, ← hc w hw]

/-- The faces are the sets `face r c I` with `I` nonempty. -/
theorem mem_complex_iff_exists_eq_face {σ : Finset (Vertex r)} :
    σ ∈ complex r ↔ ∃ (c : C) (I : Finset B), I.Nonempty ∧ σ = face r c I :=
  ⟨exists_eq_face, fun ⟨_, _, hI, h⟩ => h ▸ face_mem_complex hI⟩

/-- Different vertices of a face have different types. -/
theorem injOn_fst_of_mem_complex {σ : Finset (Vertex r)} (hσ : σ ∈ complex r) :
    Set.InjOn Sigma.fst (σ : Set (Vertex r)) := by
  obtain ⟨-, c, hc⟩ := hσ
  intro v hv w hw h
  rw [hc v hv, hc w hw, h]

section Fintype

variable [Fintype B]

theorem mem_complex_iff_exists_subset {σ : Finset (Vertex r)} :
    σ ∈ complex r ↔ σ.Nonempty ∧ ∃ c, σ ⊆ face r c univ := by
  refine and_congr_right fun _ => exists_congr fun c => forall₂_congr fun v _ => ?_
  rw [mem_face, and_iff_right (mem_univ _)]

/-- Two chambers have the same facet if and only if they have the same vertex of every type. -/
theorem face_univ_eq_face_univ_iff {c d : C} :
    face r c univ = face r d univ ↔ ∀ i, r i c d := by
  simp [face_eq_face_iff]

/-- The sets `face r c univ` are the maximal faces. -/
theorem eq_face_univ_of_subset {c : C} {σ : Finset (Vertex r)} (hσ : σ ∈ complex r)
    (h : face r c univ ⊆ σ) : σ = face r c univ := by
  obtain ⟨-, d, hd⟩ := mem_complex_iff_exists_subset.mp hσ
  exact (eq_of_subset_of_card_le (h.trans hd) (by simp)).symm ▸
    (eq_of_subset_of_card_le h (by simpa using card_le_card hd)).symm

/-- **The complex of a chamber system with `n + 1` types is pure of dimension `n`.** -/
theorem isPure_complex {n : ℕ} (hB : Fintype.card B = n + 1) :
    (complex r).toPreAbstractSimplicialComplex.IsPure n := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ => ?_
  obtain ⟨hne, c, hc⟩ := mem_complex_iff_exists_subset.mp hσ
  have huniv : (univ : Finset B).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  exact ⟨_, face_mem_complex huniv, hc, by rw [card_face, card_univ, hB]⟩

/-- The faces with `n + 1` vertices are the sets `face r c univ`. -/
theorem mem_complex_and_card_iff {n : ℕ} (hB : Fintype.card B = n + 1) {σ : Finset (Vertex r)} :
    σ ∈ complex r ∧ σ.card = n + 1 ↔ ∃ c, σ = face r c univ := by
  constructor
  · rintro ⟨hσ, hc⟩
    obtain ⟨-, c, hsub⟩ := mem_complex_iff_exists_subset.mp hσ
    exact ⟨c, eq_of_subset_of_card_le hsub (by rw [card_face, card_univ, hB, hc])⟩
  · rintro ⟨c, rfl⟩
    exact ⟨face_mem_complex (card_pos.mp (by rw [card_univ]; omega)),
      by rw [card_face, card_univ, hB]⟩

end Fintype

/-- A chamber system with finitely many chambers and types has a finite complex. -/
theorem finite_faces_complex [Finite B] [Finite C] : (complex r).faces.Finite := by
  have : Finite (Vertex r) := inferInstance
  exact Set.toFinite _

end Basic

/-! ### Maps -/

section SimplicialMap

variable {B C C' : Type*} {r : B → Setoid C} {r' : B → Setoid C'} [DecidableEq (Vertex r')]

/-- A map of chambers that respects the relations induces a simplicial map that preserves the types
of the vertices. -/
def chamberMap (f : C → C') (h : ∀ i c d, r i c d → r' i (f c) (f d)) :
    PreAbstractSimplicialComplex.SimplicialMap (complex r).toPreAbstractSimplicialComplex
      (complex r').toPreAbstractSimplicialComplex where
  toFun v := ⟨v.1, Quotient.map f (h v.1) v.2⟩
  map_face' σ hσ := by
    obtain ⟨hne, c, hc⟩ := hσ
    refine ⟨hne.image _, f c, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    conv_lhs => rw [hc v hv]
    rfl

theorem chamberMap_vertexAt (f : C → C') (h : ∀ i c d, r i c d → r' i (f c) (f d)) (c : C)
    (i : B) : chamberMap f h (vertexAt r c i) = vertexAt r' (f c) i := rfl

end SimplicialMap

/-! ### Isomorphisms -/

section Map

variable {B C B' C' : Type*} {r : B → Setoid C} {r' : B' → Setoid C'} (e : B ≃ B') {f : C → C'}
  (hf : Function.Surjective f) (h : ∀ i c d, r i c d ↔ r' (e i) (f c) (f d))

/-- A surjective map of chambers that respects and reflects the relations, together with a bijection
of the types, induces a bijection of the vertices. -/
noncomputable def vertexEquiv : Vertex r ≃ Vertex r' :=
  Equiv.ofBijective (fun v => ⟨e v.1, Quotient.map f (fun _ _ => (h v.1 _ _).mp) v.2⟩) <| by
    constructor
    · intro v w hvw
      obtain ⟨c, hc⟩ := exists_eq_vertexAt v
      obtain ⟨d, hd⟩ := exists_eq_vertexAt w
      rw [hc, hd] at hvw ⊢
      obtain ⟨h₁, h₂⟩ := vertexAt_eq_vertexAt_iff.mp hvw
      exact vertexAt_eq_vertexAt_iff.mpr ⟨e.injective h₁, (h _ _ _).mpr h₂⟩
    · intro v
      obtain ⟨c', hc⟩ := exists_eq_vertexAt v
      obtain ⟨c, rfl⟩ := hf c'
      refine ⟨vertexAt r c (e.symm v.1), ?_⟩
      rw [hc]
      exact vertexAt_eq_vertexAt_iff.mpr ⟨e.apply_symm_apply _, (r' _).refl _⟩

theorem vertexEquiv_vertexAt (c : C) (i : B) :
    vertexEquiv e hf h (vertexAt r c i) = vertexAt r' (f c) (e i) := rfl

theorem map_face (c : C) (I : Finset B) :
    (face r c I).map (vertexEquiv e hf h).toEmbedding = face r' (f c) (I.map e.toEmbedding) := by
  rw [face, face, map_map, map_map]
  rfl

/-- **Isomorphisms of complexes of chambers.** -/
theorem mem_complex_map_iff {σ : Finset (Vertex r)} :
    σ.map (vertexEquiv e hf h).toEmbedding ∈ complex r' ↔ σ ∈ complex r := by
  constructor
  · intro hσ
    obtain ⟨c', J, hJ, hσ⟩ := exists_eq_face hσ
    obtain ⟨c, rfl⟩ := hf c'
    refine mem_complex_iff_exists_eq_face.mpr ⟨c, J.map e.symm.toEmbedding, hJ.map, ?_⟩
    refine map_injective (vertexEquiv e hf h).toEmbedding ?_
    rw [hσ, map_face, map_map]
    congr 1
    exact (map_refl (s := J)).symm.trans (congrArg (J.map ·) (by ext; simp))
  · intro hσ
    obtain ⟨c, I, hI, rfl⟩ := exists_eq_face hσ
    rw [map_face]
    exact face_mem_complex hI.map

theorem map_complex [DecidableEq (Vertex r')] :
    (complex r).toPreAbstractSimplicialComplex.map (vertexEquiv e hf h) =
      (complex r').toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => PreAbstractSimplicialComplex.mem_map_iff.trans ⟨?_, fun hσ => ?_⟩
  · rintro ⟨τ, hτ, rfl⟩
    have := (mem_complex_map_iff e hf h).mpr hτ
    rwa [map_eq_image] at this
  · have hσ' : (σ.map (vertexEquiv e hf h).symm.toEmbedding).map (vertexEquiv e hf h).toEmbedding =
        σ := by
      rw [map_map]
      exact (congrArg (σ.map ·) (Function.Embedding.ext fun v => by simp)).trans
        (map_refl (s := σ))
    refine ⟨_, (mem_complex_map_iff e hf h).mp (hσ'.symm ▸ hσ), ?_⟩
    exact (map_eq_image _ _).symm.trans hσ'

include e hf h in
/-- The polyhedra of isomorphic complexes of chambers are homeomorphic. -/
theorem nonempty_homeomorph :
    Nonempty (Nerve.Poly (complex r).toPreAbstractSimplicialComplex ≃ₜ
      Nerve.Poly (complex r').toPreAbstractSimplicialComplex) := by
  classical
  exact ⟨(Nerve.relabelHomeomorph _ (vertexEquiv e hf h).toEmbedding).trans
    (Nerve.congrHomeomorph (map_complex e hf h))⟩

end Map

end ChamberSystem

/-! ### Coset complexes -/

section Coset

open ChamberSystem

variable {B G : Type*} [Group G] (H : B → Subgroup G)

/-- The vertices of the coset complex of the subgroups `H i` are the cosets `g H i`. -/
abbrev CosetVertex : Type _ := Σ i, G ⧸ H i

/-- **The coset complex** of a family of subgroups `H i` of a group `G`: the vertices are the cosets
`g H i`, and a nonempty finite set of vertices is a face if it consists of cosets `g H i` with a
common representative `g`. It is the nerve of the family of all these cosets. -/
def cosetComplex : AbstractSimplicialComplex (CosetVertex H) :=
  complex fun i => QuotientGroup.leftRel (H i)

/-- The face of the coset complex that consists of the cosets `g H i` with `i ∈ I`. -/
def cosetFace (g : G) (I : Finset B) : Finset (CosetVertex H) :=
  face (fun i => QuotientGroup.leftRel (H i)) g I

variable {H}

theorem mem_cosetFace {g : G} {I : Finset B} {v : CosetVertex H} :
    v ∈ cosetFace H g I ↔ v.1 ∈ I ∧ v = ⟨v.1, (g : G ⧸ H v.1)⟩ := mem_face

/-- A nonempty finite set of cosets of different subgroups `H i` is a face if and only if there is
an element of `G` in all of them. -/
theorem mem_cosetComplex_iff {σ : Finset (CosetVertex H)} :
    σ ∈ cosetComplex H ↔ σ.Nonempty ∧ ∃ g : G, ∀ v ∈ σ, v = ⟨v.1, (g : G ⧸ H v.1)⟩ := Iff.rfl

theorem mem_cosetComplex_iff_exists_eq_cosetFace {σ : Finset (CosetVertex H)} :
    σ ∈ cosetComplex H ↔ ∃ (g : G) (I : Finset B), I.Nonempty ∧ σ = cosetFace H g I :=
  mem_complex_iff_exists_eq_face

/-- **Faces of the coset complex as cosets**: inclusion of faces is the reverse inclusion of the
cosets `g (⋂ i ∈ I, H i)`. -/
theorem cosetFace_subset_cosetFace_iff {g h : G} {I J : Finset B} :
    cosetFace H g I ⊆ cosetFace H h J ↔ I ⊆ J ∧ ∀ i ∈ I, g⁻¹ * h ∈ H i :=
  face_subset_face_iff.trans (and_congr_right fun _ => forall₂_congr fun _ _ =>
    QuotientGroup.leftRel_apply)

theorem cosetFace_eq_cosetFace_iff {g h : G} {I J : Finset B} :
    cosetFace H g I = cosetFace H h J ↔ I = J ∧ ∀ i ∈ I, g⁻¹ * h ∈ H i :=
  face_eq_face_iff.trans (and_congr_right fun _ => forall₂_congr fun _ _ =>
    QuotientGroup.leftRel_apply)

open scoped Pointwise

variable [DecidableEq (CosetVertex H)]

/-- The action of the group on the faces. -/
theorem smul_cosetFace (x g : G) (I : Finset B) :
    x • cosetFace H g I = cosetFace H (x * g) I := by
  ext v
  rw [mem_smul_finset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hi, hw⟩ := mem_cosetFace.mp hw
    refine mem_cosetFace.mpr ⟨hi, ?_⟩
    conv_lhs => rw [hw]
    rfl
  · intro hv
    obtain ⟨hi, hv⟩ := mem_cosetFace.mp hv
    exact ⟨⟨v.1, (g : G ⧸ H v.1)⟩, mem_cosetFace.mpr ⟨hi, rfl⟩, hv.symm⟩

/-- **The group acts on the coset complex.** -/
theorem smul_mem_cosetComplex_iff {x : G} {σ : Finset (CosetVertex H)} :
    x • σ ∈ cosetComplex H ↔ σ ∈ cosetComplex H := by
  have key (y : G) {τ : Finset (CosetVertex H)} (hτ : τ ∈ cosetComplex H) :
      y • τ ∈ cosetComplex H := by
    obtain ⟨g, I, hI, rfl⟩ := mem_cosetComplex_iff_exists_eq_cosetFace.mp hτ
    rw [smul_cosetFace]
    exact mem_cosetComplex_iff_exists_eq_cosetFace.mpr ⟨_, I, hI, rfl⟩
  exact ⟨fun h => inv_smul_smul x σ ▸ key x⁻¹ h, key x⟩

/-- **The stabilizer of a face** `g (⋂ i ∈ I, H i)` of the coset complex is the conjugate of
`⋂ i ∈ I, H i` by `g`. An element that maps a face to itself fixes all its vertices, since it
preserves the types. -/
theorem mem_stabilizer_cosetFace_iff {x g : G} {I : Finset B} :
    x ∈ MulAction.stabilizer G (cosetFace H g I) ↔ g⁻¹ * x * g ∈ ⨅ i ∈ I, H i := by
  rw [MulAction.mem_stabilizer_iff, smul_cosetFace, eq_comm, cosetFace_eq_cosetFace_iff,
    and_iff_right rfl]
  simp only [Subgroup.mem_iInf, mul_assoc]

end Coset

end TopComb
