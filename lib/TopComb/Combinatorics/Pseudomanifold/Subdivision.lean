module

public import TopComb.Combinatorics.Pseudomanifold.Sphere
public import TopComb.Combinatorics.Pseudomanifold.Carried
public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Subdivisions with face carriers; combinatorial spheres subdivide the boundary of a simplex

A *face carrier* `κ : Finset ι → Finset β` sends each face `ρ` of a complex `L` to the face
`κ ρ` of a complex `B` that it subdivides. The piece of `L` over a face `τ` of `B` is
`faceCarriedSub L κ τ`, the faces `ρ` with `κ ρ' ⊆ τ` for all nonempty `ρ' ⊆ ρ`.
`IsFaceCarriedSubdivision L B κ` asks that `L` is finite, that `κ` is monotone, and that the piece
over each face `τ` of `B` is a combinatorial `(|τ| - 1)`-ball whose boundary is the union of the
pieces over the facets of `τ`.

* `IsFaceCarriedSubdivision.isCarriedSubdivision`: if `κ ρ` is the union of the carriers of the
  vertices of `ρ`, the vertex carrier `x ↦ κ {x}` is an `IsCarriedSubdivision`.
* `exists_isFaceCarriedSubdivision_simplexBoundary`: Theorem 4.2 of arXiv:1701.04955 in
  combinatorial form. A combinatorial `n`-sphere `B` with a facet `σ` is a face-carried
  subdivision of the boundary of the `(n + 1)`-simplex on `σ ∪ {w}` for a vertex `w` of `B`, in
  which every vertex of the simplex is subdivided by itself and the facet `σ` of the simplex by
  the simplex `σ` alone.

The proof is the induction on the dimension of arXiv:1701.04955, §4: for a vertex `v ∈ σ` the
link of `v` subdivides the boundary of the simplex on `(σ \ {v}) ∪ {w}`, the antistar of `v` (a
ball by Newman's theorem, PaperLib's `IsCombinatorialSphere.isCombinatorialBall_eraseFacets`) is
the piece over that facet, and the cones from `v` over the pieces of the link are the pieces over
the faces containing `v`.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι β : Type*}

/-- The subcomplex of `L` of the faces all of whose nonempty subfaces are carried by subsets
of `τ`. -/
def faceCarriedSub (L : PreAbstractSimplicialComplex ι) (κ : Finset ι → Finset β)
    (τ : Finset β) : PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ ∈ L ∧ ∀ ρ' ⊆ ρ, ρ'.Nonempty → κ ρ' ⊆ τ}
  isRelLowerSet_faces := by
    rintro a ⟨haL, ha⟩
    exact ⟨(L.isRelLowerSet_faces haL).1, fun {b} hba hb =>
      ⟨(L.isRelLowerSet_faces haL).2 hba hb, fun ρ' h h' => ha ρ' (h.trans hba) h'⟩⟩

theorem mem_faceCarriedSub {L : PreAbstractSimplicialComplex ι} {κ : Finset ι → Finset β}
    {τ : Finset β} {ρ : Finset ι} :
    ρ ∈ faceCarriedSub L κ τ ↔ ρ ∈ L ∧ ∀ ρ' ⊆ ρ, ρ'.Nonempty → κ ρ' ⊆ τ := Iff.rfl

theorem faceCarriedSub_le (L : PreAbstractSimplicialComplex ι) (κ : Finset ι → Finset β)
    (τ : Finset β) : faceCarriedSub L κ τ ≤ L := fun _ hρ => hρ.1

/-- For a monotone carrier, a face lies over `τ` when its own carrier is contained in `τ`. -/
theorem mem_faceCarriedSub_of_mono {L : PreAbstractSimplicialComplex ι}
    {κ : Finset ι → Finset β}
    (hmono : ∀ ρ ∈ L, ∀ ρ' ⊆ ρ, ρ'.Nonempty → κ ρ' ⊆ κ ρ) {τ : Finset β} {ρ : Finset ι} :
    ρ ∈ faceCarriedSub L κ τ ↔ ρ ∈ L ∧ κ ρ ⊆ τ :=
  ⟨fun h => ⟨h.1, h.2 ρ subset_rfl (nonempty_of_mem h.1)⟩,
    fun h => ⟨h.1, fun ρ' h' hne => (hmono ρ h.1 ρ' h' hne).trans h.2⟩⟩

/-- `L` is a subdivision of `B` with face carrier `κ` (the face `ρ` of `L` subdivides the face
`κ ρ` of `B`): `L` is finite; `κ` is monotone and takes values in `B`; for every face `τ` of
`B` the faces carried by `τ` form a combinatorial `(|τ| - 1)`-ball whose boundary is the union of
the faces carried by the facets of `τ`. -/
structure IsFaceCarriedSubdivision [DecidableEq ι] [DecidableEq β]
    (L : PreAbstractSimplicialComplex ι) (B : PreAbstractSimplicialComplex β)
    (κ : Finset ι → Finset β) : Prop where
  finite : L.faces.Finite
  mono : ∀ ρ ∈ L, ∀ ρ' ⊆ ρ, ρ'.Nonempty → κ ρ' ⊆ κ ρ
  carrier_mem : ∀ ρ ∈ L, κ ρ ∈ B
  isCombinatorialBall : ∀ τ ∈ B, (faceCarriedSub L κ τ).IsCombinatorialBall (τ.card - 1)
  mem_boundary_iff : ∀ τ ∈ B, 2 ≤ τ.card → ∀ ρ,
    ρ ∈ (faceCarriedSub L κ τ).pseudomanifoldBoundary (τ.card - 1) ↔
      ∃ b ∈ τ, ρ ∈ faceCarriedSub L κ (τ.erase b)

section Facts

variable [DecidableEq ι] [DecidableEq β] {L : PreAbstractSimplicialComplex ι}
  {B : PreAbstractSimplicialComplex β} {κ : Finset ι → Finset β}

theorem IsFaceCarriedSubdivision.mem_faceCarriedSub_iff (h : IsFaceCarriedSubdivision L B κ)
    {τ : Finset β} {ρ : Finset ι} : ρ ∈ faceCarriedSub L κ τ ↔ ρ ∈ L ∧ κ ρ ⊆ τ :=
  mem_faceCarriedSub_of_mono h.mono

omit [DecidableEq ι] [DecidableEq β] in
/-- The `0`-dimensional pseudomanifold boundary is empty. -/
theorem pseudomanifoldBoundary_zero (K : PreAbstractSimplicialComplex ι) :
    K.pseudomanifoldBoundary 0 = ⊥ := by
  refine pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ => ?_
  obtain ⟨hρK, hc⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1
  exact (nonempty_of_mem hρK).ne_empty (Finset.card_eq_zero.mp hc)

/-- The boundary formula holds for faces of every cardinality: over a vertex, both sides are
empty. -/
theorem IsFaceCarriedSubdivision.mem_pseudomanifoldBoundary_iff
    (h : IsFaceCarriedSubdivision L B κ) {τ : Finset β} (hτ : τ ∈ B) (ρ : Finset ι) :
    ρ ∈ (faceCarriedSub L κ τ).pseudomanifoldBoundary (τ.card - 1) ↔
      ∃ b ∈ τ, ρ ∈ faceCarriedSub L κ (τ.erase b) := by
  by_cases h2 : 2 ≤ τ.card
  · exact h.mem_boundary_iff τ hτ h2 ρ
  have h1 : τ.card = 1 := by have := Finset.card_pos.mpr (nonempty_of_mem hτ); omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
  rw [h1, Nat.sub_self, pseudomanifoldBoundary_zero]
  refine ⟨fun h' => False.elim h', fun ⟨b, hb, hρ⟩ => ?_⟩
  rw [Finset.mem_singleton.mp hb, Finset.erase_singleton] at hρ
  obtain ⟨hρL, hsub⟩ := h.mem_faceCarriedSub_iff.mp hρ
  obtain ⟨y, hy⟩ := nonempty_of_mem (h.carrier_mem ρ hρL)
  exact absurd (hsub hy) (Finset.notMem_empty y)

/-- No face lies over the empty set. -/
theorem IsFaceCarriedSubdivision.faceCarriedSub_empty (h : IsFaceCarriedSubdivision L B κ) :
    faceCarriedSub L κ ∅ = ⊥ := by
  refine SetLike.ext fun ρ => ⟨fun hρ => ?_, fun h' => False.elim h'⟩
  obtain ⟨hρL, hsub⟩ := h.mem_faceCarriedSub_iff.mp hρ
  obtain ⟨y, hy⟩ := nonempty_of_mem (h.carrier_mem ρ hρL)
  exact absurd (hsub hy) (Finset.notMem_empty y)

/-- The piece over a vertex of `B` is a single vertex of `L`. -/
theorem IsFaceCarriedSubdivision.exists_faceCarriedSub_singleton
    (h : IsFaceCarriedSubdivision L B κ) {b : β} (hb : ({b} : Finset β) ∈ B) :
    ∃ x, faceCarriedSub L κ {b} = simplex {x} := by
  simpa using isCombinatorialBall_zero_iff.mp (h.isCombinatorialBall {b} hb)

/-- A vertex of `L` carried by the vertex `{b}` of `B` is the only vertex over `{b}`. -/
theorem IsFaceCarriedSubdivision.faceCarriedSub_singleton_eq
    (h : IsFaceCarriedSubdivision L B κ) {x : ι} (hx : ({x} : Finset ι) ∈ L) {b : β}
    (hxb : κ {x} = {b}) : faceCarriedSub L κ {b} = simplex {x} := by
  have hb : ({b} : Finset β) ∈ B := hxb ▸ h.carrier_mem _ hx
  obtain ⟨y, hy⟩ := h.exists_faceCarriedSub_singleton hb
  have : ({x} : Finset ι) ∈ simplex {y} :=
    hy ▸ h.mem_faceCarriedSub_iff.mpr ⟨hx, hxb.le⟩
  rw [hy, (mem_simplex.mp this).2 |> Finset.singleton_subset_singleton.mp]

/-- If the carrier of a face is the union of the carriers of its vertices, the vertex carrier
`x ↦ κ {x}` makes `L` a carried subdivision of `B` (`IsCarriedSubdivision`). -/
theorem IsFaceCarriedSubdivision.isCarriedSubdivision (h : IsFaceCarriedSubdivision L B κ)
    (hκ : ∀ ρ ∈ L, κ ρ = ρ.biUnion fun x => κ {x}) :
    IsCarriedSubdivision L B (fun x => κ {x}) := by
  have hsub : ∀ τ, faceCarriedSub L κ τ = carriedSub L (fun x => κ {x}) τ := fun τ => by
    refine SetLike.ext fun ρ => ?_
    rw [h.mem_faceCarriedSub_iff, mem_carriedSub_iff_biUnion]
    exact ⟨fun ⟨hρ, hτ⟩ => ⟨hρ, hκ ρ hρ ▸ hτ⟩, fun ⟨hρ, hτ⟩ => ⟨hρ, (hκ ρ hρ).symm ▸ hτ⟩⟩
  refine ⟨h.finite, fun x hx => h.carrier_mem _ hx, fun ρ hρ => ⟨κ ρ, h.carrier_mem ρ hρ,
    fun x hx => h.mono ρ hρ {x} (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x)⟩, fun τ hτ => ?_, fun τ hτ h2 ρ => ?_, fun b hb => ?_⟩
  · rw [← hsub]
    exact PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold
      (h.isCombinatorialBall τ hτ)
  · simp only [← hsub]
    exact h.mem_boundary_iff τ hτ h2 ρ
  · obtain ⟨y, hy⟩ := h.exists_faceCarriedSub_singleton hb
    rw [← hsub, hy]
    have : {x | ({x} : Finset ι) ∈ simplex {y}} = {y} := by
      ext x
      simp
    rw [this, Set.ncard_singleton]
    exact odd_one

end Facts

/-! ### The boundary of a simplex subdivides itself -/

section Identity

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- With the identity carrier, the piece of the boundary of a simplex over a proper face `μ` is
the simplex `μ`. -/
theorem faceCarriedSub_id_simplexBoundary {W μ : Finset ι} (hμ : μ ⊂ W) :
    faceCarriedSub (simplexBoundary W) id μ = simplex μ := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_faceCarriedSub_of_mono (κ := id) (fun _ _ _ h _ => h), mem_simplexBoundary, mem_simplex]
  exact ⟨fun ⟨⟨hne, _⟩, h⟩ => ⟨hne, h⟩, fun ⟨hne, h⟩ => ⟨⟨hne, h.trans_ssubset hμ⟩, h⟩⟩

/-- The boundary of a simplex is a subdivision of itself, with the identity carrier. -/
theorem isFaceCarriedSubdivision_id_simplexBoundary (W : Finset ι) :
    IsFaceCarriedSubdivision (simplexBoundary W) (simplexBoundary W) id := by
  refine ⟨finite_faces_simplexBoundary W, fun _ _ _ h _ => h, fun _ h => h,
    fun μ hμ => ?_, fun μ hμ h2 ρ => ?_⟩
  · rw [faceCarriedSub_id_simplexBoundary (mem_simplexBoundary.mp hμ).2]
    exact isCombinatorialBall_simplex (by have := (mem_simplexBoundary.mp hμ).1.card_pos; omega)
  · have hμW := (mem_simplexBoundary.mp hμ).2
    rw [faceCarriedSub_id_simplexBoundary hμW, pseudomanifoldBoundary_simplex (by omega)
      (by omega), mem_simplexBoundary, Finset.ssubset_iff_exists_subset_erase]
    constructor
    · rintro ⟨hne, b, hb, h⟩
      exact ⟨b, hb, by
        rw [faceCarriedSub_id_simplexBoundary ((Finset.erase_subset b μ).trans_ssubset hμW)]
        exact mem_simplex.mpr ⟨hne, h⟩⟩
    · rintro ⟨b, hb, h⟩
      rw [faceCarriedSub_id_simplexBoundary ((Finset.erase_subset b μ).trans_ssubset hμW)] at h
      exact ⟨(mem_simplex.mp h).1, b, hb, (mem_simplex.mp h).2⟩

end Identity

/-! ### Cones and antistars -/

section Cone

variable [DecidableEq ι]

/-- The boundary of the cone from `v` over a combinatorial `m`-ball `D` is `D` together with the
cone over the boundary of `D`; for `m = 0` the boundary of `D` is empty and the boundary of the
cone (an edge) consists of its two vertices. -/
theorem pseudomanifoldBoundary_disjJoin_point_of_isCombinatorialBall
    {D : PreAbstractSimplicialComplex ι} {v : ι} {m : ℕ} (hD : D.IsCombinatorialBall m)
    (hv : ({v} : Finset ι) ∉ D) :
    (disjJoin (point v) D).pseudomanifoldBoundary (m + 1) =
      D ⊔ disjJoin (point v) (D.pseudomanifoldBoundary m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨x, rfl⟩ := isCombinatorialBall_zero_iff.mp hD
    have hvx : v ≠ x := fun h => hv (h ▸ mem_simplex.mpr ⟨Finset.singleton_nonempty v,
      subset_rfl⟩)
    rw [pseudomanifoldBoundary_zero, disjJoin_bot_right, disjJoin_point_simplex,
      pseudomanifoldBoundary_simplex le_rfl (Finset.card_pair hvx)]
    refine SetLike.ext fun ρ => ?_
    rw [mem_simplexBoundary, mem_sup, mem_simplex, mem_point]
    constructor
    · rintro ⟨hne, hss⟩
      obtain ⟨b, hb, hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp hss
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hvx)] at hsub
        exact Or.inl ⟨hne, hsub⟩
      · rw [Finset.mem_singleton.mp hb, Finset.erase_insert_of_ne hvx, Finset.erase_singleton,
          insert_empty_eq] at hsub
        exact Or.inr ((Finset.Nonempty.subset_singleton_iff hne).mp hsub)
    · rintro (⟨hne, hsub⟩ | rfl)
      · refine ⟨hne, Finset.ssubset_iff_exists_subset_erase.mpr ⟨v, Finset.mem_insert_self v _,
          ?_⟩⟩
        rwa [Finset.erase_insert (Finset.notMem_singleton.mpr hvx)]
      · refine ⟨Finset.singleton_nonempty v, Finset.ssubset_iff_exists_subset_erase.mpr ⟨x,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self x), ?_⟩⟩
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        exact Finset.mem_erase.mpr ⟨hvx, Finset.mem_insert_self v _⟩
  · exact hD.pseudomanifoldBoundary_disjJoin_point hm hv

/-- A facet of a pure `n`-complex not containing `v` lies outside the closed star of `v`. -/
theorem notMem_closedStar_of_card {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hB : B.IsPure n) {v : ι} {F : Finset ι} (hF : F.card = n + 1) (hvF : v ∉ F) :
    F ∉ closedStar B {v} := fun h => by
  have := hB.card_le (mem_closedStar_nonempty.mp h).2
  rw [Finset.union_singleton, Finset.card_insert_of_notMem hvF] at this
  omega

/-- The antistar of a vertex `v` of a combinatorial sphere (the faces not containing `v`) is the
complement of the facets of the closed star of `v`. -/
theorem deletion_eq_sdiffFacets_closedStar {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hB : B.IsCombinatorialSphere (n + 1)) (v : ι) :
    deletion B {v} =
      PaperLib.PreAbstractSimplicialComplex.sdiffFacets B (closedStar B {v}) (n + 1) := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_deletion, PaperLib.PreAbstractSimplicialComplex.mem_sdiffFacets_iff,
    Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hρ, hvρ⟩
    obtain ⟨F, hF, hρF, hFc⟩ := hB.isPure.exists_coface hρ
    by_cases hvF : v ∈ F
    · obtain ⟨hwp, hbot⟩ := isClosedWeakPseudomanifold_iff.mp hB.isClosedWeakPseudomanifold
      have hR : B.IsRidge (n + 1) (F.erase v) := isRidge_iff.mpr
        ⟨mem_of_mem_of_subset hF (Finset.erase_subset v F)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvF]; omega)),
          by rw [Finset.card_erase_of_mem hvF]; omega⟩
      obtain ⟨-, σ₁, σ₂, hne, hpair⟩ :=
        isInteriorRidge_iff_exists_pair.mp (isInteriorRidge_of_closed hwp hbot hR)
      have hFmem : F ∈ B.incidentFacets (n + 1) (F.erase v) :=
        mem_incidentFacets_iff.mpr ⟨hF, Finset.erase_subset v F, hFc⟩
      obtain ⟨G, hG, hGF⟩ : ∃ G ∈ B.incidentFacets (n + 1) (F.erase v), G ≠ F := by
        rw [hpair] at hFmem ⊢
        rcases hFmem with rfl | rfl
        · exact ⟨σ₂, Or.inr rfl, hne.symm⟩
        · exact ⟨σ₁, Or.inl rfl, hne⟩
      obtain ⟨hGB, hRG, hGc⟩ := mem_incidentFacets_iff.mp hG
      have hvG : v ∉ G := fun hvG => hGF (Finset.eq_of_subset_of_card_le
        (by rw [← Finset.insert_erase hvF]; exact Finset.insert_subset hvG hRG)
        (by omega)).symm
      exact ⟨nonempty_of_mem hρ, G, hGB, hGc, notMem_closedStar_of_card hB.isPure hGc hvG,
        (Finset.subset_erase.mpr ⟨hρF, hvρ⟩).trans hRG⟩
    · exact ⟨nonempty_of_mem hρ, F, hF, hFc, notMem_closedStar_of_card hB.isPure hFc hvF, hρF⟩
  · rintro ⟨hne, F, hF, -, hFA, hρF⟩
    refine ⟨mem_of_mem_of_subset hF hρF hne, fun hvρ => hFA ?_⟩
    exact mem_closedStar_nonempty.mpr ⟨nonempty_of_mem hF,
      by rwa [Finset.union_singleton, Finset.insert_eq_of_mem (hρF hvρ)]⟩

/-- A vertex is not a vertex of its own link. -/
theorem singleton_notMem_link (B : PreAbstractSimplicialComplex ι) (v : ι) :
    ({v} : Finset ι) ∉ link B {v} := fun h =>
  Finset.disjoint_singleton.mp (mem_link_nonempty.mp h).2.1 rfl

/-- The link of a vertex of a combinatorial `(n + 1)`-sphere is a combinatorial `n`-sphere. -/
theorem IsCombinatorialSphere.link_singleton {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hB : B.IsCombinatorialSphere (n + 1)) {v : ι} (hv : ({v} : Finset ι) ∈ B) :
    (link B {v}).IsCombinatorialSphere n := by
  simpa using hB.link_isCombinatorialSphere hv (by simp)

/-- The antistar of a vertex of a combinatorial `(n + 1)`-sphere is a combinatorial
`(n + 1)`-ball (Newman's theorem). -/
theorem IsCombinatorialSphere.isCombinatorialBall_deletion
    {B : PreAbstractSimplicialComplex ι} {n : ℕ} (hB : B.IsCombinatorialSphere (n + 1)) {v : ι}
    (hv : ({v} : Finset ι) ∈ B) : (deletion B {v}).IsCombinatorialBall (n + 1) := by
  have hball : (closedStar B {v}).IsCombinatorialBall (n + 1) := by
    rw [closedStar_eq_disjJoin_simplex_link hv, simplex_singleton]
    exact (IsCombinatorialSphere.link_singleton hB hv).disjJoin_point (singleton_notMem_link B v)
  rw [deletion_eq_sdiffFacets_closedStar hB]
  exact hB.isCombinatorialBall_eraseFacets (by omega) hball closedStar_le

/-- The boundary of the antistar of a vertex `v` of a combinatorial sphere is the link of `v`. -/
theorem IsCombinatorialSphere.pseudomanifoldBoundary_deletion
    {B : PreAbstractSimplicialComplex ι} {n : ℕ} (hB : B.IsCombinatorialSphere (n + 1)) {v : ι}
    (hv : ({v} : Finset ι) ∈ B) : (deletion B {v}).pseudomanifoldBoundary (n + 1) = link B {v} := by
  rw [deletion_eq_sdiffFacets_closedStar hB, pseudomanifoldBoundary_eraseFacets (by omega) hB
    closedStar_le, closedStar_eq_disjJoin_simplex_link hv, simplex_singleton]
  exact (IsCombinatorialSphere.link_singleton hB hv).pseudomanifoldBoundary_disjJoin_point
    (singleton_notMem_link B v)

end Cone

/-! ### Extending a subdivision of the link of a vertex -/

section Construction

variable [DecidableEq ι]

open Classical in
/-- The extension of a carrier `κ'` of the link of `v` to `B`: a face containing `v` is carried
by `v` together with the carrier of the rest, a face of the antistar of `v` outside the link by
`W'`, and a face of the link by its carrier `κ' ρ`. -/
noncomputable def coneCarrier (B : PreAbstractSimplicialComplex ι) (v : ι) (W' : Finset ι)
    (κ' : Finset ι → Finset ι) (ρ : Finset ι) : Finset ι :=
  if v ∈ ρ then insert v (κ' (ρ.erase v))
  else if ρ.Nonempty ∧ ρ ∉ link B {v} then W' else κ' ρ

variable {B : PreAbstractSimplicialComplex ι} {v : ι} {W' : Finset ι}
  {κ' : Finset ι → Finset ι}

theorem coneCarrier_of_mem {ρ : Finset ι} (hvρ : v ∈ ρ) :
    coneCarrier B v W' κ' ρ = insert v (κ' (ρ.erase v)) := by
  simp [coneCarrier, hvρ]

theorem notMem_of_mem_link {ρ : Finset ι} (hρ : ρ ∈ link B {v}) : v ∉ ρ := fun h =>
  Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp hρ).2.1 h

theorem coneCarrier_of_mem_link {ρ : Finset ι} (hρ : ρ ∈ link B {v}) :
    coneCarrier B v W' κ' ρ = κ' ρ := by
  simp [coneCarrier, notMem_of_mem_link hρ, hρ]

theorem coneCarrier_of_notMem_link {ρ : Finset ι} (hρ : ρ ∈ B) (hvρ : v ∉ ρ)
    (hlk : ρ ∉ link B {v}) : coneCarrier B v W' κ' ρ = W' := by
  simp [coneCarrier, hvρ, hlk, nonempty_of_mem hρ]

theorem insert_mem_of_mem_link {ρ : Finset ι} (hρ : ρ ∈ link B {v}) : insert v ρ ∈ B := by
  rw [← Finset.union_singleton]
  exact (mem_link_nonempty.mp hρ).2.2

theorem mem_link_of_insert_mem {ρ : Finset ι} (hne : ρ.Nonempty) (hvρ : v ∉ ρ)
    (h : insert v ρ ∈ B) : ρ ∈ link B {v} :=
  mem_link_nonempty.mpr ⟨hne, Finset.disjoint_singleton_right.mpr hvρ,
    by rwa [Finset.union_singleton]⟩

theorem erase_mem_link {ρ : Finset ι} (hρ : ρ ∈ B) (hvρ : v ∈ ρ) (hne : (ρ.erase v).Nonempty) :
    ρ.erase v ∈ link B {v} :=
  mem_link_of_insert_mem hne (Finset.notMem_erase v ρ) (by rwa [Finset.insert_erase hvρ])

theorem carrier_ssubset_of_mem_link
    (h' : IsFaceCarriedSubdivision (link B {v}) (simplexBoundary W') κ') {ρ : Finset ι} (hρ : ρ ∈ link B {v}) : κ' ρ ⊂ W' :=
  (mem_simplexBoundary.mp (h'.carrier_mem ρ hρ)).2

variable (h' : IsFaceCarriedSubdivision (link B {v}) (simplexBoundary W') κ') (hκ'0 : κ' ∅ = ∅)
  (hvW' : v ∉ W')
include h' hκ'0

include hvW' in
theorem coneCarrier_erase_ssubset (hW'ne : W'.Nonempty) {ρ : Finset ι} (hρ : ρ ∈ B)
    (hvρ : v ∈ ρ) : κ' (ρ.erase v) ⊂ W' ∧ v ∉ κ' (ρ.erase v) := by
  rcases (ρ.erase v).eq_empty_or_nonempty with he | hne
  · rw [he, hκ'0]
    exact ⟨Finset.empty_ssubset.mpr hW'ne, Finset.notMem_empty v⟩
  · have := carrier_ssubset_of_mem_link h' (erase_mem_link hρ hvρ hne)
    exact ⟨this, fun h => hvW' (this.subset h)⟩

/-- The extended carrier is monotone. -/
theorem coneCarrier_mono : ∀ ρ ∈ B, ∀ ρ' ⊆ ρ, ρ'.Nonempty →
    coneCarrier B v W' κ' ρ' ⊆ coneCarrier B v W' κ' ρ := by
  intro ρ hρ ρ' hρ'ρ hne
  have hρ' : ρ' ∈ B := mem_of_mem_of_subset hρ hρ'ρ hne
  by_cases hvρ' : v ∈ ρ'
  · have hvρ := hρ'ρ hvρ'
    rw [coneCarrier_of_mem hvρ', coneCarrier_of_mem hvρ]
    refine Finset.insert_subset_insert v ?_
    rcases (ρ'.erase v).eq_empty_or_nonempty with he | hne'
    · rw [he, hκ'0]
      exact Finset.empty_subset _
    · exact h'.mono _ (erase_mem_link hρ hvρ (hne'.mono (Finset.erase_subset_erase v hρ'ρ)))
        _ (Finset.erase_subset_erase v hρ'ρ) hne'
  by_cases hlk' : ρ' ∈ link B {v}
  · rw [coneCarrier_of_mem_link hlk']
    by_cases hvρ : v ∈ ρ
    · have hsub : ρ' ⊆ ρ.erase v := Finset.subset_erase.mpr ⟨hρ'ρ, hvρ'⟩
      rw [coneCarrier_of_mem hvρ]
      exact (h'.mono _ (erase_mem_link hρ hvρ (hne.mono hsub)) ρ' hsub hne).trans
        (Finset.subset_insert v _)
    by_cases hlk : ρ ∈ link B {v}
    · rw [coneCarrier_of_mem_link hlk]
      exact h'.mono ρ hlk ρ' hρ'ρ hne
    · rw [coneCarrier_of_notMem_link hρ hvρ hlk]
      exact (carrier_ssubset_of_mem_link h' hlk').subset
  · rw [coneCarrier_of_notMem_link hρ' hvρ' hlk']
    by_cases hvρ : v ∈ ρ
    · exact absurd (mem_link_of_insert_mem hne hvρ' (mem_of_mem_of_subset hρ
        (Finset.insert_subset hvρ hρ'ρ) (Finset.insert_nonempty v ρ'))) hlk'
    have hlk : ρ ∉ link B {v} := fun hlk =>
      hlk' (mem_of_mem_of_subset hlk hρ'ρ hne)
    rw [coneCarrier_of_notMem_link hρ hvρ hlk]

include hvW' in
/-- The extended carrier takes values in the boundary of the simplex on `W' ∪ {v}`. -/
theorem coneCarrier_mem (hW'ne : W'.Nonempty) {ρ : Finset ι} (hρ : ρ ∈ B) :
    coneCarrier B v W' κ' ρ ∈ simplexBoundary (insert v W') := by
  rw [mem_simplexBoundary]
  by_cases hvρ : v ∈ ρ
  · obtain ⟨hss, hvκ⟩ := coneCarrier_erase_ssubset h' hκ'0 hvW' hW'ne hρ hvρ
    rw [coneCarrier_of_mem hvρ]
    refine ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert v hss.subset, fun he => hss.ne ?_⟩⟩
    rw [← Finset.erase_insert hvκ, he, Finset.erase_insert hvW']
  by_cases hlk : ρ ∈ link B {v}
  · rw [coneCarrier_of_mem_link hlk]
    exact ⟨nonempty_of_mem (h'.carrier_mem ρ hlk),
      (carrier_ssubset_of_mem_link h' hlk).trans_subset (Finset.subset_insert v W')⟩
  · rw [coneCarrier_of_notMem_link hρ hvρ hlk]
    exact ⟨hW'ne, Finset.ssubset_insert hvW'⟩

include hvW' in
/-- Over a proper subset `μ` of `W'`, the faces of `B` are those of the link of `v`. -/
theorem faceCarriedSub_coneCarrier_of_ssubset {μ : Finset ι} (hμ : μ ⊂ W') :
    faceCarriedSub B (coneCarrier B v W' κ') μ = faceCarriedSub (link B {v}) κ' μ := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_faceCarriedSub_of_mono (coneCarrier_mono h' hκ'0), h'.mem_faceCarriedSub_iff]
  constructor
  · rintro ⟨hρ, hsub⟩
    have hvρ : v ∉ ρ := fun hvρ => hvW' (hμ.subset (hsub (by
      rw [coneCarrier_of_mem hvρ]
      exact Finset.mem_insert_self _ _)))
    by_cases hlk : ρ ∈ link B {v}
    · exact ⟨hlk, by rwa [coneCarrier_of_mem_link hlk] at hsub⟩
    · rw [coneCarrier_of_notMem_link hρ hvρ hlk] at hsub
      exact absurd hsub hμ.2
  · rintro ⟨hlk, hsub⟩
    exact ⟨link_le hlk, by rwa [coneCarrier_of_mem_link hlk]⟩

include hvW' in
/-- Over `W'`, the faces of `B` are those of the antistar of `v`. -/
theorem faceCarriedSub_coneCarrier_self :
    faceCarriedSub B (coneCarrier B v W' κ') W' = deletion B {v} := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_faceCarriedSub_of_mono (coneCarrier_mono h' hκ'0), mem_deletion,
    Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hρ, hsub⟩
    refine ⟨hρ, fun hvρ => hvW' (hsub ?_)⟩
    rw [coneCarrier_of_mem hvρ]
    exact Finset.mem_insert_self _ _
  · rintro ⟨hρ, hvρ⟩
    refine ⟨hρ, ?_⟩
    by_cases hlk : ρ ∈ link B {v}
    · rw [coneCarrier_of_mem_link hlk]
      exact (carrier_ssubset_of_mem_link h' hlk).subset
    · rw [coneCarrier_of_notMem_link hρ hvρ hlk]

include hvW' in
/-- Over a face `μ ∋ v` of the boundary of the simplex on `W' ∪ {v}`, the faces of `B` form the
cone from `v` over the faces of the link over `μ \ {v}`. -/
theorem faceCarriedSub_coneCarrier_of_mem (hv : ({v} : Finset ι) ∈ B) {μ : Finset ι}
    (hvμ : v ∈ μ) (hμ : μ.erase v ⊂ W') :
    faceCarriedSub B (coneCarrier B v W' κ') μ =
      disjJoin (point v) (faceCarriedSub (link B {v}) κ' (μ.erase v)) := by
  have hW'ne : W'.Nonempty := (Finset.empty_subset _).trans_ssubset hμ |>.ne' |>
    Finset.nonempty_iff_ne_empty.mpr
  refine SetLike.ext fun ρ => ?_
  rw [mem_faceCarriedSub_of_mono (coneCarrier_mono h' hκ'0), mem_disjJoin_iff, mem_point,
    h'.mem_faceCarriedSub_iff]
  constructor
  · rintro ⟨hρ, hsub⟩
    by_cases hvρ : v ∈ ρ
    · rcases (ρ.erase v).eq_empty_or_nonempty with he | hne
      · exact Or.inl (((Finset.erase_eq_empty_iff ρ v).mp he).resolve_left
          (nonempty_of_mem hρ).ne_empty)
      · rw [coneCarrier_of_mem hvρ] at hsub
        obtain ⟨-, hvκ⟩ := coneCarrier_erase_ssubset h' hκ'0 hvW' hW'ne hρ hvρ
        refine Or.inr (Or.inr ⟨{v}, mem_point.mpr rfl, ρ.erase v,
          h'.mem_faceCarriedSub_iff.mpr ⟨erase_mem_link hρ hvρ hne,
            Finset.subset_erase.mpr ⟨(Finset.subset_insert _ _).trans hsub, hvκ⟩⟩, ?_⟩)
        rw [← Finset.insert_eq, Finset.insert_erase hvρ]
    · by_cases hlk : ρ ∈ link B {v}
      · rw [coneCarrier_of_mem_link hlk] at hsub
        exact Or.inr (Or.inl ⟨hlk, Finset.subset_erase.mpr ⟨hsub, fun h =>
          hvW' ((carrier_ssubset_of_mem_link h' hlk).subset h)⟩⟩)
      · rw [coneCarrier_of_notMem_link hρ hvρ hlk] at hsub
        exact absurd (Finset.subset_erase.mpr ⟨hsub, hvW'⟩) hμ.2
  · rintro (rfl | ⟨hlk, hsub⟩ | ⟨α, hα, β, hβ, rfl⟩)
    · refine ⟨hv, ?_⟩
      rw [coneCarrier_of_mem (Finset.mem_singleton_self v), Finset.erase_singleton, hκ'0,
        insert_empty_eq]
      exact Finset.singleton_subset_iff.mpr hvμ
    · exact ⟨link_le hlk, by
        rw [coneCarrier_of_mem_link hlk]
        exact hsub.trans (Finset.erase_subset v μ)⟩
    · rw [mem_point.mp hα]
      obtain ⟨hβlk, hβsub⟩ := h'.mem_faceCarriedSub_iff.mp hβ
      rw [← Finset.insert_eq]
      refine ⟨insert_mem_of_mem_link hβlk, ?_⟩
      rw [coneCarrier_of_mem (Finset.mem_insert_self v β),
        Finset.erase_insert (notMem_of_mem_link hβlk)]
      exact Finset.insert_subset hvμ (hβsub.trans (Finset.erase_subset v μ))

include hvW' in
/-- The subdivision of the link of a vertex `v` of a combinatorial `(n + 1)`-sphere `B` (as a
subdivision of the boundary of the simplex on `W'`) extends to a subdivision of the boundary of
the simplex on `W' ∪ {v}` by `B`. -/
theorem isFaceCarriedSubdivision_coneCarrier {n : ℕ} (hB : B.IsCombinatorialSphere (n + 1))
    (hv : ({v} : Finset ι) ∈ B) (hW' : W'.card = n + 2) :
    IsFaceCarriedSubdivision B (simplexBoundary (insert v W')) (coneCarrier B v W' κ') := by
  have hW'ne : W'.Nonempty := Finset.card_pos.mp (by omega)
  have hA1 : ∀ {μ}, μ ⊂ W' →
      faceCarriedSub B (coneCarrier B v W' κ') μ = faceCarriedSub (link B {v}) κ' μ :=
    fun hμ => faceCarriedSub_coneCarrier_of_ssubset h' hκ'0 hvW' hμ
  have hpB : ∀ {μ}, v ∈ μ → μ.erase v ⊂ W' → faceCarriedSub B (coneCarrier B v W' κ') μ =
      disjJoin (point v) (faceCarriedSub (link B {v}) κ' (μ.erase v)) :=
    fun hvμ hμ => faceCarriedSub_coneCarrier_of_mem h' hκ'0 hvW' hv hvμ hμ
  have hvP' : ∀ μ, ({v} : Finset ι) ∉ faceCarriedSub (link B {v}) κ' μ :=
    fun μ h => singleton_notMem_link B v (faceCarriedSub_le _ _ _ h)
  have herase : ∀ {μ}, μ ∈ simplexBoundary (insert v W') → v ∈ μ → μ.erase v ⊂ W' := by
    intro μ hμ hvμ
    obtain ⟨-, hss⟩ := mem_simplexBoundary.mp hμ
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert_iff.mp hss.subset,
      fun he => hss.ne ?_⟩
    rw [← he, Finset.insert_erase hvμ]
  have hsubW' : ∀ {μ}, μ ∈ simplexBoundary (insert v W') → v ∉ μ → μ ⊆ W' :=
    fun hμ hvμ => (Finset.subset_insert_iff_of_notMem hvμ).mp (mem_simplexBoundary.mp hμ).2.subset
  refine ⟨hB.finite_faces, coneCarrier_mono h' hκ'0,
    fun ρ hρ => coneCarrier_mem h' hκ'0 hvW' hW'ne hρ, fun μ hμ => ?_, fun μ hμ h2 ρ => ?_⟩
  · by_cases hvμ : v ∈ μ
    · rw [hpB hvμ (herase hμ hvμ)]
      rcases (μ.erase v).eq_empty_or_nonempty with he | hne
      · have hμv : μ = {v} := ((Finset.erase_eq_empty_iff μ v).mp he).resolve_left
          (mem_simplexBoundary.mp hμ).1.ne_empty
        rw [he, h'.faceCarriedSub_empty, disjJoin_bot_right, hμv, ← simplex_singleton]
        exact isCombinatorialBall_simplex rfl
      · have hball := (h'.isCombinatorialBall _
          (mem_simplexBoundary.mpr ⟨hne, herase hμ hvμ⟩)).disjJoin_point (hvP' _)
        have hc : μ.card - 1 = ((μ.erase v).card - 1) + 1 := by
          have := hne.card_pos
          rw [Finset.card_erase_of_mem hvμ] at this ⊢
          omega
        rwa [hc]
    · by_cases he : μ = W'
      · rw [he, faceCarriedSub_coneCarrier_self h' hκ'0 hvW', hW',
          show n + 2 - 1 = n + 1 by omega]
        exact IsCombinatorialSphere.isCombinatorialBall_deletion hB hv
      · have hss : μ ⊂ W' := Finset.ssubset_iff_subset_ne.mpr ⟨hsubW' hμ hvμ, he⟩
        rw [hA1 hss]
        exact h'.isCombinatorialBall μ
          (mem_simplexBoundary.mpr ⟨(mem_simplexBoundary.mp hμ).1, hss⟩)
  · by_cases hvμ : v ∈ μ
    · have hμ' := herase hμ hvμ
      have hc1 : 1 ≤ (μ.erase v).card := by rw [Finset.card_erase_of_mem hvμ]; omega
      have hne : (μ.erase v).Nonempty := Finset.card_pos.mp hc1
      have hμ'B : μ.erase v ∈ simplexBoundary W' := mem_simplexBoundary.mpr ⟨hne, hμ'⟩
      have hc : μ.card - 1 = ((μ.erase v).card - 1) + 1 := by
        rw [Finset.card_erase_of_mem hvμ] at hc1 ⊢
        omega
      have hpb : ∀ b ∈ μ, b ≠ v → faceCarriedSub B (coneCarrier B v W' κ') (μ.erase b) =
          disjJoin (point v) (faceCarriedSub (link B {v}) κ' ((μ.erase v).erase b)) := by
        intro b hb hbv
        rw [hpB (Finset.mem_erase.mpr ⟨Ne.symm hbv, hvμ⟩) (by
          rw [Finset.erase_right_comm]
          exact (Finset.erase_subset b _).trans_ssubset hμ'), Finset.erase_right_comm]
      rw [hpB hvμ hμ', hc, pseudomanifoldBoundary_disjJoin_point_of_isCombinatorialBall
        (h'.isCombinatorialBall _ hμ'B) (hvP' _), mem_sup, mem_disjJoin_iff, mem_point]
      constructor
      · rintro (h1 | rfl | h3 | ⟨α, hα, β, hβ, rfl⟩)
        · exact ⟨v, hvμ, by rwa [hA1 hμ']⟩
        · obtain ⟨b, hb⟩ := hne
          obtain ⟨hbv, hbμ⟩ := Finset.mem_erase.mp hb
          refine ⟨b, hbμ, ?_⟩
          rw [hpb b hbμ hbv, mem_disjJoin_iff]
          exact Or.inl (mem_point.mpr rfl)
        · obtain ⟨b, hb, hρ⟩ := (h'.mem_pseudomanifoldBoundary_iff hμ'B _).mp h3
          obtain ⟨hbv, hbμ⟩ := Finset.mem_erase.mp hb
          refine ⟨b, hbμ, ?_⟩
          rw [hpb b hbμ hbv, mem_disjJoin_iff]
          exact Or.inr (Or.inl hρ)
        · obtain ⟨b, hb, hβ'⟩ := (h'.mem_pseudomanifoldBoundary_iff hμ'B _).mp hβ
          obtain ⟨hbv, hbμ⟩ := Finset.mem_erase.mp hb
          refine ⟨b, hbμ, ?_⟩
          rw [hpb b hbμ hbv, mem_disjJoin_iff]
          exact Or.inr (Or.inr ⟨α, hα, β, hβ', rfl⟩)
      · rintro ⟨b, hbμ, hρ⟩
        by_cases hbv : b = v
        · rw [hbv, hA1 hμ'] at hρ
          exact Or.inl hρ
        · have hb : b ∈ μ.erase v := Finset.mem_erase.mpr ⟨hbv, hbμ⟩
          rw [hpb b hbμ hbv, mem_disjJoin_iff] at hρ
          rcases hρ with h1 | h3 | ⟨α, hα, β, hβ, rfl⟩
          · exact Or.inr (Or.inl (mem_point.mp h1))
          · exact Or.inr (Or.inr (Or.inl
              ((h'.mem_pseudomanifoldBoundary_iff hμ'B _).mpr ⟨b, hb, h3⟩)))
          · exact Or.inr (Or.inr (Or.inr ⟨α, hα, β,
              (h'.mem_pseudomanifoldBoundary_iff hμ'B _).mpr ⟨b, hb, hβ⟩, rfl⟩))
    · by_cases he : μ = W'
      · rw [he, faceCarriedSub_coneCarrier_self h' hκ'0 hvW', hW',
          show n + 2 - 1 = n + 1 by omega,
          IsCombinatorialSphere.pseudomanifoldBoundary_deletion hB hv]
        constructor
        · intro hρ
          obtain ⟨b, hb, hsub⟩ :=
            Finset.ssubset_iff_exists_subset_erase.mp (carrier_ssubset_of_mem_link h' hρ)
          refine ⟨b, hb, ?_⟩
          rw [hA1 (Finset.erase_ssubset hb)]
          exact h'.mem_faceCarriedSub_iff.mpr ⟨hρ, hsub⟩
        · rintro ⟨b, hb, hρ⟩
          rw [hA1 (Finset.erase_ssubset hb)] at hρ
          exact faceCarriedSub_le _ _ _ hρ
      · have hss : μ ⊂ W' := Finset.ssubset_iff_subset_ne.mpr ⟨hsubW' hμ hvμ, he⟩
        rw [hA1 hss, h'.mem_boundary_iff μ
          (mem_simplexBoundary.mpr ⟨(mem_simplexBoundary.mp hμ).1, hss⟩) h2 ρ]
        exact exists_congr fun b => and_congr_right fun _ => by
          rw [hA1 ((Finset.erase_subset b μ).trans_ssubset hss)]

end Construction

/-! ### Combinatorial spheres subdivide the boundary of a simplex -/

section Sphere

variable [DecidableEq ι]

/-- The induction behind `exists_isFaceCarriedSubdivision_simplexBoundary`, with the carrier
of the empty set empty and every vertex of the simplex carried by itself. -/
theorem exists_isFaceCarriedSubdivision_aux (n : ℕ) {B : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} (hB : B.IsCombinatorialSphere n) (hσ : σ ∈ B) (hσc : σ.card = n + 1) :
    ∃ w, w ∉ σ ∧ ({w} : Finset ι) ∈ B ∧ ∃ κ : Finset ι → Finset ι,
      IsFaceCarriedSubdivision B (simplexBoundary (insert w σ)) κ ∧ κ ∅ = ∅ ∧
      (∀ x ∈ insert w σ, κ {x} = {x}) ∧ faceCarriedSub B κ σ = simplex σ := by
  induction n generalizing B σ with
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := isCombinatorialSphere_zero_iff.mp hB
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hσc
    have h2 : 2 ≤ ({a, b} : Finset ι).card := by rw [Finset.card_pair hab]
    have hs : s ∈ ({a, b} : Finset ι) := (singleton_mem_simplexBoundary h2).mp hσ
    obtain ⟨w, hws, hW⟩ : ∃ w, w ≠ s ∧ insert w {s} = ({a, b} : Finset ι) := by
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact ⟨b, hab.symm, Finset.pair_comm b s⟩
      · rw [Finset.mem_singleton.mp h]
        exact ⟨a, hab, rfl⟩
    refine ⟨w, Finset.notMem_singleton.mpr hws, (singleton_mem_simplexBoundary h2).mpr
      (hW ▸ Finset.mem_insert_self w _), id, ?_, rfl, fun _ _ => rfl,
      faceCarriedSub_id_simplexBoundary (mem_simplexBoundary.mp hσ).2⟩
    rw [hW]
    exact isFaceCarriedSubdivision_id_simplexBoundary _
  | succ n ih =>
    obtain ⟨v, hvσ⟩ := nonempty_of_mem hσ
    have hv : ({v} : Finset ι) ∈ B := singleton_mem_of_mem hσ hvσ
    have hτc : (σ.erase v).card = n + 1 := by rw [Finset.card_erase_of_mem hvσ, hσc]; rfl
    have hτ : σ.erase v ∈ link B {v} := erase_mem_link hσ hvσ (Finset.card_pos.mp (by omega))
    obtain ⟨w, hwτ, hw, κ', h', hκ'0, hκ'x, hκ'τ⟩ :=
      ih (IsCombinatorialSphere.link_singleton hB hv) hτ hτc
    have hwv : w ≠ v := fun h => notMem_of_mem_link hw (h ▸ Finset.mem_singleton_self w)
    have hvW' : v ∉ insert w (σ.erase v) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hwv, Finset.notMem_erase v σ⟩
    have hW'c : (insert w (σ.erase v)).card = n + 2 := by
      rw [Finset.card_insert_of_notMem hwτ, hτc]
    have hWeq : insert w σ = insert v (insert w (σ.erase v)) := by
      rw [Finset.insert_comm, Finset.insert_erase hvσ]
    refine ⟨w, fun h => hwτ (Finset.mem_erase.mpr ⟨hwv, h⟩), link_le hw,
      coneCarrier B v (insert w (σ.erase v)) κ', ?_, ?_, ?_, ?_⟩
    · rw [hWeq]
      exact isFaceCarriedSubdivision_coneCarrier h' hκ'0 hvW' hB hv hW'c
    · simp [coneCarrier, hκ'0]
    · intro x hx
      rw [hWeq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [coneCarrier_of_mem (Finset.mem_singleton_self x), Finset.erase_singleton, hκ'0,
          insert_empty_eq]
      · have hxlk : ({x} : Finset ι) ∈ link B {v} := by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hw
          · exact mem_of_mem_of_subset hτ (Finset.singleton_subset_iff.mpr hx)
              (Finset.singleton_nonempty x)
        rw [coneCarrier_of_mem_link hxlk, hκ'x x hx]
    · rw [faceCarriedSub_coneCarrier_of_mem h' hκ'0 hvW' hv hvσ
        (Finset.ssubset_insert hwτ), hκ'τ, disjJoin_point_simplex, Finset.insert_erase hvσ]

/-- **Theorem 4.2 of arXiv:1701.04955**, combinatorial form. Let `B` be a combinatorial
`n`-sphere and `σ` a facet of `B`. There are a vertex `w ∉ σ` of `B` and a face carrier `κ`
exhibiting `B` as a subdivision of the boundary of the `(n + 1)`-simplex on `σ ∪ {w}` in which
`σ` is a facet of the simplex: the piece of `B` over the facet `σ` of the simplex is the simplex
`σ` itself, and the piece over each vertex `b` of the simplex is the vertex `b` of `B`. -/
theorem exists_isFaceCarriedSubdivision_simplexBoundary {n : ℕ}
    {B : PreAbstractSimplicialComplex ι} (hB : B.IsCombinatorialSphere n) {σ : Finset ι}
    (hσ : σ ∈ B) (hσc : σ.card = n + 1) :
    ∃ w, w ∉ σ ∧ ({w} : Finset ι) ∈ B ∧ ∃ κ : Finset ι → Finset ι,
      IsFaceCarriedSubdivision B (simplexBoundary (insert w σ)) κ ∧
      (∀ b ∈ insert w σ, faceCarriedSub B κ {b} = simplex {b}) ∧
      faceCarriedSub B κ σ = simplex σ := by
  obtain ⟨w, hwσ, hw, κ, h, -, hκx, hκσ⟩ := exists_isFaceCarriedSubdivision_aux n hB hσ hσc
  refine ⟨w, hwσ, hw, κ, h, fun b hb => h.faceCarriedSub_singleton_eq ?_ (hκx b hb), hκσ⟩
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact hw
  · exact singleton_mem_of_mem hσ hb

end Sphere

end TopComb.Pseudomanifold
