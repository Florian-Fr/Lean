module

public import TopComb.Cech.Cohomology

@[expose] public section

/-!
# Surjectivity of `π^*` from a single covering

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.9.1 (p. 154). Let
`π : X → Y` be a surjective map, `B ⊆ Y` and `A = π⁻¹(B)`. For an open covering `𝒱` of `Y`,
the nerve of `π⁻¹𝒱` is that of `𝒱`: `V ↦ π⁻¹(V)` is a bijection on the vertices, and a face
meets `B` exactly when its preimage meets `A`.

* `Cech.GCovering.comapVertex`: the vertex `π⁻¹(V)` of `π⁻¹𝒱` of a vertex `V` of `𝒱`, and
  `Cech.GCovering.comapVertexMap`, the simplicial map `K(𝒱) → K(π⁻¹𝒱)`.
* `Cech.GCovering.cohomologyMap_comapVertexMap_comp`: with a projection `π⁻¹𝒱 → 𝒱` along `π`,
  it induces the identity of `Hⁿ(K(π⁻¹𝒱), K(π⁻¹𝒱|A))`; so the map
  `Hⁿ(K(𝒱), K(𝒱|B)) → Hⁿ(K(π⁻¹𝒱), K(π⁻¹𝒱|A))` of the projection is onto
  (`Cech.GCovering.surjective_cohomologyMap_comapProjection`).
* `Cech.surjective_cohomologyMap_of_refines`: **Lemma III.9.1**. If
  `Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` is onto for a covering `𝒰` of `X` and `π⁻¹𝒱` refines `𝒰`
  for a covering `𝒱` of `Y`, then `π^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` is onto.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

namespace GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
  (hπ : Continuous π) (hsurj : Function.Surjective π)

/-- **The vertex `π⁻¹(V)` of `π⁻¹𝒱`** of a vertex `V` of an open covering `𝒱` of `Y`, for a
surjective map `π`. -/
def comapVertex (𝒱 : Covering Y) (V : 𝒱.Vertex) : (𝒱.comap π hπ fun _ _ => rfl).Vertex :=
  ⟨π ⁻¹' V.val, mem_comap_sets.mpr ⟨⟨V, rfl⟩, V.nonempty.preimage hsurj⟩,
    V.nonempty.preimage hsurj⟩

@[simp]
theorem comapVertex_val (𝒱 : Covering Y) (V : 𝒱.Vertex) :
    (comapVertex hπ hsurj 𝒱 V).val = π ⁻¹' V.val :=
  rfl

variable {hπ hsurj} in
/-- A point of `X` whose image lies in every member of a face lies in every member of the image
face. -/
theorem mem_iInter_image_comapVertex {𝒱 : Covering Y} {s : Finset 𝒱.Vertex} {x : X}
    (hx : π x ∈ ⋂ V ∈ s, V.val) :
    x ∈ ⋂ W ∈ s.image (comapVertex hπ hsurj 𝒱), W.val := by
  refine mem_iInter₂.mpr fun W hW => ?_
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
  exact mem_iInter₂.mp hx V hV

/-- **The simplicial map `K(𝒱) → K(π⁻¹𝒱)`**, `V ↦ π⁻¹(V)`, for a surjective map `π`. -/
def comapVertexMap (𝒱 : Covering Y) :
    SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex
      (𝒱.comap π hπ fun _ _ => rfl).nerve.toPreAbstractSimplicialComplex :=
  ⟨comapVertex hπ hsurj 𝒱, fun _ hs => by
    obtain ⟨y, hy⟩ := hs.2
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨hs.1.image _, x, mem_iInter_image_comapVertex (hy : π x ∈ _)⟩⟩

@[simp]
theorem coe_comapVertexMap (𝒱 : Covering Y) :
    ⇑(comapVertexMap hπ hsurj 𝒱) = comapVertex hπ hsurj 𝒱 :=
  rfl

/-- The simplicial map `K(𝒱) → K(π⁻¹𝒱)` sends `K(𝒱|B)` into `K(π⁻¹𝒱|π⁻¹(B))`. -/
theorem comapVertexMap_mapsTo (𝒱 : Covering Y) (B : Set Y) ⦃s : Finset 𝒱.Vertex⦄
    (hs : s ∈ 𝒱.subnerve .rel B) :
    s.image (comapVertexMap hπ hsurj 𝒱) ∈
      (𝒱.comap π hπ fun _ _ => rfl).subnerve .rel (π ⁻¹' B) := by
  obtain ⟨hne, y, hy, hyB⟩ := hs
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨hne.image _, x, mem_iInter_image_comapVertex (hsurj := hsurj) hy, hyB⟩

/-- `V ↦ π⁻¹(q V)` is a refinement projection of `π⁻¹𝒱` to itself, for a projection `q` along
`π` to `𝒱`. -/
theorem isProjection_comapVertex_comp {𝒱 : Covering Y}
    {q : (𝒱.comap π hπ fun _ _ => rfl).Vertex → 𝒱.Vertex}
    (hq : IsProjectionAlong π (𝒱.comap π hπ fun _ _ => rfl) 𝒱 q) :
    IsProjection (𝒱.comap π hπ fun _ _ => rfl) (𝒱.comap π hπ fun _ _ => rfl)
      (comapVertex hπ hsurj 𝒱 ∘ q) :=
  fun W => hq W

variable {R : Type v} [CommRing R]

/-- **The nerve of `π⁻¹𝒱` is that of `𝒱`** (Bredon, proof of Lemma III.9.1, p. 154): for a
projection `q : π⁻¹𝒱 → 𝒱` along a surjective map `π`, the map
`Hⁿ(K(π⁻¹𝒱), K(π⁻¹𝒱|π⁻¹B)) → Hⁿ(K(𝒱), K(𝒱|B))` of `V ↦ π⁻¹(V)` followed by `q^*` is the
identity. -/
theorem cohomologyMap_comapVertexMap_comp {𝒱 : Covering Y} (B : Set Y)
    {q : (𝒱.comap π hπ fun _ _ => rfl).Vertex → 𝒱.Vertex}
    (hq : IsProjectionAlong π (𝒱.comap π hπ fun _ _ => rfl) 𝒱 q)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (comapVertexMap hπ hsurj 𝒱)
        (comapVertexMap_mapsTo hπ hsurj 𝒱 B)) M n ≫
      hq.cohomologyMap .rel (subset_rfl : π ⁻¹' B ⊆ π ⁻¹' B) M n = 𝟙 _ := by
  have hsq := isProjection_comapVertex_comp hπ hsurj hq
  have h := cohomologyMap_relChainComplexMap_comp hq.simplicialMap
    (fun _ hs => hq.image_mem_subnerve (k := .rel) (subset_rfl : π ⁻¹' B ⊆ π ⁻¹' B) hs)
    (comapVertexMap hπ hsurj 𝒱) (comapVertexMap_mapsTo hπ hsurj 𝒱 B) hsq.simplicialMap
    (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (k := .rel)
      (isProjectionAlong_id_iff.mpr hsq) subset_rfl hs)
    (fun _ => rfl) M n
  refine h.trans ?_
  exact (IsProjection.cohomologyMap_eq .rel (π ⁻¹' B) M n hsq (isProjection_id _)).trans
    (cohomologyMap_isProjection_id .rel (π ⁻¹' B) M n _)

include hsurj in
/-- **The map of a projection along a surjective map is onto** on the cohomology of the nerves:
`Hⁿ(K(𝒱), K(𝒱|B)) → Hⁿ(K(π⁻¹𝒱), K(π⁻¹𝒱|π⁻¹B))`. -/
theorem surjective_cohomologyMap_comapProjection {𝒱 : Covering Y} (B : Set Y)
    {q : (𝒱.comap π hπ fun _ _ => rfl).Vertex → 𝒱.Vertex}
    (hq : IsProjectionAlong π (𝒱.comap π hπ fun _ _ => rfl) 𝒱 q)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Function.Surjective (hq.cohomologyMap .rel (subset_rfl : π ⁻¹' B ⊆ π ⁻¹' B) M n).hom :=
  fun w => ⟨_, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comapVertexMap_comp hπ hsurj B hq M n)) w)⟩

end GCovering

open GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
  {R : Type v} [CommRing R]

/-- **Lemma III.9.1** (Bredon, *Introduction to Compact Transformation Groups*, Lemma III.9.1,
p. 154). Let `π : X → Y` be a surjective map, `B ⊆ Y` and `A = π⁻¹(B)` (the book takes `B`
closed; the argument does not use it). Let `𝒰` be an open covering of `X` such that
`Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` is onto. If there is an open covering `𝒱` of `Y` such that
`π⁻¹𝒱` refines `𝒰`, then `π^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` is onto. -/
theorem surjective_cohomologyMap_of_refines (hπ : Continuous π) (hsurj : Function.Surjective π)
    {B : Set Y} {A : Set X} (hAB : A = π ⁻¹' B) (M : ModuleCat.{max u v} R) (n : ℕ)
    (𝒰 : Covering X) (h𝒰 : Function.Surjective (toCohomology .rel A M n 𝒰).hom)
    (𝒱 : Covering Y) (h𝒱 : (𝒱.comap π hπ fun _ _ => rfl).Refines 𝒰) :
    Function.Surjective
      (cohomologyMap (G := PUnit.{1}) .rel M n hπ (fun _ _ => rfl) hAB.le).hom := by
  subst hAB
  intro z
  obtain ⟨y, rfl⟩ := h𝒰 z
  have hr := h𝒱.isProjection_projection
  have hq := isProjectionAlong_comapProjection hπ (fun _ _ => rfl) 𝒱
  obtain ⟨v, hv⟩ := surjective_cohomologyMap_comapProjection hπ hsurj B hq M n
    ((hr.cohomologyMap .rel (π ⁻¹' B) M n).hom y)
  refine ⟨(toCohomology .rel B M n 𝒱).hom v, ?_⟩
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_comp_cohomologyMap (k := .rel) (M := M) (n := n) hπ (fun _ _ => rfl) hq
      (subset_rfl : π ⁻¹' B ⊆ π ⁻¹' B))) v
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (IsProjection.cohomologyMap_comp_toCohomology (k := .rel) (A := π ⁻¹' B) (M := M) (n := n)
      h𝒱 hr)) y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [e₁, hv, e₂]

end TopComb.Cech
