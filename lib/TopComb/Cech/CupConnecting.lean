module

public import TopComb.Cech.CupProduct
public import TopComb.Cech.ClosedSubspace
public import TopComb.Smith.CupTriple

@[expose] public section

/-!
# Cup products and the connecting maps of Čech triples and closed pairs

Bredon, *Introduction to Compact Transformation Groups*, Section III.6 (p. 139) and the cup product
of p. 162. For subsets `B₁ ⊆ A₁` of a `G`-space `X`, the groups `Ȟᵖ_X(A₁, B₁; M₁)` of the exact
sequence of the triple `(X, A₁, B₁)` (`Cech.cohomologyIn`) carry products with the classes of
`Ȟ^q(X, B₂; M₂)` on either side (`Cech.cupIn`, `Cech.cupInLeft`), induced by the products of the
nerves of `TopComb.Smith.CupTriple`. The connecting map `δ : Ȟᵖ_X(A₁, B₁) → Ȟᵖ⁺¹(X, A₁)` of the
triple satisfies

* `δ(x ∪ u) = δx ∪ u` (`Cech.cohomologyInConnecting_cupIn`),
* `δ(u ∪ x) = (−1)^q u ∪ δx` for `u` of degree `q` (`Cech.cohomologyInConnecting_cupInLeft`),

and the maps `i^* : Ȟ(X, B₁) → Ȟ_X(A₁, B₁)` and `f^*` of equivariant maps commute with the
products (`Cech.cohomologyToIn_cup`, `Cech.cohomologyInMap_cupIn`, …).

For a closed subspace `S` of a Hausdorff space `X`, through `Ȟⁿ_X(S) ≅ Ȟⁿ(S)`
(`Cech.cohomologyInIsoOfClosed`), the connecting map `δ : Ȟᵖ(S) → Ȟᵖ⁺¹(X, S)` of the closed pair
satisfies `δ(y ∪ u|_S) = δy ∪ u` and `δ(u|_S ∪ y) = (−1)^q u ∪ δy`
(`Cech.closedConnecting_cup_restriction`, `Cech.closedConnecting_restriction_cup`). With the
maps `Ȟ(X, S) → Ȟ(X)` (`Cech.cohomologyMapOfSubset_cup`) and the restriction `Ȟ(X) → Ȟ(S)`
(`Cech.cohomologyRestriction_cup`), the exact sequence of the closed pair is a sequence of
modules over `Ȟ*(X; R)`, its maps linear up to the stated signs.

The products on colimits come from a general construction: compatible bilinear maps
`F₁(j) × F₂(j) → F₃(j)` of diagrams over a directed order induce a bilinear map of the colimits
(`Cech.colimitPairing`).
-/

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u v w t

section ColimitPairing

variable {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J] {R : Type v} [CommRing R]

/-- **Every element of a directed colimit of modules comes from a term of the diagram.** -/
theorem exists_colimit_ι_eq {F : J ⥤ ModuleCat.{t} R} [HasColimit F]
    (x : (colimit F : ModuleCat.{t} R)) :
    ∃ (j : J) (y : F.obj j), (colimit.ι F j).hom y = x := by
  let S : J → Submodule R ↑(colimit F : ModuleCat.{t} R) := fun j =>
    LinearMap.range (colimit.ι F j).hom
  have hle : ∀ ⦃i j : J⦄ (h : i ≤ j), S i ≤ S j := fun i j h _ ⟨y, hy⟩ =>
    ⟨(F.map (homOfLE h)).hom y, by
      rw [← hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, colimit.w]⟩
  have hdir : Directed (· ≤ ·) S := fun i j => by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hle hik, hle hjk⟩
  have key : ModuleCat.ofHom (iSup S).mkQ = 0 := by
    refine colimit.hom_ext fun j => ?_
    rw [Limits.comp_zero]
    ext y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_iSup_of_mem j ⟨y, rfl⟩
  have hx : (iSup S).mkQ x = 0 := by
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) x
    simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] using e
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_iSup_of_directed S hdir] at hx
  obtain ⟨j, y, hy⟩ := hx
  exact ⟨j, y, hy⟩

/-- **Two elements of directed colimits come from one term.** -/
theorem exists_colimit_ι_eq₂ {F₁ F₂ : J ⥤ ModuleCat.{t} R} [HasColimit F₁] [HasColimit F₂]
    (x₁ : (colimit F₁ : ModuleCat.{t} R)) (x₂ : (colimit F₂ : ModuleCat.{t} R)) :
    ∃ (j : J) (y₁ : F₁.obj j) (y₂ : F₂.obj j),
      (colimit.ι F₁ j).hom y₁ = x₁ ∧ (colimit.ι F₂ j).hom y₂ = x₂ := by
  obtain ⟨i, y₁, rfl⟩ := exists_colimit_ι_eq x₁
  obtain ⟨j, y₂, rfl⟩ := exists_colimit_ι_eq x₂
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  refine ⟨k, (F₁.map (homOfLE hik)).hom y₁, (F₂.map (homOfLE hjk)).hom y₂, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, colimit.w]
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, colimit.w]

variable {F₁ F₂ F₃ : J ⥤ ModuleCat.{t} R} [HasColimit F₁] [HasColimit F₂] [HasColimit F₃]
  (β : ∀ j, F₁.obj j →ₗ[R] F₂.obj j →ₗ[R] F₃.obj j)
  (hβ : ∀ ⦃i j : J⦄ (g : i ⟶ j) (x : F₁.obj i) (y : F₂.obj i),
    β j ((F₁.map g).hom x) ((F₂.map g).hom y) = (F₃.map g).hom (β i x y))

omit [Nonempty J] [HasColimit F₁] [HasColimit F₂] in
include hβ in
/-- The image in the colimit of the product of the transports of two elements to a common
term does not depend on the term. -/
theorem colimit_ι_pairing_eq {i j k k' : J} (a : i ⟶ k) (b : j ⟶ k) (a' : i ⟶ k')
    (b' : j ⟶ k') (x : F₁.obj i) (y : F₂.obj j) :
    (colimit.ι F₃ k).hom (β k ((F₁.map a).hom x) ((F₂.map b).hom y)) =
      (colimit.ι F₃ k').hom (β k' ((F₁.map a').hom x) ((F₂.map b').hom y)) := by
  obtain ⟨m, hkm, hk'm⟩ := exists_ge_ge k k'
  have e : ∀ {l : J} (c : i ⟶ l) (d : j ⟶ l) (e : l ⟶ m),
      (colimit.ι F₃ l).hom (β l ((F₁.map c).hom x) ((F₂.map d).hom y)) =
        (colimit.ι F₃ m).hom (β m ((F₁.map (c ≫ e)).hom x) ((F₂.map (d ≫ e)).hom y)) := by
    intro l c d e
    rw [← colimit.w F₃ e]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.map_comp]
    rw [hβ]
  rw [e a b (homOfLE hkm), e a' b' (homOfLE hk'm)]
  congr 4

/-- A chosen upper bound of two terms. -/
def upperBound (i j : J) : J :=
  (exists_ge_ge i j).choose

omit [Nonempty J] in
theorem le_upperBound_left (i j : J) : i ≤ upperBound i j :=
  (exists_ge_ge i j).choose_spec.1

omit [Nonempty J] in
theorem le_upperBound_right (i j : J) : j ≤ upperBound i j :=
  (exists_ge_ge i j).choose_spec.2

/-- The product with an element of `F₁(i)`, on the colimit of `F₂`, as a cocone. -/
def colimitPairingCocone (i : J) (x : F₁.obj i) : Cocone F₂ where
  pt := colimit F₃
  ι :=
    { app := fun j => ModuleCat.ofHom ((colimit.ι F₃ (upperBound i j)).hom ∘ₗ
        β (upperBound i j) ((F₁.map (homOfLE (le_upperBound_left i j))).hom x) ∘ₗ
          (F₂.map (homOfLE (le_upperBound_right i j))).hom)
      naturality := fun j j' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
        rw [← LinearMap.comp_apply (F₂.map _).hom, ← ModuleCat.hom_comp, ← Functor.map_comp]
        exact colimit_ι_pairing_eq β hβ _ _ _ _ x y }

/-- The product with an element of `F₁(i)`, on the colimit of `F₂`. -/
def colimitPairingRight (i : J) (x : F₁.obj i) : colimit F₂ ⟶ colimit F₃ :=
  colimit.desc F₂ (colimitPairingCocone β hβ i x)

omit [Nonempty J] [HasColimit F₁] in
theorem colimitPairingRight_ι {i j k : J} (a : i ⟶ k) (b : j ⟶ k) (x : F₁.obj i)
    (y : F₂.obj j) :
    (colimitPairingRight β hβ i x).hom ((colimit.ι F₂ j).hom y) =
      (colimit.ι F₃ k).hom (β k ((F₁.map a).hom x) ((F₂.map b).hom y)) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (colimit.ι_desc (colimitPairingCocone β hβ i x) j)) y
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  exact e.trans (colimit_ι_pairing_eq β hβ _ _ _ _ x y)

omit [Nonempty J] [HasColimit F₁] in
theorem colimitPairingRight_map {i i' : J} (g : i ⟶ i') (x : F₁.obj i) :
    colimitPairingRight β hβ i' ((F₁.map g).hom x) = colimitPairingRight β hβ i x := by
  refine colimit.hom_ext fun j => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i' j
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk),
    colimitPairingRight_ι β hβ (g ≫ homOfLE hik) (homOfLE hjk), Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The products with the elements of `F₁(i)`, as a linear map. -/
def colimitPairingOuter (i : J) :
    F₁.obj i ⟶
      ModuleCat.of R (ModuleCat.carrier (colimit F₂) →ₗ[R] ModuleCat.carrier (colimit F₃)) :=
  ModuleCat.ofHom
    { toFun := fun x => (colimitPairingRight β hβ i x).hom
      map_add' := fun x x' => by
        refine LinearMap.ext fun z => ?_
        obtain ⟨j, y, rfl⟩ := exists_colimit_ι_eq z
        obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
        rw [LinearMap.add_apply, colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk),
          colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk),
          colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk)]
        simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r x => by
        refine LinearMap.ext fun z => ?_
        obtain ⟨j, y, rfl⟩ := exists_colimit_ι_eq z
        obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
        rw [LinearMap.smul_apply, colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk),
          colimitPairingRight_ι β hβ (homOfLE hik) (homOfLE hjk)]
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- The products with the elements of the terms of `F₁`, as a cocone. -/
def colimitPairingOuterCocone : Cocone F₁ where
  pt := ModuleCat.of R (ModuleCat.carrier (colimit F₂) →ₗ[R] ModuleCat.carrier (colimit F₃))
  ι :=
    { app := colimitPairingOuter β hβ
      naturality := fun i i' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        change (colimitPairingRight β hβ i' ((F₁.map g).hom x)).hom =
          (colimitPairingRight β hβ i x).hom
        rw [colimitPairingRight_map] }

/-- **The bilinear map of colimits induced by compatible bilinear maps** `F₁(j) × F₂(j) → F₃(j)`
of diagrams over a directed order. -/
def colimitPairing :
    ModuleCat.carrier (colimit F₁) →ₗ[R] ModuleCat.carrier (colimit F₂) →ₗ[R]
      ModuleCat.carrier (colimit F₃) :=
  (colimit.desc F₁ (colimitPairingOuterCocone β hβ)).hom

/-- **The pairing of colimits on the images of the terms**: for `i, j ≤ k`, the product of the
images of `x ∈ F₁(i)` and `y ∈ F₂(j)` is the image of the product of their transports to `k`. -/
theorem colimitPairing_ι_ι {i j k : J} (a : i ⟶ k) (b : j ⟶ k) (x : F₁.obj i)
    (y : F₂.obj j) :
    colimitPairing β hβ ((colimit.ι F₁ i).hom x) ((colimit.ι F₂ j).hom y) =
      (colimit.ι F₃ k).hom (β k ((F₁.map a).hom x) ((F₂.map b).hom y)) := by
  have e : colimitPairing β hβ ((colimit.ι F₁ i).hom x) = (colimitPairingRight β hβ i x).hom :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.ι_desc (colimitPairingOuterCocone β hβ) i)) x
  rw [e, colimitPairingRight_ι β hβ a b]

/-- The pairing of colimits on the images of one term. -/
theorem colimitPairing_ι (j : J) (x : F₁.obj j) (y : F₂.obj j) :
    colimitPairing β hβ ((colimit.ι F₁ j).hom x) ((colimit.ι F₂ j).hom y) =
      (colimit.ι F₃ j).hom (β j x y) := by
  rw [colimitPairing_ι_ι β hβ (𝟙 j) (𝟙 j), F₁.map_id, F₂.map_id]
  rfl

end ColimitPairing

open GCovering

section Elementwise

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ}

/-- `δ` on the image of the cohomology of a pair of subcomplexes of a nerve, on elements. -/
theorem toCohomologyIn_cohomologyInConnecting_apply {A B : Set X} (hBA : B ⊆ A)
    (𝒰 : GCovering G X) (z : 𝒰.tripleCohomology .rel hBA M n) :
    (cohomologyInConnecting G .rel hBA M n).hom ((toCohomologyIn .rel hBA M n 𝒰).hom z) =
      (toCohomology .rel A M (n + 1) 𝒰).hom
        ((Smith.tripleCohomologyConnecting M (𝒰.subnerve_mono (k := .rel) hBA) n).hom z) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInConnecting .rel hBA M n 𝒰)) z
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e

/-- `i^*` on the image of the cohomology of a nerve, on elements. -/
theorem toCohomology_cohomologyToIn_apply {A B : Set X} (hBA : B ⊆ A) (𝒰 : GCovering G X)
    (z : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B) R M n) :
    (cohomologyToIn G .rel hBA M n).hom ((toCohomology .rel B M n 𝒰).hom z) =
      (toCohomologyIn .rel hBA M n 𝒰).hom ((Smith.cohomologyMap
        (Smith.tripleInclusion R (𝒰.subnerve_mono (k := .rel) hBA)) M n).hom z) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_cohomologyToIn .rel hBA M n 𝒰)) z
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e

variable {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- `f^*` on the image of the cohomology of a pair of subcomplexes of a nerve, on elements. -/
theorem toCohomologyIn_cohomologyInMap_apply {A B : Set X} {A' B' : Set Y} (hBA : B ⊆ A)
    (hBA' : B' ⊆ A') {𝒰 : GCovering G Y} {𝒱 : GCovering G X} {π : 𝒱.Vertex → 𝒰.Vertex}
    (hπ : IsProjectionAlong f 𝒱 𝒰 π) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (z : 𝒰.tripleCohomology .rel hBA' M n) :
    (cohomologyInMap .rel M n hf hfe hBA hBA' hA hB).hom ((toCohomologyIn .rel hBA' M n 𝒰).hom z) =
      (toCohomologyIn .rel hBA M n 𝒱).hom
        ((hπ.tripleCohomologyMap .rel hBA hBA' hA hB M n).hom z) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_comp_cohomologyInMap (hBA := hBA) hf hfe hπ hA hB)) z
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e

/-- `f^*` on the image of the cohomology of a nerve, on elements. -/
theorem toCohomology_cohomologyMap_apply {A : Set X} {A' : Set Y} {𝒰 : GCovering G Y}
    {𝒱 : GCovering G X} {π : 𝒱.Vertex → 𝒰.Vertex} (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hA : A ⊆ f ⁻¹' A') (z : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A') R M n) :
    (cohomologyMap .rel M n hf hfe hA).hom ((toCohomology .rel A' M n 𝒰).hom z) =
      (toCohomology .rel A M n 𝒱).hom ((hπ.cohomologyMap .rel hA M n).hom z) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_comp_cohomologyMap hf hfe hπ hA)) z
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e

end Elementwise

section Nerve

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {f : X → Y} {𝒱 : GCovering G X} {𝒰 : GCovering G Y}
  {π : 𝒱.Vertex → 𝒰.Vertex}

/-- **The products on the pairs of subcomplexes of the nerves commute with projections along a
map** `f : X → Y`. -/
theorem GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHom
    (hπ : IsProjectionAlong f 𝒱 𝒰 π) {A₁ B₁ B₂ A₃ B₃ : Set Y} {A₁' B₁' B₂' A₃' B₃' : Set X}
    (hB : B₃ ⊆ B₁ ∪ B₂) (hB' : B₃' ⊆ B₁' ∪ B₂') (h₁ : B₁ ⊆ A₁) (h₃ : B₃ ⊆ A₃)
    (h₃₁ : A₃ ⊆ A₁) (h₁' : B₁' ⊆ A₁') (h₃' : B₃' ⊆ A₃') (h₃₁' : A₃' ⊆ A₁')
    (hA₁ : A₁' ⊆ f ⁻¹' A₁) (hB₁ : B₁' ⊆ f ⁻¹' B₁) (hB₂ : B₂' ⊆ f ⁻¹' B₂)
    (hA₃ : A₃' ⊆ f ⁻¹' A₃) (hB₃ : B₃' ⊆ f ⁻¹' B₃) {p q n : ℕ} (h : p + q = n)
    (x : 𝒰.tripleCohomology .rel h₁ M₁ p)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B₂) R M₂ q) :
    (hπ.tripleCohomologyMap .rel h₃' h₃ hA₃ hB₃ M₃ n).hom
        (Smith.tripleCupHom μ (𝒰.cupCompatible hB) (𝒰.subnerve_mono (k := .rel) h₁)
          (𝒰.subnerve_mono (k := .rel) h₃) (𝒰.subnerve_mono (k := .rel) h₃₁) h x y) =
      Smith.tripleCupHom μ (𝒱.cupCompatible hB') (𝒱.subnerve_mono (k := .rel) h₁')
        (𝒱.subnerve_mono (k := .rel) h₃') (𝒱.subnerve_mono (k := .rel) h₃₁') h
        ((hπ.tripleCohomologyMap .rel h₁' h₁ hA₁ hB₁ M₁ p).hom x)
        ((hπ.cohomologyMap .rel hB₂ M₂ q).hom y) :=
  Smith.tripleCupHom_naturality μ hπ.simplicialMap _ _ _ _ _ _ _ _ _ _ _ _ _ h x y

/-- **The products on the pairs of subcomplexes of the nerves commute with projections along a
map**, with the pair in the second factor. -/
theorem GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft
    (hπ : IsProjectionAlong f 𝒱 𝒰 π) {B₁ A₂ B₂ A₃ B₃ : Set Y} {B₁' A₂' B₂' A₃' B₃' : Set X}
    (hB : B₃ ⊆ B₁ ∪ B₂) (hB' : B₃' ⊆ B₁' ∪ B₂') (h₂ : B₂ ⊆ A₂) (h₃ : B₃ ⊆ A₃)
    (h₃₂ : A₃ ⊆ A₂) (h₂' : B₂' ⊆ A₂') (h₃' : B₃' ⊆ A₃') (h₃₂' : A₃' ⊆ A₂')
    (hB₁ : B₁' ⊆ f ⁻¹' B₁) (hA₂ : A₂' ⊆ f ⁻¹' A₂) (hB₂ : B₂' ⊆ f ⁻¹' B₂)
    (hA₃ : A₃' ⊆ f ⁻¹' A₃) (hB₃ : B₃' ⊆ f ⁻¹' B₃) {p q n : ℕ} (h : q + p = n)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B₁) R M₁ q)
    (x : 𝒰.tripleCohomology .rel h₂ M₂ p) :
    (hπ.tripleCohomologyMap .rel h₃' h₃ hA₃ hB₃ M₃ n).hom
        (Smith.tripleCupHomLeft μ (𝒰.cupCompatible hB) (𝒰.subnerve_mono (k := .rel) h₂)
          (𝒰.subnerve_mono (k := .rel) h₃) (𝒰.subnerve_mono (k := .rel) h₃₂) h y x) =
      Smith.tripleCupHomLeft μ (𝒱.cupCompatible hB') (𝒱.subnerve_mono (k := .rel) h₂')
        (𝒱.subnerve_mono (k := .rel) h₃') (𝒱.subnerve_mono (k := .rel) h₃₂') h
        ((hπ.cohomologyMap .rel hB₁ M₁ q).hom y)
        ((hπ.tripleCohomologyMap .rel h₂' h₂ hA₂ hB₂ M₂ p).hom x) :=
  Smith.tripleCupHomLeft_naturality μ hπ.simplicialMap _ _ _ _ _ _ _ _ _ _ _ _ _ h y x

end Nerve

section Representatives

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M N : ModuleCat.{max u v} R} {p q : ℕ}

/-- A class of `Ȟᵖ_X(A, B)` and a class of `Ȟ^q(X, C)` come from the nerve of one covering. -/
theorem exists_rep_toCohomologyIn_toCohomology {A B C : Set X} {hBA : B ⊆ A}
    (x : cohomologyIn G X hBA M p) (y : cohomology G X C N q) :
    ∃ (𝒰 : GCovering G X) (a : 𝒰.tripleCohomology .rel hBA M p)
      (b : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel C) R N q),
      (toCohomologyIn .rel hBA M p 𝒰).hom a = x ∧ (toCohomology .rel C N q 𝒰).hom b = y :=
  exists_colimit_ι_eq₂ x y

/-- A class of `Ȟ^q(X, C)` and a class of `Ȟᵖ_X(A, B)` come from the nerve of one covering. -/
theorem exists_rep_toCohomology_toCohomologyIn {A B C : Set X} {hBA : B ⊆ A}
    (y : cohomology G X C N q) (x : cohomologyIn G X hBA M p) :
    ∃ (𝒰 : GCovering G X) (b : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel C) R N q)
      (a : 𝒰.tripleCohomology .rel hBA M p),
      (toCohomology .rel C N q 𝒰).hom b = y ∧ (toCohomologyIn .rel hBA M p 𝒰).hom a = x :=
  exists_colimit_ι_eq₂ y x

end Representatives

section Product

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  {A₁ B₁ B₂ A₃ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) (h₁ : B₁ ⊆ A₁) (h₃ : B₃ ⊆ A₃) (h₃₁ : A₃ ⊆ A₁)
  {p q n : ℕ} (h : p + q = n)

/-- The products `Hᵖ(K(𝒰|A₁), K(𝒰|B₁)) × H^q(K(𝒰), K(𝒰|B₂)) → Hⁿ(K(𝒰|A₃), K(𝒰|B₃))` of the
nerves. -/
def cupInNerve (𝒰 : GCovering G X) :
    (cohomologyInDiagram G X .rel h₁ M₁ p).obj 𝒰 →ₗ[R]
      (cohomologyDiagram G X .rel B₂ M₂ q).obj 𝒰 →ₗ[R]
        (cohomologyInDiagram G X .rel h₃ M₃ n).obj 𝒰 :=
  Smith.tripleCupHom μ (𝒰.cupCompatible hB) (𝒰.subnerve_mono (k := .rel) h₁)
    (𝒰.subnerve_mono (k := .rel) h₃) (𝒰.subnerve_mono (k := .rel) h₃₁) h

/-- The products of the nerves commute with the maps of the diagrams. -/
theorem cupInNerve_map ⦃𝒰 𝒱 : GCovering G X⦄ (g : 𝒰 ⟶ 𝒱)
    (x : (cohomologyInDiagram G X .rel h₁ M₁ p).obj 𝒰)
    (y : (cohomologyDiagram G X .rel B₂ M₂ q).obj 𝒰) :
    cupInNerve μ hB h₁ h₃ h₃₁ h 𝒱 (((cohomologyInDiagram G X .rel h₁ M₁ p).map g).hom x)
        (((cohomologyDiagram G X .rel B₂ M₂ q).map g).hom y) =
      ((cohomologyInDiagram G X .rel h₃ M₃ n).map g).hom (cupInNerve μ hB h₁ h₃ h₃₁ h 𝒰 x y) :=
  (IsProjectionAlong.tripleCohomologyMap_tripleCupHom (f := id) μ
    (leOfHom g).isProjection_projection hB hB h₁ h₃ h₃₁ h₁ h₃ h₃₁ subset_rfl subset_rfl
    subset_rfl subset_rfl subset_rfl h x y).symm

/-- **The product of the Čech cohomology of a pair in `X` with the Čech cohomology of `X`**:
`Ȟᵖ_X(A₁, B₁; M₁) × Ȟ^q(X, B₂; M₂) → Ȟⁿ_X(A₃, B₃; M₃)` for `p + q = n`, `A₃ ⊆ A₁` and
`B₃ ⊆ B₁ ∪ B₂` (Bredon, *Introduction to Compact Transformation Groups*, p. 139 and p. 162),
induced by the products of the nerves. -/
def cupIn :
    cohomologyIn G X h₁ M₁ p →ₗ[R] cohomology G X B₂ M₂ q →ₗ[R] cohomologyIn G X h₃ M₃ n :=
  colimitPairing (cupInNerve μ hB h₁ h₃ h₃₁ h) (cupInNerve_map μ hB h₁ h₃ h₃₁ h)

/-- **The product `cupIn` on classes of one nerve.** -/
theorem cupIn_toCohomologyIn (𝒰 : GCovering G X) (x : 𝒰.tripleCohomology .rel h₁ M₁ p)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B₂) R M₂ q) :
    cupIn μ hB h₁ h₃ h₃₁ h ((toCohomologyIn .rel h₁ M₁ p 𝒰).hom x)
        ((toCohomology .rel B₂ M₂ q 𝒰).hom y) =
      (toCohomologyIn .rel h₃ M₃ n 𝒰).hom (Smith.tripleCupHom μ (𝒰.cupCompatible hB)
        (𝒰.subnerve_mono (k := .rel) h₁) (𝒰.subnerve_mono (k := .rel) h₃)
        (𝒰.subnerve_mono (k := .rel) h₃₁) h x y) :=
  colimitPairing_ι (cupInNerve μ hB h₁ h₃ h₃₁ h) (cupInNerve_map μ hB h₁ h₃ h₃₁ h) 𝒰 x y

/-- **The connecting map of a triple and the product** (Bredon, *Introduction to Compact
Transformation Groups*, p. 162): for `x ∈ Ȟᵖ_X(A₁, B₁; M₁)` and `y ∈ Ȟ^q(X, B₂; M₂)`,
`δ(x ∪ y) = δx ∪ y` in `Ȟⁿ⁺¹(X, A₃; M₃)`. -/
theorem cohomologyInConnecting_cupIn (h' : p + 1 + q = n + 1) (x : cohomologyIn G X h₁ M₁ p)
    (y : cohomology G X B₂ M₂ q) :
    (cohomologyInConnecting G .rel h₃ M₃ n).hom (cupIn μ hB h₁ h₃ h₃₁ h x y) =
      cup μ (subset_union_of_subset_left h₃₁ B₂) h'
        ((cohomologyInConnecting G .rel h₁ M₁ p).hom x) y := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomologyIn_toCohomology x y
  rw [cupIn_toCohomologyIn, toCohomologyIn_cohomologyInConnecting_apply,
    toCohomologyIn_cohomologyInConnecting_apply, cup_toCohomology_self,
    Smith.tripleCohomologyConnecting_tripleCupHom μ _ _ _ _ h h']

/-- **The map `i^* : Ȟ(X, B) → Ȟ_X(A, B)` and the products**: `i^*(y ∪ z) = i^*y ∪ z` for
`y ∈ Ȟᵖ(X, B₁; M₁)` and `z ∈ Ȟ^q(X, B₂; M₂)`. -/
theorem cohomologyToIn_cup (y : cohomology G X B₁ M₁ p) (z : cohomology G X B₂ M₂ q) :
    (cohomologyToIn G .rel h₃ M₃ n).hom (cup μ hB h y z) =
      cupIn μ hB h₁ h₃ h₃₁ h ((cohomologyToIn G .rel h₁ M₁ p).hom y) z := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomology₂ y z
  rw [cup_toCohomology_self, toCohomology_cohomologyToIn_apply,
    toCohomology_cohomologyToIn_apply, cupIn_toCohomologyIn,
    Smith.cohomologyMap_tripleInclusion_cupHom μ _ _ _ (𝒰.subnerve_mono (k := .rel) h₃₁) h]

end Product

section ProductLeft

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  {B₁ A₂ B₂ A₃ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) (h₂ : B₂ ⊆ A₂) (h₃ : B₃ ⊆ A₃) (h₃₂ : A₃ ⊆ A₂)
  {p q n : ℕ} (h : q + p = n)

/-- The products `H^q(K(𝒰), K(𝒰|B₁)) × Hᵖ(K(𝒰|A₂), K(𝒰|B₂)) → Hⁿ(K(𝒰|A₃), K(𝒰|B₃))` of the
nerves. -/
def cupInLeftNerve (𝒰 : GCovering G X) :
    (cohomologyDiagram G X .rel B₁ M₁ q).obj 𝒰 →ₗ[R]
      (cohomologyInDiagram G X .rel h₂ M₂ p).obj 𝒰 →ₗ[R]
        (cohomologyInDiagram G X .rel h₃ M₃ n).obj 𝒰 :=
  Smith.tripleCupHomLeft μ (𝒰.cupCompatible hB) (𝒰.subnerve_mono (k := .rel) h₂)
    (𝒰.subnerve_mono (k := .rel) h₃) (𝒰.subnerve_mono (k := .rel) h₃₂) h

/-- The products of the nerves commute with the maps of the diagrams. -/
theorem cupInLeftNerve_map ⦃𝒰 𝒱 : GCovering G X⦄ (g : 𝒰 ⟶ 𝒱)
    (y : (cohomologyDiagram G X .rel B₁ M₁ q).obj 𝒰)
    (x : (cohomologyInDiagram G X .rel h₂ M₂ p).obj 𝒰) :
    cupInLeftNerve μ hB h₂ h₃ h₃₂ h 𝒱 (((cohomologyDiagram G X .rel B₁ M₁ q).map g).hom y)
        (((cohomologyInDiagram G X .rel h₂ M₂ p).map g).hom x) =
      ((cohomologyInDiagram G X .rel h₃ M₃ n).map g).hom
        (cupInLeftNerve μ hB h₂ h₃ h₃₂ h 𝒰 y x) :=
  (IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft (f := id) μ
    (leOfHom g).isProjection_projection hB hB h₂ h₃ h₃₂ h₂ h₃ h₃₂ subset_rfl subset_rfl
    subset_rfl subset_rfl subset_rfl h y x).symm

/-- **The product of the Čech cohomology of `X` with the Čech cohomology of a pair in `X`**:
`Ȟ^q(X, B₁; M₁) × Ȟᵖ_X(A₂, B₂; M₂) → Ȟⁿ_X(A₃, B₃; M₃)` for `q + p = n`, `A₃ ⊆ A₂` and
`B₃ ⊆ B₁ ∪ B₂` (Bredon, *Introduction to Compact Transformation Groups*, p. 139 and p. 162). -/
def cupInLeft :
    cohomology G X B₁ M₁ q →ₗ[R] cohomologyIn G X h₂ M₂ p →ₗ[R] cohomologyIn G X h₃ M₃ n :=
  colimitPairing (cupInLeftNerve μ hB h₂ h₃ h₃₂ h) (cupInLeftNerve_map μ hB h₂ h₃ h₃₂ h)

/-- **The product `cupInLeft` on classes of one nerve.** -/
theorem cupInLeft_toCohomologyIn (𝒰 : GCovering G X)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B₁) R M₁ q)
    (x : 𝒰.tripleCohomology .rel h₂ M₂ p) :
    cupInLeft μ hB h₂ h₃ h₃₂ h ((toCohomology .rel B₁ M₁ q 𝒰).hom y)
        ((toCohomologyIn .rel h₂ M₂ p 𝒰).hom x) =
      (toCohomologyIn .rel h₃ M₃ n 𝒰).hom (Smith.tripleCupHomLeft μ (𝒰.cupCompatible hB)
        (𝒰.subnerve_mono (k := .rel) h₂) (𝒰.subnerve_mono (k := .rel) h₃)
        (𝒰.subnerve_mono (k := .rel) h₃₂) h y x) :=
  colimitPairing_ι (cupInLeftNerve μ hB h₂ h₃ h₃₂ h) (cupInLeftNerve_map μ hB h₂ h₃ h₃₂ h) 𝒰
    y x

/-- **The connecting map of a triple and the product, in the second factor** (Bredon,
*Introduction to Compact Transformation Groups*, p. 162): for `y ∈ Ȟ^q(X, B₁; M₁)` and
`x ∈ Ȟᵖ_X(A₂, B₂; M₂)`, `δ(y ∪ x) = (−1)^q y ∪ δx` in `Ȟⁿ⁺¹(X, A₃; M₃)`. -/
theorem cohomologyInConnecting_cupInLeft (h' : q + (p + 1) = n + 1)
    (y : cohomology G X B₁ M₁ q) (x : cohomologyIn G X h₂ M₂ p) :
    (cohomologyInConnecting G .rel h₃ M₃ n).hom (cupInLeft μ hB h₂ h₃ h₃₂ h y x) =
      ((-1 : ℤ) ^ q) • cup μ (subset_union_of_subset_right h₃₂ B₁) h' y
        ((cohomologyInConnecting G .rel h₂ M₂ p).hom x) := by
  obtain ⟨𝒰, b, a, rfl, rfl⟩ := exists_rep_toCohomology_toCohomologyIn y x
  rw [cupInLeft_toCohomologyIn, toCohomologyIn_cohomologyInConnecting_apply,
    toCohomologyIn_cohomologyInConnecting_apply, cup_toCohomology_self,
    Smith.tripleCohomologyConnecting_tripleCupHomLeft μ _ _ _ _ h h', map_zsmul]

/-- **The map `i^* : Ȟ(X, B) → Ȟ_X(A, B)` and the products, in the second factor**:
`i^*(y ∪ z) = y ∪ i^*z` for `y ∈ Ȟ^q(X, B₁; M₁)` and `z ∈ Ȟᵖ(X, B₂; M₂)`. -/
theorem cohomologyToIn_cup' (y : cohomology G X B₁ M₁ q) (z : cohomology G X B₂ M₂ p) :
    (cohomologyToIn G .rel h₃ M₃ n).hom (cup μ hB h y z) =
      cupInLeft μ hB h₂ h₃ h₃₂ h y ((cohomologyToIn G .rel h₂ M₂ p).hom z) := by
  obtain ⟨𝒰, b, a, rfl, rfl⟩ := exists_rep_toCohomology₂ y z
  rw [cup_toCohomology_self, toCohomology_cohomologyToIn_apply,
    toCohomology_cohomologyToIn_apply, cupInLeft_toCohomologyIn,
    Smith.cohomologyMap_tripleInclusion_cupHom' μ _ _ _ (𝒰.subnerve_mono (k := .rel) h₃₂) h]

end ProductLeft

section Naturality

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {f : X → Y} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- **Naturality of the product `cupIn` for equivariant maps** `f`: `f^*(x ∪ y) = f^*x ∪ f^*y`
for `x ∈ Ȟᵖ_Y(A₁, B₁; M₁)` and `y ∈ Ȟ^q(Y, B₂; M₂)`. -/
theorem cohomologyInMap_cupIn {A₁ B₁ B₂ A₃ B₃ : Set Y} {A₁' B₁' B₂' A₃' B₃' : Set X}
    (hB : B₃ ⊆ B₁ ∪ B₂) (hB' : B₃' ⊆ B₁' ∪ B₂') (h₁ : B₁ ⊆ A₁) (h₃ : B₃ ⊆ A₃)
    (h₃₁ : A₃ ⊆ A₁) (h₁' : B₁' ⊆ A₁') (h₃' : B₃' ⊆ A₃') (h₃₁' : A₃' ⊆ A₁')
    (hA₁ : A₁' ⊆ f ⁻¹' A₁) (hB₁ : B₁' ⊆ f ⁻¹' B₁) (hB₂ : B₂' ⊆ f ⁻¹' B₂)
    (hA₃ : A₃' ⊆ f ⁻¹' A₃) (hB₃ : B₃' ⊆ f ⁻¹' B₃) {p q n : ℕ} (h : p + q = n)
    (x : cohomologyIn G Y h₁ M₁ p) (y : cohomology G Y B₂ M₂ q) :
    (cohomologyInMap .rel M₃ n hf hfe h₃' h₃ hA₃ hB₃).hom (cupIn μ hB h₁ h₃ h₃₁ h x y) =
      cupIn μ hB' h₁' h₃' h₃₁' h ((cohomologyInMap .rel M₁ p hf hfe h₁' h₁ hA₁ hB₁).hom x)
        ((cohomologyMap .rel M₂ q hf hfe hB₂).hom y) := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomologyIn_toCohomology x y
  have hπ := isProjectionAlong_comapProjection hf hfe 𝒰
  rw [cupIn_toCohomologyIn, toCohomologyIn_cohomologyInMap_apply hf hfe _ _ hπ,
    toCohomologyIn_cohomologyInMap_apply hf hfe _ _ hπ, toCohomology_cohomologyMap_apply hf hfe hπ,
    cupIn_toCohomologyIn, IsProjectionAlong.tripleCohomologyMap_tripleCupHom μ hπ hB hB' h₁ h₃
      h₃₁ h₁' h₃' h₃₁' hA₁ hB₁ hB₂ hA₃ hB₃ h]

/-- **Naturality of the product `cupInLeft` for equivariant maps** `f`: `f^*(y ∪ x) =
f^*y ∪ f^*x` for `y ∈ Ȟ^q(Y, B₁; M₁)` and `x ∈ Ȟᵖ_Y(A₂, B₂; M₂)`. -/
theorem cohomologyInMap_cupInLeft {B₁ A₂ B₂ A₃ B₃ : Set Y} {B₁' A₂' B₂' A₃' B₃' : Set X}
    (hB : B₃ ⊆ B₁ ∪ B₂) (hB' : B₃' ⊆ B₁' ∪ B₂') (h₂ : B₂ ⊆ A₂) (h₃ : B₃ ⊆ A₃)
    (h₃₂ : A₃ ⊆ A₂) (h₂' : B₂' ⊆ A₂') (h₃' : B₃' ⊆ A₃') (h₃₂' : A₃' ⊆ A₂')
    (hB₁ : B₁' ⊆ f ⁻¹' B₁) (hA₂ : A₂' ⊆ f ⁻¹' A₂) (hB₂ : B₂' ⊆ f ⁻¹' B₂)
    (hA₃ : A₃' ⊆ f ⁻¹' A₃) (hB₃ : B₃' ⊆ f ⁻¹' B₃) {p q n : ℕ} (h : q + p = n)
    (y : cohomology G Y B₁ M₁ q) (x : cohomologyIn G Y h₂ M₂ p) :
    (cohomologyInMap .rel M₃ n hf hfe h₃' h₃ hA₃ hB₃).hom (cupInLeft μ hB h₂ h₃ h₃₂ h y x) =
      cupInLeft μ hB' h₂' h₃' h₃₂' h ((cohomologyMap .rel M₁ q hf hfe hB₁).hom y)
        ((cohomologyInMap .rel M₂ p hf hfe h₂' h₂ hA₂ hB₂).hom x) := by
  obtain ⟨𝒰, b, a, rfl, rfl⟩ := exists_rep_toCohomology_toCohomologyIn y x
  have hπ := isProjectionAlong_comapProjection hf hfe 𝒰
  rw [cupInLeft_toCohomologyIn, toCohomologyIn_cohomologyInMap_apply hf hfe _ _ hπ,
    toCohomologyIn_cohomologyInMap_apply hf hfe _ _ hπ, toCohomology_cohomologyMap_apply hf hfe hπ,
    cupInLeft_toCohomologyIn, IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft μ hπ hB hB'
      h₂ h₃ h₃₂ h₂' h₃' h₃₂' hB₁ hA₂ hB₂ hA₃ hB₃ h]

end Naturality

section ClosedPair

variable {X : Type u} [TopologicalSpace X] [T2Space X] (S : Set X) {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hS : IsClosed S)

/-- `Ȟⁿ_X(S) ≅ Ȟⁿ(S)` followed by `i^* : Ȟⁿ(S) → Ȟⁿ_S(S)` is the map of the inclusion. -/
theorem cohomologyInIsoOfClosed_hom_cohomologyToIn_apply {M : ModuleCat.{max u v} R} {n : ℕ}
    (z : cohomologyIn PUnit.{1} X (empty_subset S) M n) :
    (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n).hom
        ((cohomologyInIsoOfClosed S M n hS).hom.hom z) =
      (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2) (empty_subset _)).hom
          z := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, cohomologyInIsoOfClosed, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [T2Space X] in
/-- `i^* : Ȟⁿ(S) → Ȟⁿ_S(S)` is injective. -/
theorem cohomologyToIn_univ_injective {M : ModuleCat.{max u v} R} {n : ℕ} :
    Function.Injective (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n).hom := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **The products with restricted classes under `Ȟ_X(S) ≅ Ȟ(S)`**: the isomorphism carries the
product `x ∪ u` of `x ∈ Ȟᵖ_X(S; M₁)` and `u ∈ Ȟ^q(X, B; M₂)` to the product with `u|_S`. -/
theorem cohomologyInIsoOfClosed_hom_cupIn {B : Set X} {p q n : ℕ} (h : p + q = n)
    (x : cohomologyIn PUnit.{1} X (empty_subset S) M₁ p) (u : cohomology PUnit.{1} X B M₂ q) :
    (cohomologyInIsoOfClosed S M₃ n hS).hom.hom
        (cupIn μ (empty_subset (∅ ∪ B)) (empty_subset S) (empty_subset S) subset_rfl h x u) =
      cup μ (empty_subset (∅ ∪ ∅)) h ((cohomologyInIsoOfClosed S M₁ p hS).hom.hom x)
        ((cohomologyMap (G := PUnit.{1}) .rel M₂ q continuous_subtype_val (fun _ _ => rfl)
          (empty_subset (Subtype.val ⁻¹' B))).hom u) := by
  refine cohomologyToIn_univ_injective S ?_
  rw [cohomologyInIsoOfClosed_hom_cohomologyToIn_apply,
    cohomologyToIn_cup μ (empty_subset (∅ ∪ ∅)) (subset_univ ∅) (subset_univ ∅) subset_rfl h,
    cohomologyInIsoOfClosed_hom_cohomologyToIn_apply]
  exact cohomologyInMap_cupIn μ continuous_subtype_val (fun _ _ => rfl) _ _ _ _ _ _ _ _
    (fun x _ => x.2) (empty_subset _) (empty_subset _) (fun x _ => x.2) (empty_subset _) h x u

/-- **The products with restricted classes under `Ȟ_X(S) ≅ Ȟ(S)`, in the second factor.** -/
theorem cohomologyInIsoOfClosed_hom_cupInLeft {B : Set X} {p q n : ℕ} (h : q + p = n)
    (u : cohomology PUnit.{1} X B M₁ q) (x : cohomologyIn PUnit.{1} X (empty_subset S) M₂ p) :
    (cohomologyInIsoOfClosed S M₃ n hS).hom.hom
        (cupInLeft μ (empty_subset (B ∪ ∅)) (empty_subset S) (empty_subset S) subset_rfl h u x) =
      cup μ (empty_subset (∅ ∪ ∅)) h
        ((cohomologyMap (G := PUnit.{1}) .rel M₁ q continuous_subtype_val (fun _ _ => rfl)
          (empty_subset (Subtype.val ⁻¹' B))).hom u)
        ((cohomologyInIsoOfClosed S M₂ p hS).hom.hom x) := by
  refine cohomologyToIn_univ_injective S ?_
  rw [cohomologyInIsoOfClosed_hom_cohomologyToIn_apply,
    cohomologyToIn_cup' μ (empty_subset (∅ ∪ ∅)) (subset_univ ∅) (subset_univ ∅) subset_rfl h,
    cohomologyInIsoOfClosed_hom_cohomologyToIn_apply]
  exact cohomologyInMap_cupInLeft μ continuous_subtype_val (fun _ _ => rfl) _ _ _ _ _ _ _ _
    (empty_subset _) (fun x _ => x.2) (empty_subset _) (fun x _ => x.2) (empty_subset _) h u x

/-- `Ȟⁿ_X(S) ≅ Ȟⁿ(S)`: the inverse followed by the map, on elements. -/
theorem cohomologyInIsoOfClosed_inv_hom_apply {M : ModuleCat.{max u v} R} {n : ℕ}
    (y : cohomology PUnit.{1} ↥S ∅ M n) :
    (cohomologyInIsoOfClosed S M n hS).hom.hom ((cohomologyInIsoOfClosed S M n hS).inv.hom y) =
      y := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- `Ȟⁿ_X(S) ≅ Ȟⁿ(S)`: the map followed by the inverse, on elements. -/
theorem cohomologyInIsoOfClosed_hom_inv_apply {M : ModuleCat.{max u v} R} {n : ℕ}
    (z : cohomologyIn PUnit.{1} X (empty_subset S) M n) :
    (cohomologyInIsoOfClosed S M n hS).inv.hom ((cohomologyInIsoOfClosed S M n hS).hom.hom z) =
      z := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- **The connecting map of a closed pair and the product** (Bredon, *Introduction to Compact
Transformation Groups*, p. 162): for a closed subspace `S` of a Hausdorff space `X`,
`y ∈ Ȟᵖ(S; M₁)` and `u ∈ Ȟ^q(X, B; M₂)`, `δ(y ∪ u|_S) = δy ∪ u` in `Ȟⁿ⁺¹(X, S; M₃)`. For
`B = ∅` the restriction is `Cech.cohomologyRestriction`. -/
theorem closedConnecting_cup_restriction {B : Set X} {p q n : ℕ} (h : p + q = n)
    (h' : p + 1 + q = n + 1) (y : cohomology PUnit.{1} ↥S ∅ M₁ p)
    (u : cohomology PUnit.{1} X B M₂ q) :
    (closedConnecting S M₃ n hS).hom (cup μ (empty_subset (∅ ∪ ∅)) h y
        ((cohomologyMap (G := PUnit.{1}) .rel M₂ q continuous_subtype_val (fun _ _ => rfl)
          (empty_subset (Subtype.val ⁻¹' B))).hom u)) =
      cup μ (subset_union_left (t := B)) h' ((closedConnecting S M₁ p hS).hom y) u := by
  obtain ⟨x, rfl⟩ : ∃ x, (cohomologyInIsoOfClosed S M₁ p hS).hom.hom x = y :=
    ⟨_, cohomologyInIsoOfClosed_inv_hom_apply S hS y⟩
  rw [← cohomologyInIsoOfClosed_hom_cupIn,
    closedConnecting, closedConnecting, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, cohomologyInIsoOfClosed_hom_inv_apply,
    cohomologyInIsoOfClosed_hom_inv_apply,
    cohomologyInConnecting_cupIn μ _ _ _ _ h h']

/-- **The connecting map of a closed pair and the product, in the second factor** (Bredon,
*Introduction to Compact Transformation Groups*, p. 162): for `u ∈ Ȟ^q(X, B; M₁)` and
`y ∈ Ȟᵖ(S; M₂)`, `δ(u|_S ∪ y) = (−1)^q u ∪ δy` in `Ȟⁿ⁺¹(X, S; M₃)`. -/
theorem closedConnecting_restriction_cup {B : Set X} {p q n : ℕ} (h : q + p = n)
    (h' : q + (p + 1) = n + 1) (u : cohomology PUnit.{1} X B M₁ q)
    (y : cohomology PUnit.{1} ↥S ∅ M₂ p) :
    (closedConnecting S M₃ n hS).hom (cup μ (empty_subset (∅ ∪ ∅)) h
        ((cohomologyMap (G := PUnit.{1}) .rel M₁ q continuous_subtype_val (fun _ _ => rfl)
          (empty_subset (Subtype.val ⁻¹' B))).hom u) y) =
      ((-1 : ℤ) ^ q) • cup μ (subset_union_right (s := B)) h' u
        ((closedConnecting S M₂ p hS).hom y) := by
  obtain ⟨x, rfl⟩ : ∃ x, (cohomologyInIsoOfClosed S M₂ p hS).hom.hom x = y :=
    ⟨_, cohomologyInIsoOfClosed_inv_hom_apply S hS y⟩
  rw [← cohomologyInIsoOfClosed_hom_cupInLeft,
    closedConnecting, closedConnecting, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, cohomologyInIsoOfClosed_hom_inv_apply,
    cohomologyInIsoOfClosed_hom_inv_apply,
    cohomologyInConnecting_cupInLeft μ _ _ _ _ h h']

omit [T2Space X] in
/-- **The restriction to a subspace commutes with the products**: `(u ∪ v)|_S = u|_S ∪ v|_S` for
`u ∈ Ȟᵖ(X; M₁)` and `v ∈ Ȟ^q(X; M₂)`. -/
theorem cohomologyRestriction_cup {p q n : ℕ} (h : p + q = n)
    (u : cohomology PUnit.{1} X ∅ M₁ p) (v : cohomology PUnit.{1} X ∅ M₂ q) :
    (cohomologyRestriction S M₃ n).hom (cup μ (empty_subset (∅ ∪ ∅)) h u v) =
      cup μ (empty_subset (∅ ∪ ∅)) h ((cohomologyRestriction S M₁ p).hom u)
        ((cohomologyRestriction S M₂ q).hom v) :=
  cohomologyMap_cup continuous_subtype_val (fun _ _ => rfl) μ _ _ (empty_subset _)
    (empty_subset _) (empty_subset _) h u v

end ClosedPair

end TopComb.Cech
