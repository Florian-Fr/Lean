module

public import TopComb.Cech.Cohomology
public import TopComb.Cech.ExactColimit
public import TopComb.Smith.TripleContiguity

@[expose] public section

/-!
# Exact sequences of Čech triples and pairs

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 139, and the remark on
p. 143 that the direct limit functor is exact. For a `G`-space `X` and subsets `B ⊆ A ⊆ X`, the
Čech group `Ȟⁿ_X(A, B; M)` is the colimit, over the `G`-coverings `𝒰` of `X`, of the cohomology
`Hⁿ(K(𝒰|A), K(𝒰|B); M)` of the pair of subcomplexes of the nerve, computed from the chains
`C(K(𝒰|A), K(𝒰|B))` of `C(K(𝒰), K(𝒰|B))` on the faces of `K(𝒰|A)` (`Smith.tripleChainComplex`).
For closed `A ⊇ B` of a paracompact space this is the book's `Ȟ(A, B)` (p. 139); the comparison
with the Čech groups of the subspace `A` is not made here.

* `Cech.GCovering.IsProjectionAlong.tripleCohomologyMap`: the map of a projection along `f`; it
  does not depend on the projection (`…_eq`, by the contiguity of projections) and is
  functorial.
* `Cech.cohomologyInDiagram`, `Cech.cohomologyIn G X hBA M n k`: the diagram and its colimit
  `Ȟⁿ_X(A, B; M)` (with `K̄` for `k = full`).
* `Cech.cohomologyMapOfSubset`, `Cech.cohomologyToIn`, `Cech.cohomologyInConnecting`: the maps
  `j^* : Ȟⁿ(X, A) → Ȟⁿ(X, B)`, `i^* : Ȟⁿ(X, B) → Ȟⁿ_X(A, B)` and
  `δ : Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A)`, the colimits of the maps of the sequences of the triples
  `(K(𝒰), K(𝒰|A), K(𝒰|B))`, which are natural in `𝒰`.
* `Cech.exact_cohomologyMapOfSubset_cohomologyToIn`, `Cech.exact_cohomologyToIn_connecting`,
  `Cech.exact_connecting_cohomologyMapOfSubset`: **the exact sequence of the triple**
  `⋯ → Ȟⁿ(X, A) → Ȟⁿ(X, B) → Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A) → ⋯`; for `B = ∅` the exact sequence of
  the pair `(X, A)` (`Cech.exact_pair₁`, `Cech.exact_pair₂`, `Cech.exact_pair₃`).
* `Cech.isIso_cohomologyToIn_univ`: `Ȟⁿ(X, B) ≅ Ȟⁿ_X(X, B)`.
* `Cech.cohomologyInMap`: the map `f^* : Ȟⁿ_Y(A', B') → Ȟⁿ_X(A, B)` of an equivariant map with
  `f(A) ⊆ A'`, `f(B) ⊆ B'`, built on the pullbacks `f⁻¹𝒰` (p. 141), functorial
  (`Cech.cohomologyInMap_id`, `Cech.cohomologyInMap_comp`); `j^*`, `i^*` and `δ` commute with the
  maps `f^*` (`Cech.cohomologyMap_comp_cohomologyMapOfSubset`,
  `Cech.cohomologyMap_comp_cohomologyToIn`, `Cech.cohomologyInMap_comp_cohomologyInConnecting`).
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

namespace GCovering

section Triple

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

/-- **The cohomology of the pair `(K(𝒰|A), K(𝒰|B))`** for `B ⊆ A`: `Hⁿ(C(K(𝒰|A), K(𝒰|B)); M)`
(with `K̄` for `k = full`). -/
abbrev tripleCohomology (𝒰 : GCovering G X) (k : NerveKind) {A B : Set X} (hBA : B ⊆ A)
    (M : ModuleCat.{max u v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  ((Smith.tripleChainComplex 𝒰.nerve R (𝒰.subnerve_mono (k := k) hBA)).linearYonedaObj R
    M).homology n

end Triple

section Along

variable {G H K : Type*} [Group G] [Group H] [Group K] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H X] [MulAction G Y] [MulAction K Z]
  {f : X → Y} {𝒱 : GCovering H X} {𝒰 : GCovering G Y} {p q : 𝒱.Vertex → 𝒰.Vertex}
  {k : NerveKind} {A B : Set X} {A' B' : Set Y} {R : Type v} [CommRing R]

variable (k) in
/-- **The map of a projection along `f` on pairs of subcomplexes**: `p^* :
Hⁿ(K(𝒰|A'), K(𝒰|B'); M) → Hⁿ(K(𝒱|A), K(𝒱|B); M)` for `f(A) ⊆ A'` and `f(B) ⊆ B'`. -/
def IsProjectionAlong.tripleCohomologyMap (hp : IsProjectionAlong f 𝒱 𝒰 p) (hBA : B ⊆ A)
    (hBA' : B' ⊆ A') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (M : ModuleCat.{max u v} R)
    (n : ℕ) : 𝒰.tripleCohomology k hBA' M n ⟶ 𝒱.tripleCohomology k hBA M n :=
  Smith.cohomologyMap (Smith.tripleChainMap R (f := hp.simplicialMap)
    (fun _ hs => hp.image_mem_subnerve hB hs) (fun _ hs => hp.image_mem_subnerve hA hs)
    (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA')) M n

/-- **The map on pairs of subcomplexes does not depend on the projection**: two projections along
`f` are contiguous on `K(𝒱|A)` and on `K(𝒱|B)`. -/
theorem IsProjectionAlong.tripleCohomologyMap_eq (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (M : ModuleCat.{max u v} R) (n : ℕ) :
    hp.tripleCohomologyMap k hBA hBA' hA hB M n = hq.tripleCohomologyMap k hBA hBA' hA hB M n :=
  Smith.tripleCohomologyMap_eq_of_areContiguous (f := hq.simplicialMap) (g := hp.simplicialMap)
    (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA')
    (fun _ hs => hq.union_image_mem_subnerve hp hB hs)
    (fun _ hs => hq.union_image_mem_subnerve hp hA hs) (hq.areContiguous hp) M n

/-- **Functoriality** of the maps on pairs of subcomplexes. -/
theorem IsProjectionAlong.tripleCohomologyMap_comp {g : Y → Z} {𝒲 : GCovering K Z}
    {r : 𝒰.Vertex → 𝒲.Vertex} {A'' B'' : Set Z} (hr : IsProjectionAlong g 𝒰 𝒲 r)
    (hp : IsProjectionAlong f 𝒱 𝒰 p) (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hBA'' : B'' ⊆ A'')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ g ⁻¹' A'') (hB' : B' ⊆ g ⁻¹' B'')
    (hA'' : A ⊆ (g ∘ f) ⁻¹' A'') (hB'' : B ⊆ (g ∘ f) ⁻¹' B'') (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    (hr.comp hp).tripleCohomologyMap k hBA hBA'' hA'' hB'' M n =
      hr.tripleCohomologyMap k hBA' hBA'' hA' hB' M n ≫
        hp.tripleCohomologyMap k hBA hBA' hA hB M n := by
  have h := Smith.tripleChainMap_comp R (𝒱.subnerve_mono (k := k) hBA)
    (𝒰.subnerve_mono (k := k) hBA') (𝒲.subnerve_mono (k := k) hBA'') hp.simplicialMap
    (fun _ hs => hp.image_mem_subnerve hB hs) (fun _ hs => hp.image_mem_subnerve hA hs)
    hr.simplicialMap (fun _ hs => hr.image_mem_subnerve hB' hs)
    (fun _ hs => hr.image_mem_subnerve hA' hs)
    (fun s hs => by
      rw [SimplicialMap.coe_comp]
      exact (hr.comp hp).image_mem_subnerve (k := k) hB'' hs)
    (fun s hs => by
      rw [SimplicialMap.coe_comp]
      exact (hr.comp hp).image_mem_subnerve (k := k) hA'' hs)
  rw [IsProjectionAlong.tripleCohomologyMap, IsProjectionAlong.tripleCohomologyMap,
    IsProjectionAlong.tripleCohomologyMap, ← Smith.cohomologyMap_comp, ← h]
  congr 2
  exact hr.simplicialMap_comp hp

/-- The identity projection along the identity induces the identity. -/
theorem IsProjectionAlong.tripleCohomologyMap_id {𝒱 : GCovering H X}
    (hid : IsProjectionAlong id 𝒱 𝒱 id) (hBA : B ⊆ A) (hA : A ⊆ id ⁻¹' A)
    (hB : B ⊆ id ⁻¹' B) (M : ModuleCat.{max u v} R) (n : ℕ) :
    hid.tripleCohomologyMap k hBA hBA hA hB M n = 𝟙 _ := by
  exact (congrArg (fun φ => Smith.cohomologyMap φ M n)
    (Smith.tripleChainMap_id R _ hid.simplicialMap (fun _ => rfl) _ _)).trans
      (Smith.cohomologyMap_id M n)

end Along

section Projection

variable {G H K : Type*} [Group G] [Group H] [Group K] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [MulAction H X] [MulAction K X] {𝒱 : GCovering H X} {𝒰 : GCovering G X}
  {p q : 𝒱.Vertex → 𝒰.Vertex} {R : Type v} [CommRing R]
  (k : NerveKind) {A B : Set X} (hBA : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The map of a refinement projection on pairs of subcomplexes**: `p^* :
Hⁿ(K(𝒰|A), K(𝒰|B); M) → Hⁿ(K(𝒱|A), K(𝒱|B); M)`, the projection along the identity. -/
def IsProjection.tripleCohomologyMap (hp : IsProjection 𝒱 𝒰 p) :
    𝒰.tripleCohomology k hBA M n ⟶ 𝒱.tripleCohomology k hBA M n :=
  IsProjectionAlong.tripleCohomologyMap (f := id) k hp hBA hBA subset_rfl subset_rfl M n

/-- The map on pairs of subcomplexes does not depend on the refinement projection. -/
theorem IsProjection.tripleCohomologyMap_eq (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) :
    hp.tripleCohomologyMap k hBA M n = hq.tripleCohomologyMap k hBA M n :=
  IsProjectionAlong.tripleCohomologyMap_eq (f := id) hp hq _ _ _ _ M n

/-- Functoriality of the maps of refinement projections on pairs of subcomplexes. -/
theorem IsProjection.tripleCohomologyMap_comp {𝒲 : GCovering K X} {r : 𝒰.Vertex → 𝒲.Vertex}
    (hr : IsProjection 𝒰 𝒲 r) (hp : IsProjection 𝒱 𝒰 p) :
    (hr.comp hp).tripleCohomologyMap k hBA M n =
      hr.tripleCohomologyMap k hBA M n ≫ hp.tripleCohomologyMap k hBA M n :=
  IsProjectionAlong.tripleCohomologyMap_comp (f := id) (g := id) hr hp _ _ _ _ _ _ _ _ _ M n

/-- The identity projection induces the identity on pairs of subcomplexes. -/
theorem tripleCohomologyMap_isProjection_id (𝒱 : GCovering H X) :
    (isProjection_id 𝒱).tripleCohomologyMap k hBA M n = 𝟙 _ :=
  IsProjectionAlong.tripleCohomologyMap_id _ _ _ _ M n

end Projection

end GCovering

open GCovering

section Diagram

variable (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) {A B : Set X} (hBA : B ⊆ A) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The diagram of the cohomology of the pairs `(K(𝒰|A), K(𝒰|B))`** (Bredon, p. 139): over the
`G`-coverings of `X` ordered by refinement, `𝒰 ↦ Hⁿ(K(𝒰|A), K(𝒰|B); M)` (with `K̄` for
`k = full`), with the maps of the chosen equivariant refinement projections. -/
def cohomologyInDiagram : GCovering G X ⥤ ModuleCat.{max u v} R where
  obj 𝒰 := 𝒰.tripleCohomology k hBA M n
  map h := (leOfHom h).isProjection_projection.tripleCohomologyMap k hBA M n
  map_id 𝒰 := by
    rw [IsProjection.tripleCohomologyMap_eq _ _ _ _ _ (isProjection_id 𝒰)]
    exact tripleCohomologyMap_isProjection_id k hBA M n 𝒰
  map_comp h₁ h₂ := by
    rw [IsProjection.tripleCohomologyMap_eq _ _ _ _ _ ((leOfHom h₁).isProjection_projection.comp
      (leOfHom h₂).isProjection_projection)]
    exact IsProjection.tripleCohomologyMap_comp k hBA M n _ _

variable {G X k hBA M n}

/-- **The maps of the diagram are the maps of any refinement projection.** -/
theorem cohomologyInDiagram_map {𝒰 𝒱 : GCovering G X} (h : 𝒰 ⟶ 𝒱)
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p) :
    (cohomologyInDiagram G X k hBA M n).map h = hp.tripleCohomologyMap k hBA M n :=
  IsProjection.tripleCohomologyMap_eq _ _ _ _ _ hp

variable (G X k hBA M n)

/-- **Čech cohomology of a pair of subsets in `X`** (Bredon, p. 139): `Ȟⁿ_X(A, B; M)`, for
`B ⊆ A ⊆ X`, the colimit over the `G`-coverings `𝒰` of `X` of `Hⁿ(K(𝒰|A), K(𝒰|B); M)`; with
`k = full`, the colimit of `Hⁿ(K̄(𝒰|A), K̄(𝒰|B); M)`. -/
def cohomologyIn (k : NerveKind := .rel) : ModuleCat.{max u v} R :=
  colimit (cohomologyInDiagram G X k hBA M n)

variable {G X} in
/-- The map `Hⁿ(K(𝒰|A), K(𝒰|B); M) → Ȟⁿ_X(A, B; M)` from a `G`-covering. -/
def toCohomologyIn (𝒰 : GCovering G X) :
    𝒰.tripleCohomology k hBA M n ⟶ cohomologyIn G X hBA M n k :=
  colimit.ι (cohomologyInDiagram G X k hBA M n) 𝒰

variable {G X k hBA M n} in
/-- **The maps from the nerves are compatible with refinement projections**, for the pairs of
subcomplexes. -/
@[reassoc]
theorem GCovering.IsProjection.tripleCohomologyMap_comp_toCohomologyIn {𝒱 𝒰 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (h : 𝒱.Refines 𝒰) (hp : IsProjection 𝒱 𝒰 p) :
    hp.tripleCohomologyMap k hBA M n ≫ toCohomologyIn k hBA M n 𝒱 =
      toCohomologyIn k hBA M n 𝒰 := by
  rw [← cohomologyInDiagram_map (homOfLE h) hp]
  exact colimit.w _ _

end Diagram

section Maps

variable (G : Type*) {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) {A B : Set X} (hBA : B ⊆ A) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The maps `j^* : Hⁿ(K(𝒰), K(𝒰|A)) → Hⁿ(K(𝒰), K(𝒰|B))`, natural in `𝒰`. -/
def cohomologyDiagramMapOfSubset :
    cohomologyDiagram G X k A M n ⟶ cohomologyDiagram G X k B M n where
  app 𝒰 := Smith.cohomologyMap (Smith.tripleProjection R (𝒰.subnerve_mono (k := k) hBA)) M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    have hc := (Smith.tripleShortComplexMap R (f := hp.simplicialMap)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : B ⊆ B) hs)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : A ⊆ A) hs)
      (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA)).comm₂₃
    change Smith.cohomologyMap _ M n ≫ Smith.cohomologyMap _ M n =
      Smith.cohomologyMap _ M n ≫ Smith.cohomologyMap _ M n
    rw [← Smith.cohomologyMap_comp, ← Smith.cohomologyMap_comp]
    exact congrArg (fun φ => Smith.cohomologyMap φ M n) hc.symm

/-- The maps `i^* : Hⁿ(K(𝒰), K(𝒰|B)) → Hⁿ(K(𝒰|A), K(𝒰|B))`, natural in `𝒰`. -/
def cohomologyDiagramToIn :
    cohomologyDiagram G X k B M n ⟶ cohomologyInDiagram G X k hBA M n where
  app 𝒰 := Smith.cohomologyMap (Smith.tripleInclusion R (𝒰.subnerve_mono (k := k) hBA)) M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    have hc := (Smith.tripleShortComplexMap R (f := hp.simplicialMap)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : B ⊆ B) hs)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : A ⊆ A) hs)
      (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA)).comm₁₂
    change Smith.cohomologyMap _ M n ≫ Smith.cohomologyMap _ M n =
      Smith.cohomologyMap _ M n ≫ Smith.cohomologyMap _ M n
    rw [← Smith.cohomologyMap_comp, ← Smith.cohomologyMap_comp]
    exact congrArg (fun φ => Smith.cohomologyMap φ M n) hc.symm

/-- The connecting maps `δ : Hⁿ(K(𝒰|A), K(𝒰|B)) → Hⁿ⁺¹(K(𝒰), K(𝒰|A))`, natural in `𝒰`. -/
def cohomologyInDiagramConnecting :
    cohomologyInDiagram G X k hBA M n ⟶ cohomologyDiagram G X k A M (n + 1) where
  app 𝒰 := Smith.tripleCohomologyConnecting M (𝒰.subnerve_mono (k := k) hBA) n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    exact (Smith.tripleCohomologyConnecting_naturality M (f := hp.simplicialMap)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : B ⊆ B) hs)
      (fun _ hs => hp.image_mem_subnerve (k := k) (subset_rfl : A ⊆ A) hs)
      (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA) n).symm

/-- **The map `j^* : Ȟⁿ(X, A; M) → Ȟⁿ(X, B; M)`** for `B ⊆ A`. -/
def cohomologyMapOfSubset : cohomology G X A M n k ⟶ cohomology G X B M n k :=
  colimMap (cohomologyDiagramMapOfSubset G k hBA M n)

/-- **The map `i^* : Ȟⁿ(X, B; M) → Ȟⁿ_X(A, B; M)`** for `B ⊆ A`. -/
def cohomologyToIn : cohomology G X B M n k ⟶ cohomologyIn G X hBA M n k :=
  colimMap (cohomologyDiagramToIn G k hBA M n)

/-- **The connecting map `δ : Ȟⁿ_X(A, B; M) → Ȟⁿ⁺¹(X, A; M)`** for `B ⊆ A`. -/
def cohomologyInConnecting : cohomologyIn G X hBA M n k ⟶ cohomology G X A M (n + 1) k :=
  colimMap (cohomologyInDiagramConnecting G k hBA M n)

variable {G} in
/-- `j^*` on the cohomology of the nerve of `𝒰`. -/
@[reassoc (attr := simp)]
theorem toCohomology_cohomologyMapOfSubset (𝒰 : GCovering G X) :
    toCohomology k A M n 𝒰 ≫ cohomologyMapOfSubset G k hBA M n =
      Smith.cohomologyMap (Smith.tripleProjection R (𝒰.subnerve_mono (k := k) hBA)) M n ≫
        toCohomology k B M n 𝒰 :=
  ι_colimMap _ _

variable {G} in
/-- `i^*` on the cohomology of the nerve of `𝒰`. -/
@[reassoc (attr := simp)]
theorem toCohomology_cohomologyToIn (𝒰 : GCovering G X) :
    toCohomology k B M n 𝒰 ≫ cohomologyToIn G k hBA M n =
      Smith.cohomologyMap (Smith.tripleInclusion R (𝒰.subnerve_mono (k := k) hBA)) M n ≫
        toCohomologyIn k hBA M n 𝒰 :=
  ι_colimMap _ _

variable {G} in
/-- `δ` on the cohomology of the nerve of `𝒰`. -/
@[reassoc (attr := simp)]
theorem toCohomologyIn_cohomologyInConnecting (𝒰 : GCovering G X) :
    toCohomologyIn k hBA M n 𝒰 ≫ cohomologyInConnecting G k hBA M n =
      Smith.tripleCohomologyConnecting M (𝒰.subnerve_mono (k := k) hBA) n ≫
        toCohomology k A M (n + 1) 𝒰 :=
  ι_colimMap _ _

/-- **The exact sequence of the triple `(X, A, B)`, exactness at `Ȟⁿ(X, B)`** (Bredon, p. 139
and p. 143): `Ȟⁿ(X, A) → Ȟⁿ(X, B) → Ȟⁿ_X(A, B)` is exact. -/
theorem exact_cohomologyMapOfSubset_cohomologyToIn :
    Function.Exact (cohomologyMapOfSubset G k hBA M n).hom (cohomologyToIn G k hBA M n).hom :=
  exact_colimMap (cohomologyDiagramMapOfSubset G k hBA M n) (cohomologyDiagramToIn G k hBA M n)
    fun 𝒰 => Smith.exact_tripleCohomology₂ M (𝒰.subnerve_mono hBA) n

/-- **The exact sequence of the triple `(X, A, B)`, exactness at `Ȟⁿ_X(A, B)`**:
`Ȟⁿ(X, B) → Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A)` is exact. -/
theorem exact_cohomologyToIn_connecting :
    Function.Exact (cohomologyToIn G k hBA M n).hom (cohomologyInConnecting G k hBA M n).hom :=
  exact_colimMap (cohomologyDiagramToIn G k hBA M n) (cohomologyInDiagramConnecting G k hBA M n)
    fun 𝒰 => Smith.exact_tripleCohomology₃ M (𝒰.subnerve_mono hBA) n

/-- **The exact sequence of the triple `(X, A, B)`, exactness at `Ȟⁿ⁺¹(X, A)`**:
`Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A) → Ȟⁿ⁺¹(X, B)` is exact. -/
theorem exact_connecting_cohomologyMapOfSubset :
    Function.Exact (cohomologyInConnecting G k hBA M n).hom
      (cohomologyMapOfSubset G k hBA M (n + 1)).hom :=
  exact_colimMap (cohomologyInDiagramConnecting G k hBA M n)
    (cohomologyDiagramMapOfSubset G k hBA M (n + 1)) fun 𝒰 =>
      Smith.exact_tripleCohomology₁ M (𝒰.subnerve_mono hBA) n

variable (A)

/-- **The exact sequence of the pair `(X, A)`, exactness at `Ȟⁿ(X)`**: `Ȟⁿ(X, A) → Ȟⁿ(X) →
Ȟⁿ_X(A)` is exact, with `Ȟⁿ(X) = Ȟⁿ(X, ∅)` and `Ȟⁿ_X(A) = Ȟⁿ_X(A, ∅)`. -/
theorem exact_pair₁ :
    Function.Exact (cohomologyMapOfSubset G k (empty_subset A) M n).hom
      (cohomologyToIn G k (empty_subset A) M n).hom :=
  exact_cohomologyMapOfSubset_cohomologyToIn G k _ M n

/-- **The exact sequence of the pair `(X, A)`, exactness at `Ȟⁿ_X(A)`**: `Ȟⁿ(X) → Ȟⁿ_X(A) →
Ȟⁿ⁺¹(X, A)` is exact. -/
theorem exact_pair₂ :
    Function.Exact (cohomologyToIn G k (empty_subset A) M n).hom
      (cohomologyInConnecting G k (empty_subset A) M n).hom :=
  exact_cohomologyToIn_connecting G k _ M n

/-- **The exact sequence of the pair `(X, A)`, exactness at `Ȟⁿ⁺¹(X, A)`**: `Ȟⁿ_X(A) →
Ȟⁿ⁺¹(X, A) → Ȟⁿ⁺¹(X)` is exact. -/
theorem exact_pair₃ :
    Function.Exact (cohomologyInConnecting G k (empty_subset A) M n).hom
      (cohomologyMapOfSubset G k (empty_subset A) M (n + 1)).hom :=
  exact_connecting_cohomologyMapOfSubset G k _ M n

variable {A}

variable {G} in
/-- Every face of the nerve lies in `K(𝒰|X)` and in `K̄(𝒰|X)`. -/
theorem GCovering.mem_subnerve_univ (𝒰 : GCovering G X) {s : Finset 𝒰.Vertex}
    (hs : s ∈ 𝒰.nerve) : s ∈ 𝒰.subnerve k univ := by
  cases k with
  | rel => exact ⟨hs.1, by rw [inter_univ]; exact hs.2⟩
  | full => exact ⟨hs, fun V _ => show (V.val ∩ univ).Nonempty by
      rw [inter_univ]; exact V.nonempty⟩

/-- **`Ȟⁿ(X, B) ≅ Ȟⁿ_X(X, B)`**: for `A = X` the map `i^*` is an isomorphism, already on each
nerve. -/
theorem isIso_cohomologyToIn_univ (B : Set X) :
    IsIso (cohomologyToIn G k (subset_univ B) M n) := by
  have : ∀ 𝒰 : GCovering G X, IsIso ((cohomologyDiagramToIn G k (subset_univ B) M n).app 𝒰) :=
    fun 𝒰 => (Smith.cohomologyIsoOfIso M (Smith.tripleTopIso R (𝒰.subnerve_mono (k := k)
      (subset_univ B)) fun _ hs => 𝒰.mem_subnerve_univ k hs).symm n).isIso_hom
  have := NatIso.isIso_of_isIso_app (cohomologyDiagramToIn G k (subset_univ B) M n)
  exact inferInstanceAs (IsIso (colimMap _))

end Maps

section Naturality

variable {G : Type*} [Group G] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {k : NerveKind}
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ} {f : X → Y}

/-- **Projections along `f` agree in the colimit**, for the pairs of subcomplexes. -/
theorem GCovering.IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq
    {hBA : B ⊆ A} {hBA' : B' ⊆ A'} {𝒰 : GCovering G Y} {𝒱 𝒱' : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} {p' : 𝒱'.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hp' : IsProjectionAlong f 𝒱' 𝒰 p') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    hp.tripleCohomologyMap k hBA hBA' hA hB M n ≫ toCohomologyIn k hBA M n 𝒱 =
      hp'.tripleCohomologyMap k hBA hBA' hA hB M n ≫ toCohomologyIn k hBA M n 𝒱' := by
  have h₁ := (inf_refines_left 𝒱 𝒱').isProjection_projection
  have h₂ := (inf_refines_right 𝒱 𝒱').isProjection_projection
  rw [← IsProjection.tripleCohomologyMap_comp_toCohomologyIn (inf_refines_left 𝒱 𝒱') h₁,
    ← IsProjection.tripleCohomologyMap_comp_toCohomologyIn (inf_refines_right 𝒱 𝒱') h₂,
    ← Category.assoc, ← Category.assoc, IsProjection.tripleCohomologyMap,
    IsProjection.tripleCohomologyMap,
    ← IsProjectionAlong.tripleCohomologyMap_comp (f := id) hp h₁ _ _ _ _ _ _ _ hA hB,
    ← IsProjectionAlong.tripleCohomologyMap_comp (f := id) hp' h₂ _ _ _ _ _ _ _ hA hB]
  exact congrArg (· ≫ _) (IsProjectionAlong.tripleCohomologyMap_eq (f := f)
    (hp.comp_isProjection h₁) (hp'.comp_isProjection h₂) _ _ hA hB M n)

variable (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) {hBA : B ⊆ A}
  {hBA' : B' ⊆ A'}

variable (k M n hBA hBA') in
/-- **The map of an equivariant map of triples** (Bredon, p. 141): for an equivariant map `f` with
`f(A) ⊆ A'` and `f(B) ⊆ B'`, the map `f^* : Ȟⁿ_Y(A', B'; M) → Ȟⁿ_X(A, B; M)`, induced on the
nerves by the projections `f⁻¹𝒰 → 𝒰` along `f`. -/
def cohomologyInMap (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    cohomologyIn G Y hBA' M n k ⟶ cohomologyIn G X hBA M n k :=
  colimit.desc (cohomologyInDiagram G Y k hBA' M n)
    { pt := cohomologyIn G X hBA M n k
      ι :=
        { app 𝒰 := (isProjectionAlong_comapProjection hf hfe 𝒰).tripleCohomologyMap k hBA hBA'
            hA hB M n ≫ toCohomologyIn k hBA M n (𝒰.comap f hf hfe)
          naturality {𝒰 𝒰'} h := by
            have hr := (leOfHom h : 𝒰'.Refines 𝒰).isProjection_projection
            have key : hr.tripleCohomologyMap k hBA' M n ≫
                (isProjectionAlong_comapProjection hf hfe 𝒰').tripleCohomologyMap k hBA hBA' hA hB
                  M n ≫ toCohomologyIn k hBA M n (𝒰'.comap f hf hfe) =
                (isProjectionAlong_comapProjection hf hfe 𝒰).tripleCohomologyMap k hBA hBA' hA hB
                  M n ≫ toCohomologyIn k hBA M n (𝒰.comap f hf hfe) := by
              rw [← Category.assoc, IsProjection.tripleCohomologyMap,
                ← IsProjectionAlong.tripleCohomologyMap_comp (g := id) (f := f) hr _ _ _ _ _ _ _
                  _ hA hB]
              exact IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq
                (hr.comp_isProjectionAlong (isProjectionAlong_comapProjection hf hfe 𝒰'))
                (isProjectionAlong_comapProjection hf hfe 𝒰) hA hB
            exact (congrArg (· ≫ _) (cohomologyInDiagram_map h hr)).trans
              (key.trans (Category.comp_id _).symm) } }

/-- **The map of `f` on the cohomology of the nerves**, for the pairs of subcomplexes: for any
covering `𝒱` of `X` with a projection `p` along `f` to a covering `𝒰` of `Y`, `f^*` on the image
of `Hⁿ(K(𝒰|A'), K(𝒰|B'))` is `p^*` followed by the map of `𝒱`. -/
@[reassoc]
theorem toCohomologyIn_comp_cohomologyInMap {𝒰 : GCovering G Y} {𝒱 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') :
    toCohomologyIn k hBA' M n 𝒰 ≫ cohomologyInMap k M n hf hfe hBA hBA' hA hB =
      hp.tripleCohomologyMap k hBA hBA' hA hB M n ≫ toCohomologyIn k hBA M n 𝒱 :=
  (colimit.ι_desc _ _).trans (IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq
    (isProjectionAlong_comapProjection hf hfe 𝒰) hp hA hB)

/-- **Functoriality: the identity** induces the identity. -/
theorem cohomologyInMap_id (hid : Continuous (id : X → X))
    (hide : ∀ (g : G) x, (id : X → X) (g • x) = g • id x) (hA : A ⊆ id ⁻¹' A)
    (hB : B ⊆ id ⁻¹' B) : cohomologyInMap k M n hid hide hBA hBA hA hB = 𝟙 _ := by
  refine colimit.hom_ext fun 𝒰 => ?_
  change toCohomologyIn k hBA M n 𝒰 ≫ _ = toCohomologyIn k hBA M n 𝒰 ≫ _
  rw [toCohomologyIn_comp_cohomologyInMap hid hide (isProjection_id 𝒰), Category.comp_id]
  exact (congrArg (· ≫ _) (IsProjectionAlong.tripleCohomologyMap_id (k := k)
    (isProjection_id 𝒰) hBA hA hB M n)).trans (Category.id_comp _)

/-- **Functoriality: composites** (Bredon, p. 141): `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem cohomologyInMap_comp {g : Y → Z} (hg : Continuous g)
    (hge : ∀ (c : G) y, g (c • y) = c • g y) (hgf : Continuous (g ∘ f))
    (hgfe : ∀ (c : G) x, (g ∘ f) (c • x) = c • (g ∘ f) x) (hBA'' : B'' ⊆ A'')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ g ⁻¹' A'') (hB' : B' ⊆ g ⁻¹' B'')
    (hA'' : A ⊆ (g ∘ f) ⁻¹' A'') (hB'' : B ⊆ (g ∘ f) ⁻¹' B'') :
    cohomologyInMap k M n hgf hgfe hBA hBA'' hA'' hB'' =
      cohomologyInMap k M n hg hge hBA' hBA'' hA' hB' ≫
        cohomologyInMap k M n hf hfe hBA hBA' hA hB := by
  refine colimit.hom_ext fun 𝒲 => ?_
  have hq := isProjectionAlong_comapProjection hg hge 𝒲
  have hp := isProjectionAlong_comapProjection hf hfe (𝒲.comap g hg hge)
  change toCohomologyIn k hBA'' M n 𝒲 ≫ _ = toCohomologyIn k hBA'' M n 𝒲 ≫ _
  rw [toCohomologyIn_comp_cohomologyInMap_assoc hg hge hq,
    toCohomologyIn_comp_cohomologyInMap hf hfe hp,
    toCohomologyIn_comp_cohomologyInMap hgf hgfe (hq.comp hp), ← Category.assoc,
    IsProjectionAlong.tripleCohomologyMap_comp hq hp]

/-- **Naturality of `j^*`** in equivariant maps: `f^* j^* = j^* f^*` from `Ȟⁿ(Y, A')` to
`Ȟⁿ(X, B)`. -/
theorem cohomologyMap_comp_cohomologyMapOfSubset (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    cohomologyMap k M n hf hfe hA ≫ cohomologyMapOfSubset G k hBA M n =
      cohomologyMapOfSubset G k hBA' M n ≫ cohomologyMap k M n hf hfe hB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc hf hfe hp, toCohomology_cohomologyMapOfSubset,
    toCohomology_cohomologyMapOfSubset_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Smith.cohomologyMap_comm (Smith.tripleShortComplexMap R
    (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve (k := k) hB hs)
    (fun _ hs => hp.image_mem_subnerve (k := k) hA hs) (subnerve_mono hBA)
    (subnerve_mono hBA')).comm₂₃.symm M n)

/-- **Naturality of `i^*`** in equivariant maps: `f^* i^* = i^* f^*` from `Ȟⁿ(Y, B')` to
`Ȟⁿ_X(A, B)`. -/
theorem cohomologyMap_comp_cohomologyToIn (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    cohomologyMap k M n hf hfe hB ≫ cohomologyToIn G k hBA M n =
      cohomologyToIn G k hBA' M n ≫ cohomologyInMap k M n hf hfe hBA hBA' hA hB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc hf hfe hp, toCohomology_cohomologyToIn,
    toCohomology_cohomologyToIn_assoc, toCohomologyIn_comp_cohomologyInMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Smith.cohomologyMap_comm (Smith.tripleShortComplexMap R
    (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve (k := k) hB hs)
    (fun _ hs => hp.image_mem_subnerve (k := k) hA hs) (subnerve_mono hBA)
    (subnerve_mono hBA')).comm₁₂.symm M n)

/-- **Naturality of `δ`** in equivariant maps: `f^* δ = δ f^*` from `Ȟⁿ_Y(A', B')` to
`Ȟⁿ⁺¹(X, A)`. -/
theorem cohomologyInMap_comp_cohomologyInConnecting (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    cohomologyInMap k M n hf hfe hBA hBA' hA hB ≫ cohomologyInConnecting G k hBA M n =
      cohomologyInConnecting G k hBA' M n ≫ cohomologyMap k M (n + 1) hf hfe hA := by
  refine colimit.hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  change toCohomologyIn k hBA' M n 𝒰 ≫ _ = toCohomologyIn k hBA' M n 𝒰 ≫ _
  rw [toCohomologyIn_comp_cohomologyInMap_assoc hf hfe hp,
    toCohomologyIn_cohomologyInConnecting, toCohomologyIn_cohomologyInConnecting_assoc,
    toCohomology_comp_cohomologyMap hf hfe hp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Smith.tripleCohomologyConnecting_naturality M
    (f := hp.simplicialMap) (fun _ hs => hp.image_mem_subnerve (k := k) hB hs)
    (fun _ hs => hp.image_mem_subnerve (k := k) hA hs) (subnerve_mono hBA)
    (subnerve_mono hBA') n).symm

end Naturality

end TopComb.Cech
