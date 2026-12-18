module

public import TopComb.Cech.Pullback
public import TopComb.Cech.Regular
public import TopComb.Cech.StarRegular
public import TopComb.Smith.ContiguitySmith
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Order.Interval.Set.Final

@[expose] public section

/-!
# Čech cohomology of `G`-pairs

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 136, and Section III.7,
pp. 141–142. For a `G`-space `X`, a subset `A ⊆ X` and a module `M`, the Čech cohomology
`Ȟⁿ(X, A; M)` is the colimit, over the `G`-coverings `𝒰` of `X` ordered by refinement, of the
simplicial cohomology `Hⁿ(K(𝒰), K(𝒰|A); M)` of the nerves. The transition maps are induced by
refinement projections and do not depend on the projection, since any two projections are
contiguous (Bredon, p. 136; the remark on p. 126). For the trivial group, `G`-coverings are the
open coverings, and the colimit is the Čech cohomology of the pair `(X, A)` of p. 136.

* `Cech.NerveKind`, `Cech.GCovering.subnerve`: the two subcomplexes of the nerve attached to `A`,
  `K(𝒰|A)` (`rel`) and the full subcomplex `K̄(𝒰|A)` (`full`), p. 136.
* `Cech.GCovering.IsProjectionAlong.cohomologyMap`: the map `Hⁿ(K(𝒰), K(𝒰|B)) →
  Hⁿ(K(𝒱), K(𝒱|A))` of a projection along `f : X → Y` from a covering `𝒱` of `X` to a covering
  `𝒰` of `Y` with `f(A) ⊆ B`; it does not depend on the projection
  (`Cech.GCovering.IsProjectionAlong.cohomologyMap_eq`), and it is functorial. Refinement
  projections are the projections along the identity.
* `Cech.cohomologyDiagram G X k A M n`: the diagram `𝒰 ↦ Hⁿ(K(𝒰), K(𝒰|A); M)` (or with
  `K̄(𝒰|A)`) over the filtered preorder of `G`-coverings, with maps along chosen equivariant
  refinement projections (`Cech.GCovering.Refines.projection`).
* `Cech.cohomology G X A M n`: its colimit, the Čech cohomology `Ȟⁿ(X, A; M)` built on
  `K(𝒰|A)`; `Cech.cohomology G X A M n .full` is the one built on `K̄(𝒰|A)`.
  `Cech.toCohomology 𝒰` is the map from the cohomology of the nerve of `𝒰`.
* `Cech.cohomologyIsoOfIsCofinal`: the colimit over a cofinal set of `G`-coverings is the same
  (p. 136); with Theorem III.6.1, regular `G`-coverings, and for finitistic `X` regular
  finite-dimensional `G`-coverings, may be used (p. 141, `Cech.isCofinal_isRegular`,
  `Cech.isCofinal_isRegular_dimLE`).
* `Cech.cohomologyIsoCovering`: for a paracompact Hausdorff `G`-space, `G` finite, the colimit
  over the `G`-coverings is the colimit over all open coverings, by Theorem III.6.1; the nerve of
  a `G`-covering and that of its underlying open covering have the same cohomology
  (`Cech.cohomologyIsoToCovering`).
* `Cech.cohomologyMap f hf hfe hAB`: the map `Ȟⁿ(Y, B) → Ȟⁿ(X, A)` of an equivariant map of
  pairs `f : (X, A) → (Y, B)`, built on the pullbacks `f⁻¹𝒰` (p. 141); it is functorial
  (`Cech.cohomologyMap_id`, `Cech.cohomologyMap_comp`).
* `Cech.smithCohomology G X hA k p g i M n`: the Smith special Čech cohomology `Ȟⁿ_ρ(X, A; M)`,
  `ρ = τ^i`, `τ = 1 − g`, of (7.3), p. 142, for an invariant set `A`: the colimit of the Smith
  special cohomology of the nerves over the `G`-coverings, with maps along chosen equivariant
  refinement projections, independent of the choice
  (`Cech.GCovering.IsProjectionAlong.smithCohomologyMap_eq`, by the remark on p. 126);
  cofinal systems (`Cech.smithCohomologyIsoOfIsCofinal`) and naturality in equivariant maps
  (`Cech.smithCohomologyMap`, `Cech.smithCohomologyMap_id`, `Cech.smithCohomologyMap_comp`).

The space is `X : Type u` and the coefficients are `M : ModuleCat.{max u v} R`, the universe of
the cochains of the nerves (for the Smith groups, `M : ModuleCat.{u} (ZMod p)`). The pair
`(X, A)` is arbitrary in the definitions; the book restricts to paracompact `X` and closed `A`
(p. 136).
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u v

/-- **The two subcomplexes of the nerve attached to a subset `A`** (Bredon, p. 136): `rel` for
`K(𝒰|A)`, the faces whose intersection meets `A`, and `full` for the full subcomplex `K̄(𝒰|A)`
on the vertices meeting `A`. -/
inductive NerveKind
  /-- The subcomplex `K(𝒰|A)`. -/
  | rel
  /-- The full subcomplex `K̄(𝒰|A)`. -/
  | full

section General

variable {R : Type v} [CommRing R]

/-- **Cohomology maps of composites**: `g^* ≫ f^* = h^*` for simplicial maps of pairs `f`, `g`
and `h = g ∘ f`. -/
theorem cohomologyMap_relChainComplexMap_comp {κ₁ κ₂ κ₃ : Type u} [LinearOrder κ₁]
    [LinearOrder κ₂] [LinearOrder κ₃] {K₁ : AbstractSimplicialComplex κ₁}
    {L₁ : PreAbstractSimplicialComplex κ₁} {K₂ : AbstractSimplicialComplex κ₂}
    {L₂ : PreAbstractSimplicialComplex κ₂} {K₃ : AbstractSimplicialComplex κ₃}
    {L₃ : PreAbstractSimplicialComplex κ₃}
    (f : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image f ∈ L₂)
    (g : SimplicialMap K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (hg : ∀ ⦃s : Finset κ₂⦄, s ∈ L₂ → s.image g ∈ L₃)
    (h : SimplicialMap K₁.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (hh : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image h ∈ L₃) (hgf : ∀ v, h v = g (f v))
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R g hg) M n ≫
        Smith.cohomologyMap (Smith.relChainComplexMap R f hf) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R h hh) M n := by
  obtain rfl : h = g.comp f :=
    DFunLike.ext _ _ fun v => (hgf v).trans (SimplicialMap.comp_apply g f v).symm
  rw [← Smith.cohomologyMap_comp, ← Smith.relChainComplexMap_comp]

/-- **The identity induces the identity** on cohomology. -/
theorem cohomologyMap_relChainComplexMap_id {κ : Type u} [LinearOrder κ]
    {K : AbstractSimplicialComplex κ} {L : PreAbstractSimplicialComplex κ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset κ⦄, s ∈ L → s.image f ∈ L) (hfid : ∀ v, f v = v)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R f hf) M n = 𝟙 _ := by
  rw [Smith.relChainComplexMap_id R f hfid hf, Smith.cohomologyMap_id]

end General

namespace GCovering

section Subnerve

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- **The subcomplex of the nerve attached to `A`**: `K(𝒰|A)` for `k = rel` and `K̄(𝒰|A)` for
`k = full` (Bredon, p. 136). -/
def subnerve (𝒰 : GCovering G X) (k : NerveKind) (A : Set X) :
    PreAbstractSimplicialComplex 𝒰.Vertex :=
  match k with
  | .rel => 𝒰.nerveRel A
  | .full => 𝒰.nerveFull A

/-- `k = rel` gives `K(𝒰|A)`. -/
@[simp]
theorem subnerve_rel (𝒰 : GCovering G X) (A : Set X) : 𝒰.subnerve .rel A = 𝒰.nerveRel A :=
  rfl

/-- `k = full` gives `K̄(𝒰|A)`. -/
@[simp]
theorem subnerve_full (𝒰 : GCovering G X) (A : Set X) : 𝒰.subnerve .full A = 𝒰.nerveFull A :=
  rfl

end Subnerve

section Along

variable {G H K : Type*} [Group G] [Group H] [Group K] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H X] [MulAction G Y] [MulAction K Z]
  {f : X → Y} {𝒱 : GCovering H X} {𝒰 : GCovering G Y} {p q : 𝒱.Vertex → 𝒰.Vertex}
  {k : NerveKind} {A : Set X} {B : Set Y}

/-- Projections along `f` and along `g` compose to a projection along `g ∘ f`. -/
theorem IsProjectionAlong.comp {g : Y → Z} {𝒲 : GCovering K Z} {r : 𝒰.Vertex → 𝒲.Vertex}
    (hr : IsProjectionAlong g 𝒰 𝒲 r) (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    IsProjectionAlong (g ∘ f) 𝒱 𝒲 (r ∘ p) :=
  fun V => (hp V).trans (preimage_mono (hr (p V)))

/-- `K(𝒱|A) ⊆ K(𝒱|A')` and `K̄(𝒱|A) ⊆ K̄(𝒱|A')` for `A ⊆ A'`. -/
theorem subnerve_mono {A' : Set X} (h : A ⊆ A') : 𝒱.subnerve k A ≤ 𝒱.subnerve k A' := by
  intro s hs
  cases k with
  | rel => exact ⟨hs.1, hs.2.mono (inter_subset_inter_right _ h)⟩
  | full => exact ⟨hs.1, fun _ hV => (hs.2 hV).mono (inter_subset_inter_right _ h)⟩

/-- **Contiguity of projections along `f`** on `K(𝒱|A) → K(𝒰|B)` and `K̄(𝒱|A) → K̄(𝒰|B)` for
`f(A) ⊆ B`. -/
theorem IsProjectionAlong.union_image_mem_subnerve (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) (hAB : A ⊆ f ⁻¹' B) {s : Finset 𝒱.Vertex}
    (hs : s ∈ 𝒱.subnerve k A) : s.image p ∪ s.image q ∈ 𝒰.subnerve k B := by
  have hs' := subnerve_mono hAB hs
  cases k with
  | rel => exact hp.union_image_mem_nerveRel hq hs'
  | full => exact hp.union_image_mem_nerveFull hq hs'

/-- A projection along `f` sends `K(𝒱|A)` into `K(𝒰|B)` and `K̄(𝒱|A)` into `K̄(𝒰|B)` for
`f(A) ⊆ B`. -/
theorem IsProjectionAlong.image_mem_subnerve (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hAB : A ⊆ f ⁻¹' B) {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.subnerve k A) :
    s.image p ∈ 𝒰.subnerve k B := by
  have h := hp.union_image_mem_subnerve hp hAB hs
  rwa [Finset.union_self] at h

variable {R : Type v} [CommRing R]

variable (k) in
/-- **The cohomology map of a projection along `f`**: `p^* : Hⁿ(K(𝒰), K(𝒰|B); M) →
Hⁿ(K(𝒱), K(𝒱|A); M)` (or with `K̄`), for a projection `p` along `f` with `f(A) ⊆ B`. -/
def IsProjectionAlong.cohomologyMap (hp : IsProjectionAlong f 𝒱 𝒰 p) (hAB : A ⊆ f ⁻¹' B)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve k B) R M n ⟶
      Smith.relCohomology 𝒱.nerve (𝒱.subnerve k A) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R hp.simplicialMap
    fun _ hs => hp.image_mem_subnerve hAB hs) M n

/-- **The cohomology map does not depend on the projection** (Bredon, p. 136): any two
projections along `f` are contiguous on the pairs, so they induce the same map. -/
theorem IsProjectionAlong.cohomologyMap_eq (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) (hAB : A ⊆ f ⁻¹' B) (M : ModuleCat.{max u v} R)
    (n : ℕ) : hp.cohomologyMap k hAB M n = hq.cohomologyMap k hAB M n :=
  Smith.cohomologyMap_eq_of_areContiguous (f := hq.simplicialMap) (g := hp.simplicialMap)
    (L := 𝒱.subnerve k A) (L' := 𝒰.subnerve k B)
    (fun _ hs => hq.union_image_mem_subnerve hp hAB hs) (hq.areContiguous hp) M n

/-- The simplicial map of a composite of projections along `f` and `g`. -/
theorem IsProjectionAlong.simplicialMap_comp {g : Y → Z} {𝒲 : GCovering K Z}
    {r : 𝒰.Vertex → 𝒲.Vertex} (hr : IsProjectionAlong g 𝒰 𝒲 r)
    (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    (hr.comp hp).simplicialMap = hr.simplicialMap.comp hp.simplicialMap :=
  DFunLike.ext _ _ fun V => (SimplicialMap.comp_apply hr.simplicialMap hp.simplicialMap V).symm

/-- **Functoriality**: the cohomology map of a composite of projections along `f` and `g` is the
composite of the cohomology maps. -/
theorem IsProjectionAlong.cohomologyMap_comp {g : Y → Z} {𝒲 : GCovering K Z}
    {r : 𝒰.Vertex → 𝒲.Vertex} {C : Set Z} (hr : IsProjectionAlong g 𝒰 𝒲 r)
    (hp : IsProjectionAlong f 𝒱 𝒰 p) (hBC : B ⊆ g ⁻¹' C) (hAB : A ⊆ f ⁻¹' B)
    (hAC : A ⊆ (g ∘ f) ⁻¹' C) (M : ModuleCat.{max u v} R) (n : ℕ) :
    (hr.comp hp).cohomologyMap k hAC M n =
      hr.cohomologyMap k hBC M n ≫ hp.cohomologyMap k hAB M n := by
  have h := Smith.relChainComplexMap_comp R hp.simplicialMap
    (fun _ hs => hp.image_mem_subnerve hAB hs) hr.simplicialMap
    (fun _ hs => hr.image_mem_subnerve hBC hs)
    (fun s hs => by
      rw [SimplicialMap.coe_comp]
      exact (hr.comp hp).image_mem_subnerve (k := k) hAC hs)
  rw [IsProjectionAlong.cohomologyMap, IsProjectionAlong.cohomologyMap,
    IsProjectionAlong.cohomologyMap, ← Smith.cohomologyMap_comp, ← h]
  congr 2
  exact hr.simplicialMap_comp hp

/-- The identity projection along the identity induces the identity. -/
theorem IsProjectionAlong.cohomologyMap_id {𝒱 : GCovering H X}
    (hid : IsProjectionAlong id 𝒱 𝒱 id) (hA : A ⊆ id ⁻¹' A) (M : ModuleCat.{max u v} R)
    (n : ℕ) : hid.cohomologyMap k hA M n = 𝟙 _ := by
  have h := Smith.relChainComplexMap_id R hid.simplicialMap (L₁ := 𝒱.subnerve k A)
    (fun _ => rfl) (fun _ hs => hid.image_mem_subnerve hA hs)
  exact (congrArg (fun φ => Smith.cohomologyMap φ M n) h).trans (Smith.cohomologyMap_id M n)

end Along

section Projection

variable {G H K : Type*} [Group G] [Group H] [Group K] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [MulAction H X] [MulAction K X] {𝒱 : GCovering H X} {𝒰 : GCovering G X}
  {p q : 𝒱.Vertex → 𝒰.Vertex} {R : Type v} [CommRing R]

variable (k : NerveKind) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The cohomology map of a refinement projection** (Bredon, p. 136): `p^* : Hⁿ(K(𝒰),
K(𝒰|A); M) → Hⁿ(K(𝒱), K(𝒱|A); M)` (or with `K̄`), the projection along the identity. -/
def IsProjection.cohomologyMap (hp : IsProjection 𝒱 𝒰 p) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n ⟶
      Smith.relCohomology 𝒱.nerve (𝒱.subnerve k A) R M n :=
  IsProjectionAlong.cohomologyMap (f := id) k hp (subset_rfl : A ⊆ A) M n

/-- **The cohomology map does not depend on the refinement projection** (Bredon, p. 136). -/
theorem IsProjection.cohomologyMap_eq (hp : IsProjection 𝒱 𝒰 p) (hq : IsProjection 𝒱 𝒰 q) :
    hp.cohomologyMap k A M n = hq.cohomologyMap k A M n :=
  IsProjectionAlong.cohomologyMap_eq (f := id) hp hq _ M n

/-- Functoriality of the cohomology maps of refinement projections. -/
theorem IsProjection.cohomologyMap_comp {𝒲 : GCovering K X} {r : 𝒰.Vertex → 𝒲.Vertex}
    (hr : IsProjection 𝒰 𝒲 r) (hp : IsProjection 𝒱 𝒰 p) :
    (hr.comp hp).cohomologyMap k A M n = hr.cohomologyMap k A M n ≫ hp.cohomologyMap k A M n :=
  IsProjectionAlong.cohomologyMap_comp (f := id) (g := id) hr hp subset_rfl subset_rfl
    subset_rfl M n

/-- The identity projection induces the identity. -/
theorem cohomologyMap_isProjection_id (𝒱 : GCovering H X) :
    (isProjection_id 𝒱).cohomologyMap k A M n = 𝟙 _ :=
  IsProjectionAlong.cohomologyMap_id _ _ M n

end Projection

section Choice

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {𝒱 𝒰 : GCovering G X}

/-- **The chosen equivariant refinement projection** of a refinement of `G`-coverings (Bredon,
p. 135), `Cech.GCovering.Refines.exists_equivariant`. -/
def Refines.projection (h : 𝒱.Refines 𝒰) : 𝒱.Vertex → 𝒰.Vertex :=
  Classical.choose h.exists_equivariant

/-- The chosen refinement projection is a refinement projection. -/
theorem Refines.isProjection_projection (h : 𝒱.Refines 𝒰) : IsProjection 𝒱 𝒰 h.projection :=
  (Classical.choose_spec h.exists_equivariant).1

/-- The chosen refinement projection is equivariant. -/
theorem Refines.projection_smul (h : 𝒱.Refines 𝒰) (g : G) (V : 𝒱.Vertex) :
    h.projection (g • V) = g • h.projection V :=
  (Classical.choose_spec h.exists_equivariant).2 g V

end Choice

end GCovering

open GCovering

section Diagram

variable (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) (A : Set X) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The diagram of the cohomology of the nerves** (Bredon, p. 136): over the `G`-coverings of
`X` ordered by refinement, `𝒰 ↦ Hⁿ(K(𝒰), K(𝒰|A); M)` (`k = rel`) or `Hⁿ(K(𝒰), K̄(𝒰|A); M)`
(`k = full`), with the maps of the chosen equivariant refinement projections. -/
def cohomologyDiagram : GCovering G X ⥤ ModuleCat.{max u v} R where
  obj 𝒰 := Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n
  map h := (leOfHom h).isProjection_projection.cohomologyMap k A M n
  map_id 𝒰 := by
    rw [IsProjection.cohomologyMap_eq _ _ _ _ _ (isProjection_id 𝒰)]
    exact cohomologyMap_isProjection_id k A M n 𝒰
  map_comp h₁ h₂ := by
    rw [IsProjection.cohomologyMap_eq _ _ _ _ _ ((leOfHom h₁).isProjection_projection.comp
      (leOfHom h₂).isProjection_projection)]
    exact IsProjection.cohomologyMap_comp k A M n _ _

variable {G X k A M n}

/-- The value of the diagram at `𝒰` is `Hⁿ(K(𝒰), K(𝒰|A); M)` (or with `K̄`). -/
@[simp]
theorem cohomologyDiagram_obj (𝒰 : GCovering G X) :
    (cohomologyDiagram G X k A M n).obj 𝒰 = Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n :=
  rfl

/-- **The maps of the diagram are the maps of any refinement projection** (Bredon, p. 136). -/
theorem cohomologyDiagram_map {𝒰 𝒱 : GCovering G X} (h : 𝒰 ⟶ 𝒱) {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsProjection 𝒱 𝒰 p) :
    (cohomologyDiagram G X k A M n).map h = hp.cohomologyMap k A M n :=
  IsProjection.cohomologyMap_eq _ _ _ _ _ hp

end Diagram

section Colimit

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

variable (G X) in
/-- **Čech cohomology of a `G`-pair** (Bredon, p. 136 and (7.3), p. 142): `Ȟⁿ(X, A; M)`, the
colimit over the `G`-coverings `𝒰` of `X` of `Hⁿ(K(𝒰), K(𝒰|A); M)`; with `k = full`, the colimit
of `Hⁿ(K(𝒰), K̄(𝒰|A); M)`. For `G` trivial (`Cech.Covering X = GCovering PUnit X`) this is the
Čech cohomology of the pair `(X, A)`. -/
def cohomology (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) (k : NerveKind := .rel) :
    ModuleCat.{max u v} R :=
  colimit (cohomologyDiagram G X k A M n)

variable {k : NerveKind} {A : Set X} {M : ModuleCat.{max u v} R} {n : ℕ}

variable (k A M n) in
/-- The map `Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` from the cohomology of the nerve of a
`G`-covering. -/
def toCohomology (𝒰 : GCovering G X) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n ⟶ cohomology G X A M n k :=
  colimit.ι (cohomologyDiagram G X k A M n) 𝒰

/-- **The maps from the nerves are compatible with refinement projections**: for a refinement
`𝒱` of `𝒰` and any refinement projection `p`, `p^*` followed by the map of `𝒱` is the map of
`𝒰`. -/
@[reassoc]
theorem GCovering.IsProjection.cohomologyMap_comp_toCohomology {𝒱 𝒰 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (h : 𝒱.Refines 𝒰) (hp : IsProjection 𝒱 𝒰 p) :
    hp.cohomologyMap k A M n ≫ toCohomology k A M n 𝒱 = toCohomology k A M n 𝒰 := by
  rw [← cohomologyDiagram_map (homOfLE h) hp]
  exact colimit.w _ _

/-- Two maps out of `Ȟⁿ(X, A; M)` agree if they agree on the cohomology of every nerve. -/
theorem cohomology_hom_ext {N : ModuleCat.{max u v} R} {φ ψ : cohomology G X A M n k ⟶ N}
    (h : ∀ 𝒰, toCohomology k A M n 𝒰 ≫ φ = toCohomology k A M n 𝒰 ≫ ψ) : φ = ψ :=
  colimit.hom_ext h

end Colimit

section Cofinal

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

/-- The inclusion of a cofinal set of `G`-coverings is a final functor. -/
theorem final_of_isCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    (Subtype.mono_coe (· ∈ S)).functor.Final := by
  have : IsDirectedOrder S := ⟨fun a b => by
    obtain ⟨c, hac, hbc⟩ := (GCovering.isDirectedOrder (G := G) (X := X)).directed a.1 b.1
    obtain ⟨d, hd, hcd⟩ := hS c
    exact ⟨⟨d, hd⟩, hac.trans hcd, hbc.trans hcd⟩⟩
  rw [Monotone.final_functor_iff]
  intro 𝒰
  obtain ⟨𝒱, h𝒱, h⟩ := hS 𝒰
  exact ⟨⟨𝒱, h𝒱⟩, h⟩

variable (k : NerveKind) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Cofinal systems of coverings** (Bredon, p. 136): the colimit of the cohomology of the
nerves over a cofinal set `S` of `G`-coverings is `Ȟⁿ(X, A; M)`. -/
def cohomologyIsoOfIsCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ cohomologyDiagram G X k A M n) ≅
      cohomology G X A M n k :=
  haveI := final_of_isCofinal hS
  Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.cohomologyIsoOfIsCofinal` is compatible with the maps from the
nerves. -/
@[reassoc (attr := simp)]
theorem ι_cohomologyIsoOfIsCofinal_hom {S : Set (GCovering G X)} (hS : IsCofinal S) (𝒰 : S) :
    colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ cohomologyDiagram G X k A M n) 𝒰 ≫
      (cohomologyIsoOfIsCofinal k A M n hS).hom = toCohomology k A M n 𝒰.1 := by
  have := final_of_isCofinal hS
  exact colimit.ι_pre _ _ _

/-- **Regular `G`-coverings are cofinal** (Theorem III.6.1, Bredon, p. 135, for a paracompact
Hausdorff `G`-space and `G` finite), so they may be used in the limit (p. 141). -/
theorem isCofinal_isRegular [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] : IsCofinal {𝒰 : GCovering G X | 𝒰.IsRegular} := fun 𝒰 => by
  obtain ⟨𝒱, hreg, -, href, -⟩ :=
    exists_regular_refinement (G := G) (ofSets 𝒰.sets 𝒰.isOpen 𝒰.sUnion_eq)
  exact ⟨𝒱, hreg, href⟩

/-- **Regular finite-dimensional `G`-coverings are cofinal** for a finitistic paracompact
Hausdorff `G`-space and `G` finite (Theorem III.6.1, Bredon, p. 135), so they may be used in the
limit (p. 141). -/
theorem isCofinal_isRegular_dimLE [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hX : Finitistic X) :
    IsCofinal {𝒰 : GCovering G X | 𝒰.IsRegular ∧ ∃ d : ℕ, 𝒰.DimLE d} := fun 𝒰 => by
  obtain ⟨𝒱, hreg, -, href, hdim⟩ :=
    exists_regular_refinement_of_finitistic (G := G) hX (ofSets 𝒰.sets 𝒰.isOpen 𝒰.sUnion_eq)
  exact ⟨𝒱, ⟨hreg, hdim⟩, href⟩

end Cofinal

section Regular

variable (G : Type*) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- **The inclusion of the regular `G`-coverings** into all `G`-coverings (Theorem III.6.1:
they are cofinal for a paracompact Hausdorff `G`-space, `G` finite). -/
abbrev regularFunctor : {𝒰 : GCovering G X | 𝒰.IsRegular} ⥤ GCovering G X :=
  (Subtype.mono_coe (· ∈ {𝒰 : GCovering G X | 𝒰.IsRegular})).functor

variable [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- The regular `G`-coverings are directed: they are cofinal among the `G`-coverings. -/
instance isDirectedOrder_regular : IsDirectedOrder {𝒰 : GCovering G X | 𝒰.IsRegular} :=
  ⟨fun a b => by
    obtain ⟨c, hac, hbc⟩ := (GCovering.isDirectedOrder (G := G) (X := X)).directed a.1 b.1
    obtain ⟨d, hd, hcd⟩ := (isCofinal_isRegular (G := G) (X := X)) c
    exact ⟨⟨d, hd⟩, hac.trans hcd, hbc.trans hcd⟩⟩

instance nonempty_regular : Nonempty {𝒰 : GCovering G X | 𝒰.IsRegular} := by
  obtain ⟨𝒱, h𝒱, -⟩ := (isCofinal_isRegular (G := G) (X := X)) (Classical.arbitrary _)
  exact ⟨⟨𝒱, h𝒱⟩⟩

instance isFiltered_regular : IsFiltered {𝒰 : GCovering G X | 𝒰.IsRegular} :=
  isFiltered_of_directed_le_nonempty _

end Regular

section Comparison

/-! ### `G`-coverings and open coverings -/

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- A `G`-covering and its underlying open covering have the same members. -/
@[simp]
theorem toCovering_sets (𝒰 : GCovering G X) : 𝒰.toCovering.sets = 𝒰.sets :=
  rfl

/-- Passing to the underlying open coverings is monotone. -/
theorem toCovering_mono : Monotone (toCovering : GCovering G X → Covering X) :=
  fun _ _ h => h

/-- The vertices of `K(𝒰)` are the vertices of the nerve of the underlying open covering. -/
def toCoveringVertex (𝒰 : GCovering G X) (V : 𝒰.Vertex) : 𝒰.toCovering.Vertex :=
  ⟨V.val, V.mem, V.nonempty⟩

/-- The vertices of the nerve of the underlying open covering are the vertices of `K(𝒰)`. -/
def ofToCoveringVertex (𝒰 : GCovering G X) (V : 𝒰.toCovering.Vertex) : 𝒰.Vertex :=
  ⟨V.val, V.mem, V.nonempty⟩

/-- The vertex map `K(𝒰) → K(𝒰 as an open covering)` is a refinement projection. -/
theorem isProjection_toCoveringVertex (𝒰 : GCovering G X) :
    IsProjection 𝒰 𝒰.toCovering 𝒰.toCoveringVertex :=
  fun _ => subset_rfl

/-- The vertex map `K(𝒰 as an open covering) → K(𝒰)` is a refinement projection. -/
theorem isProjection_ofToCoveringVertex (𝒰 : GCovering G X) :
    IsProjection 𝒰.toCovering 𝒰 𝒰.ofToCoveringVertex :=
  fun _ => subset_rfl

end GCovering

open GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) (A : Set X) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G X) in
/-- Passing to the underlying open coverings, as a functor. -/
def toCoveringFunctor : GCovering G X ⥤ Covering X :=
  (toCovering_mono (G := G) (X := X)).functor

/-- **The nerve of a `G`-covering and of its underlying open covering** have the same
cohomology: the two vertex maps are refinement projections, inverse to each other. -/
def cohomologyIsoToCovering (𝒰 : GCovering G X) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n ≅
      Smith.relCohomology 𝒰.toCovering.nerve (𝒰.toCovering.subnerve k A) R M n where
  hom := 𝒰.isProjection_ofToCoveringVertex.cohomologyMap k A M n
  inv := 𝒰.isProjection_toCoveringVertex.cohomologyMap k A M n
  hom_inv_id := by
    rw [← IsProjection.cohomologyMap_comp, IsProjection.cohomologyMap_eq _ _ _ _ _
      (isProjection_id 𝒰), cohomologyMap_isProjection_id]
  inv_hom_id := by
    rw [← IsProjection.cohomologyMap_comp, IsProjection.cohomologyMap_eq _ _ _ _ _
      (isProjection_id 𝒰.toCovering), cohomologyMap_isProjection_id]

variable (G X) in
/-- **The diagram over `G`-coverings is the diagram over open coverings**, restricted along
`Cech.toCoveringFunctor`. -/
def cohomologyDiagramIsoToCovering :
    cohomologyDiagram G X k A M n ≅ toCoveringFunctor G X ⋙ cohomologyDiagram PUnit.{1} X k A M n :=
  NatIso.ofComponents (fun 𝒰 => cohomologyIsoToCovering k A M n 𝒰) fun {𝒰 𝒱} h => by
    have hp := (leOfHom h : 𝒱.Refines 𝒰).isProjection_projection
    have hq := (toCovering_mono (leOfHom h) :
      𝒱.toCovering.Refines 𝒰.toCovering).isProjection_projection
    change hp.cohomologyMap k A M n ≫ 𝒱.isProjection_ofToCoveringVertex.cohomologyMap k A M n =
      𝒰.isProjection_ofToCoveringVertex.cohomologyMap k A M n ≫ hq.cohomologyMap k A M n
    rw [← IsProjection.cohomologyMap_comp, ← IsProjection.cohomologyMap_comp]
    exact IsProjection.cohomologyMap_eq _ _ _ _ _ _

/-- **`G`-coverings are cofinal among open coverings** (Theorem III.6.1, Bredon, p. 135, for a
paracompact Hausdorff `G`-space and `G` finite). -/
theorem final_toCoveringFunctor [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] : (toCoveringFunctor G X).Final := by
  rw [toCoveringFunctor, Monotone.final_functor_iff]
  intro 𝒰
  obtain ⟨𝒱, -, -, href, -⟩ := exists_regular_refinement (G := G) 𝒰
  exact ⟨𝒱, href⟩

/-- **Čech cohomology over `G`-coverings is Čech cohomology** (Bredon, pp. 136–142): for a
paracompact Hausdorff `G`-space `X` and `G` finite, the colimit over the `G`-coverings is the
colimit over all open coverings. -/
def cohomologyIsoCovering [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] : cohomology G X A M n k ≅ cohomology PUnit.{1} X A M n k :=
  haveI := final_toCoveringFunctor (G := G) (X := X)
  HasColimit.isoOfNatIso (cohomologyDiagramIsoToCovering G X k A M n) ≪≫
    Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.cohomologyIsoCovering` on the cohomology of the nerves. -/
@[reassoc]
theorem toCohomology_cohomologyIsoCovering_hom [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] (𝒰 : GCovering G X) :
    toCohomology k A M n 𝒰 ≫ (cohomologyIsoCovering (G := G) k A M n).hom =
      𝒰.isProjection_ofToCoveringVertex.cohomologyMap k A M n ≫
        toCohomology k A M n 𝒰.toCovering := by
  have := final_toCoveringFunctor (G := G) (X := X)
  change colimit.ι (cohomologyDiagram G X k A M n) 𝒰 ≫
      (HasColimit.isoOfNatIso (cohomologyDiagramIsoToCovering G X k A M n)).hom ≫
        (Functor.Final.colimitIso _ _).hom = _
  rw [HasColimit.ι_isoOfNatIso_hom_assoc, Functor.Final.ι_colimitIso_hom]
  rfl

end Comparison

section Naturality

variable {G : Type*} [Group G] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {k : NerveKind}
  {A : Set X} {B : Set Y} {C : Set Z} {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {n : ℕ} {f : X → Y}

/-- **Projections along `f` agree in the colimit**: for coverings `𝒱, 𝒱'` of `X` with
projections `p, p'` along `f` to a covering `𝒰` of `Y`, the maps `p^*` and `p'^*` followed by
the maps to `Ȟⁿ(X, A; M)` agree. -/
theorem GCovering.IsProjectionAlong.cohomologyMap_comp_toCohomology_eq {𝒰 : GCovering G Y}
    {𝒱 𝒱' : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex} {p' : 𝒱'.Vertex → 𝒰.Vertex}
    (hp : IsProjectionAlong f 𝒱 𝒰 p) (hp' : IsProjectionAlong f 𝒱' 𝒰 p')
    (hAB : A ⊆ f ⁻¹' B) :
    hp.cohomologyMap k hAB M n ≫ toCohomology k A M n 𝒱 =
      hp'.cohomologyMap k hAB M n ≫ toCohomology k A M n 𝒱' := by
  have h₁ := (inf_refines_left 𝒱 𝒱').isProjection_projection
  have h₂ := (inf_refines_right 𝒱 𝒱').isProjection_projection
  rw [← IsProjection.cohomologyMap_comp_toCohomology (inf_refines_left 𝒱 𝒱') h₁,
    ← IsProjection.cohomologyMap_comp_toCohomology (inf_refines_right 𝒱 𝒱') h₂,
    ← Category.assoc, ← Category.assoc]
  congr 1
  have e₁ := IsProjectionAlong.cohomologyMap_comp (k := k) (M := M) (n := n) (f := id) hp h₁
    hAB subset_rfl hAB
  have e₂ := IsProjectionAlong.cohomologyMap_comp (k := k) (M := M) (n := n) (f := id) hp' h₂
    hAB subset_rfl hAB
  rw [IsProjection.cohomologyMap, IsProjection.cohomologyMap, ← e₁, ← e₂]
  exact IsProjectionAlong.cohomologyMap_eq (f := f) (hp.comp_isProjection h₁)
    (hp'.comp_isProjection h₂) hAB M n

variable (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- **The chosen projection `f⁻¹𝒰 → 𝒰` along `f`**, equivariant
(`Cech.GCovering.exists_equivariant_isProjectionAlong_comap`). -/
def GCovering.comapProjection (𝒰 : GCovering G Y) : (𝒰.comap f hf hfe).Vertex → 𝒰.Vertex :=
  Classical.choose (exists_equivariant_isProjectionAlong_comap (𝒰 := 𝒰) (hf := hf) (hfe := hfe))

/-- The chosen projection `f⁻¹𝒰 → 𝒰` is a projection along `f`. -/
theorem GCovering.isProjectionAlong_comapProjection (𝒰 : GCovering G Y) :
    IsProjectionAlong f (𝒰.comap f hf hfe) 𝒰 (comapProjection hf hfe 𝒰) :=
  (Classical.choose_spec
    (exists_equivariant_isProjectionAlong_comap (𝒰 := 𝒰) (hf := hf) (hfe := hfe))).1

/-- The chosen projection `f⁻¹𝒰 → 𝒰` is equivariant. -/
theorem GCovering.comapProjection_smul (𝒰 : GCovering G Y) (c : G)
    (W : (𝒰.comap f hf hfe).Vertex) :
    comapProjection hf hfe 𝒰 (c • W) = c • comapProjection hf hfe 𝒰 W :=
  (Classical.choose_spec
    (exists_equivariant_isProjectionAlong_comap (𝒰 := 𝒰) (hf := hf) (hfe := hfe))).2 c W

variable (k M n) in
/-- **The map of an equivariant map of pairs** (Bredon, p. 141): for an equivariant map
`f : (X, A) → (Y, B)`, the map `f^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)`, induced on the cohomology of
the nerves by the projections `f⁻¹𝒰 → 𝒰` along `f`. -/
def cohomologyMap (hAB : A ⊆ f ⁻¹' B) : cohomology G Y B M n k ⟶ cohomology G X A M n k :=
  colimit.desc (cohomologyDiagram G Y k B M n)
    { pt := cohomology G X A M n k
      ι :=
        { app 𝒰 := (isProjectionAlong_comapProjection hf hfe 𝒰).cohomologyMap k hAB M n ≫
            toCohomology k A M n (𝒰.comap f hf hfe)
          naturality {𝒰 𝒰'} h := by
            have hr := (leOfHom h : 𝒰'.Refines 𝒰).isProjection_projection
            have key : hr.cohomologyMap k B M n ≫
                (isProjectionAlong_comapProjection hf hfe 𝒰').cohomologyMap k hAB M n ≫
                  toCohomology k A M n (𝒰'.comap f hf hfe) =
                (isProjectionAlong_comapProjection hf hfe 𝒰).cohomologyMap k hAB M n ≫
                  toCohomology k A M n (𝒰.comap f hf hfe) := by
              rw [← Category.assoc, IsProjection.cohomologyMap,
                ← IsProjectionAlong.cohomologyMap_comp (g := id) (f := f) hr _ subset_rfl hAB hAB]
              exact IsProjectionAlong.cohomologyMap_comp_toCohomology_eq
                (hr.comp_isProjectionAlong (isProjectionAlong_comapProjection hf hfe 𝒰'))
                (isProjectionAlong_comapProjection hf hfe 𝒰) hAB
            exact (congrArg (· ≫ _) (cohomologyDiagram_map h hr)).trans
              (key.trans (Category.comp_id _).symm) } }

/-- **The map of `f` on the cohomology of the nerves**: for any covering `𝒱` of `X` with a
projection `p` along `f` to a covering `𝒰` of `Y`, `f^*` on the image of the cohomology of the
nerve of `𝒰` is `p^*` followed by the map of `𝒱`. -/
@[reassoc]
theorem toCohomology_comp_cohomologyMap {𝒰 : GCovering G Y} {𝒱 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p) (hAB : A ⊆ f ⁻¹' B) :
    toCohomology k B M n 𝒰 ≫ cohomologyMap k M n hf hfe hAB =
      hp.cohomologyMap k hAB M n ≫ toCohomology k A M n 𝒱 :=
  (colimit.ι_desc _ _).trans (IsProjectionAlong.cohomologyMap_comp_toCohomology_eq
    (isProjectionAlong_comapProjection hf hfe 𝒰) hp hAB)

/-- **Functoriality: the identity** induces the identity. -/
theorem cohomologyMap_id (hid : Continuous (id : X → X))
    (hide : ∀ (g : G) x, (id : X → X) (g • x) = g • id x) (hA : A ⊆ id ⁻¹' A) :
    cohomologyMap k M n hid hide hA = 𝟙 _ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_comp_cohomologyMap hid hide (isProjection_id 𝒰) hA, Category.comp_id]
  exact (congrArg (· ≫ _) (IsProjectionAlong.cohomologyMap_id _ hA M n)).trans
    (Category.id_comp _)

/-- **Functoriality: composites** (Bredon, p. 141): `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem cohomologyMap_comp {g : Y → Z} (hg : Continuous g)
    (hge : ∀ (c : G) y, g (c • y) = c • g y) (hgf : Continuous (g ∘ f))
    (hgfe : ∀ (c : G) x, (g ∘ f) (c • x) = c • (g ∘ f) x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g ⁻¹' C) (hAC : A ⊆ (g ∘ f) ⁻¹' C) :
    cohomologyMap k M n hgf hgfe hAC =
      cohomologyMap k M n hg hge hBC ≫ cohomologyMap k M n hf hfe hAB := by
  refine cohomology_hom_ext fun 𝒲 => ?_
  have hq := isProjectionAlong_comapProjection hg hge 𝒲
  have hp := isProjectionAlong_comapProjection hf hfe (𝒲.comap g hg hge)
  rw [toCohomology_comp_cohomologyMap_assoc hg hge hq, toCohomology_comp_cohomologyMap hf hfe hp,
    toCohomology_comp_cohomologyMap hgf hgfe (hq.comp hp), ← Category.assoc,
    IsProjectionAlong.cohomologyMap_comp hq hp hBC hAB hAC]

end Naturality

section Smith

namespace GCovering

variable {G H K : Type*} [Group G] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {f : X → Y}
  {𝒱 : GCovering G X} {𝒰 : GCovering G Y} {π π' : 𝒱.Vertex → 𝒰.Vertex} {k : NerveKind}
  {A : Set X} {B : Set Y}

/-- The orbit-compatible vertex order of a `G`-covering makes every element of `G` increasing
on every face of the nerve (by condition (A′), p. 134). -/
theorem smulStrictMonoOnFaces_nerve (𝒰 : GCovering G X) : Smith.SmulStrictMonoOnFaces 𝒰.nerve G :=
  Smith.smulStrictMonoOnFaces_of_isOrbitOrder 𝒰.conditionA'_nerve

/-- `K(𝒰|A)` and `K̄(𝒰|A)` are invariant for an invariant set `A`. -/
theorem isInvariant_subnerve (𝒰 : GCovering G X) (k : NerveKind) (hA : ∀ g : G, g • A ⊆ A) :
    Smith.IsInvariant (𝒰.subnerve k A) G := by
  cases k
  exacts [isInvariant_nerveRel hA, isInvariant_nerveFull hA]

variable (p : ℕ) (g : G) (i : ℕ) (M : ModuleCat.{u} (ZMod p)) (n : ℕ)

/-- **The Smith special cohomology of the nerve** `Hⁿ_ρ(K(𝒰), K(𝒰|A); M)` (or with `K̄`) for
`ρ = τ^i`, `τ = 1 − g` and an invariant set `A` (Bredon, p. 142). -/
abbrev smithCohomology (𝒰 : GCovering G X) (k : NerveKind) (hA : ∀ g : G, g • A ⊆ A) :
    ModuleCat.{u} (ZMod p) :=
  haveI := 𝒰.isInvariant_subnerve k hA
  Smith.smithCohomology 𝒰.nerve (𝒰.subnerve k A) p g i M n

variable (k) in
/-- **The map of an equivariant projection along `f` on Smith special cohomology**: `π^* :
Hⁿ_ρ(K(𝒰), K(𝒰|B); M) → Hⁿ_ρ(K(𝒱), K(𝒱|A); M)` (or with `K̄`) for an equivariant projection
`π` along an equivariant `f` with `f(A) ⊆ B`, `A` and `B` invariant (Bredon, p. 142). -/
def IsProjectionAlong.smithCohomologyMap (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) (hAB : A ⊆ f ⁻¹' B) (hA : ∀ g : G, g • A ⊆ A)
    (hB : ∀ g : G, g • B ⊆ B) :
    𝒰.smithCohomology p g i M n k hB ⟶ 𝒱.smithCohomology p g i M n k hA :=
  haveI := 𝒰.isInvariant_subnerve k hB
  haveI := 𝒱.isInvariant_subnerve k hA
  Smith.cohomologyMap (Smith.smithChainMap (φ := MonoidHom.id G) (f := hπ.simplicialMap)
    (fun _ hs => hπ.image_mem_subnerve hAB hs) hπe g i) M n

/-- **The map on Smith special cohomology does not depend on the equivariant projection**
(Bredon, p. 142): two equivariant projections along `f` are contiguous and equivariant, hence
induce equivariantly chain-homotopic maps (the remark on p. 126). -/
theorem IsProjectionAlong.smithCohomologyMap_eq (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) (hπ' : IsProjectionAlong f 𝒱 𝒰 π')
    (hπe' : ∀ (h : G) V, π' (h • V) = h • π' V) (hAB : A ⊆ f ⁻¹' B) (hA : ∀ g : G, g • A ⊆ A)
    (hB : ∀ g : G, g • B ⊆ B) :
    hπ.smithCohomologyMap k p g i M n hπe hAB hA hB =
      hπ'.smithCohomologyMap k p g i M n hπe' hAB hA hB := by
  have := 𝒰.isInvariant_subnerve k hB
  have := 𝒱.isInvariant_subnerve k hA
  exact Smith.smithCohomologyMap_eq_of_areContiguous (φ := MonoidHom.id G)
    (f := hπ'.simplicialMap) (g := hπ.simplicialMap) 𝒱.smulStrictMonoOnFaces_nerve hπe' hπe
    (hπ'.areContiguous hπ) (fun _ hs => hπ'.union_image_mem_subnerve hπ hAB hs) g i M n

/-- Composites of equivariant projections are equivariant. -/
theorem comp_equivariant {𝒲 : GCovering G Z} {ρ : 𝒰.Vertex → 𝒲.Vertex}
    (hρe : ∀ (h : G) U, ρ (h • U) = h • ρ U) (hπe : ∀ (h : G) V, π (h • V) = h • π V)
    (h : G) (V : 𝒱.Vertex) : (ρ ∘ π) (h • V) = h • (ρ ∘ π) V := by
  simp only [Function.comp_apply, hπe, hρe]

/-- **Functoriality on Smith special cohomology**: the map of a composite of equivariant
projections along `f` and `g'` is the composite of the maps. -/
theorem IsProjectionAlong.smithCohomologyMap_comp {g' : Y → Z} {𝒲 : GCovering G Z}
    {ρ : 𝒰.Vertex → 𝒲.Vertex} {C : Set Z} (hρ : IsProjectionAlong g' 𝒰 𝒲 ρ)
    (hρe : ∀ (h : G) U, ρ (h • U) = h • ρ U) (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) (hBC : B ⊆ g' ⁻¹' C) (hAB : A ⊆ f ⁻¹' B)
    (hAC : A ⊆ (g' ∘ f) ⁻¹' C) (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)
    (hC : ∀ g : G, g • C ⊆ C) :
    (hρ.comp hπ).smithCohomologyMap k p g i M n (comp_equivariant hρe hπe) hAC hA hC =
      hρ.smithCohomologyMap k p g i M n hρe hBC hB hC ≫
        hπ.smithCohomologyMap k p g i M n hπe hAB hA hB := by
  have := 𝒲.isInvariant_subnerve k hC
  have := 𝒰.isInvariant_subnerve k hB
  have := 𝒱.isInvariant_subnerve k hA
  have hgf : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve k A →
      s.image (hρ.simplicialMap.comp hπ.simplicialMap) ∈ 𝒲.subnerve k C := fun s hs => by
    rw [SimplicialMap.coe_comp]
    exact (hρ.comp hπ).image_mem_subnerve (k := k) hAC hs
  rw [IsProjectionAlong.smithCohomologyMap, IsProjectionAlong.smithCohomologyMap,
    IsProjectionAlong.smithCohomologyMap, ← Smith.cohomologyMap_comp]
  congr 1
  ext m : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact LinearMap.congr_fun ((Smith.RelChain.map_congr (ZMod p) (hρ.simplicialMap_comp hπ)
    (fun _ hs => (hρ.comp hπ).image_mem_subnerve hAC hs) hgf m).trans
      (Smith.RelChain.map_comp (R := ZMod p) (n := m) hπ.simplicialMap
        (fun _ hs => hπ.image_mem_subnerve hAB hs) hρ.simplicialMap
        (fun _ hs => hρ.image_mem_subnerve hBC hs) hgf)) x.1

/-- The identity projection induces the identity on Smith special cohomology. -/
theorem IsProjectionAlong.smithCohomologyMap_id {𝒱 : GCovering G X}
    (hid : IsProjectionAlong id 𝒱 𝒱 id) (hide : ∀ (h : G) V, (id : 𝒱.Vertex → 𝒱.Vertex) (h • V) =
      h • id V) (hAA : A ⊆ id ⁻¹' A) (hA : ∀ g : G, g • A ⊆ A) :
    hid.smithCohomologyMap k p g i M n hide hAA hA hA = 𝟙 _ := by
  have := 𝒱.isInvariant_subnerve k hA
  have e : Smith.smithChainMap (p := p) (φ := MonoidHom.id G) (f := hid.simplicialMap)
      (fun _ hs => hid.image_mem_subnerve (k := k) hAA hs) hide g i = 𝟙 _ := by
    ext m : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact LinearMap.congr_fun ((Smith.RelChain.map_congr (ZMod p) (f := hid.simplicialMap)
      (f' := SimplicialMap.id _) (DFunLike.ext _ _ fun v => (SimplicialMap.id_apply v).symm)
      (fun _ hs => hid.image_mem_subnerve (k := k) hAA hs)
      (fun _ hs => by simpa using hs) m).trans (Smith.RelChain.map_id _)) x.1
  exact (congrArg (fun φ => Smith.cohomologyMap φ M n) e).trans (Smith.cohomologyMap_id M n)

end GCovering

open GCovering

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (k : NerveKind) (p : ℕ) (g : G) (i : ℕ)
  (M : ModuleCat.{u} (ZMod p)) (n : ℕ)

variable (G X) in
include hA in
/-- **The diagram of the Smith special cohomology of the nerves** (Bredon, p. 142): over the
`G`-coverings of `X` ordered by refinement, `𝒰 ↦ Hⁿ_ρ(K(𝒰), K(𝒰|A); M)` (or with `K̄`) for
`ρ = τ^i`, `τ = 1 − g` and an invariant set `A`, with the maps of the chosen equivariant
refinement projections. -/
def smithCohomologyDiagram : GCovering G X ⥤ ModuleCat.{u} (ZMod p) where
  obj 𝒰 := 𝒰.smithCohomology p g i M n k hA
  map h := IsProjectionAlong.smithCohomologyMap (f := id) k p g i M n
    (leOfHom h).isProjection_projection (leOfHom h).projection_smul subset_rfl hA hA
  map_id 𝒰 := (IsProjectionAlong.smithCohomologyMap_eq (f := id) (k := k) p g i M n
    (leOfHom (𝟙 𝒰)).isProjection_projection (leOfHom (𝟙 𝒰)).projection_smul
    (isProjection_id 𝒰) (fun _ _ => rfl) subset_rfl hA hA).trans
      (IsProjectionAlong.smithCohomologyMap_id (k := k) p g i M n _ _ _ hA)
  map_comp {𝒰 𝒱 𝒲} h₁ h₂ := by
    have hp₁ := (leOfHom h₁).isProjection_projection
    have hp₂ := (leOfHom h₂).isProjection_projection
    exact (IsProjectionAlong.smithCohomologyMap_eq (f := id) (k := k) p g i M n
      (leOfHom (h₁ ≫ h₂)).isProjection_projection (leOfHom (h₁ ≫ h₂)).projection_smul
      (hp₁.comp hp₂) (comp_equivariant (leOfHom h₁).projection_smul (leOfHom h₂).projection_smul)
      subset_rfl hA hA).trans
      (IsProjectionAlong.smithCohomologyMap_comp (f := id) (g' := id) (k := k) p g i M n hp₁
        (leOfHom h₁).projection_smul hp₂ (leOfHom h₂).projection_smul
        subset_rfl subset_rfl subset_rfl hA hA hA)

variable (G X) in
include hA in
/-- **Čech Smith special cohomology** `Ȟⁿ_ρ(X, A; M)` (Bredon, (7.3), p. 142): the colimit
over the `G`-coverings of `X` of `Hⁿ_ρ(K(𝒰), K(𝒰|A); M)` for `ρ = τ^i`, `τ = 1 − g`, `A`
invariant (`k = rel`; with `k = full`, of `Hⁿ_ρ(K(𝒰), K̄(𝒰|A); M)`). -/
def smithCohomology : ModuleCat.{u} (ZMod p) :=
  colimit (smithCohomologyDiagram G X hA k p g i M n)

include hA in
/-- The map `Hⁿ_ρ(K(𝒰), K(𝒰|A); M) → Ȟⁿ_ρ(X, A; M)` from the Smith special cohomology of the
nerve of a `G`-covering. -/
def toSmithCohomology (𝒰 : GCovering G X) :
    𝒰.smithCohomology p g i M n k hA ⟶ smithCohomology G X hA k p g i M n :=
  colimit.ι (smithCohomologyDiagram G X hA k p g i M n) 𝒰

/-- **The maps from the nerves are compatible with equivariant refinement projections**: for
a refinement `𝒱` of `𝒰` and any equivariant refinement projection `π`, `π^*` followed by the map
of `𝒱` is the map of `𝒰`. -/
theorem GCovering.IsProjection.smithCohomologyMap_comp_toSmithCohomology {𝒱 𝒰 : GCovering G X}
    {π : 𝒱.Vertex → 𝒰.Vertex} (h : 𝒱.Refines 𝒰) (hπ : IsProjection 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) :
    IsProjectionAlong.smithCohomologyMap (f := id) k p g i M n hπ hπe subset_rfl hA hA ≫
      toSmithCohomology hA k p g i M n 𝒱 = toSmithCohomology hA k p g i M n 𝒰 := by
  refine Eq.trans ?_ (colimit.w (smithCohomologyDiagram G X hA k p g i M n) (homOfLE h))
  congr 1
  exact IsProjectionAlong.smithCohomologyMap_eq (f := id) (k := k) p g i M n hπ hπe
    h.isProjection_projection h.projection_smul subset_rfl hA hA

/-- **Cofinal systems for Smith special cohomology**: the colimit over a cofinal set `S` of
`G`-coverings, for instance the regular ones (`Cech.isCofinal_isRegular`), is
`Ȟⁿ_ρ(X, A; M)`. -/
def smithCohomologyIsoOfIsCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ smithCohomologyDiagram G X hA k p g i M n) ≅
      smithCohomology G X hA k p g i M n :=
  haveI := final_of_isCofinal hS
  Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.smithCohomologyIsoOfIsCofinal` is compatible with the maps from the
nerves. -/
@[reassoc (attr := simp)]
theorem ι_smithCohomologyIsoOfIsCofinal_hom {S : Set (GCovering G X)} (hS : IsCofinal S)
    (𝒰 : S) :
    colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ smithCohomologyDiagram G X hA k p g i M n)
        𝒰 ≫ (smithCohomologyIsoOfIsCofinal hA k p g i M n hS).hom =
      toSmithCohomology hA k p g i M n 𝒰.1 := by
  have := final_of_isCofinal hS
  exact colimit.ι_pre _ _ _

end Smith

section SmithNaturality

open GCovering

variable {G : Type*} [Group G] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {k : NerveKind}
  {A : Set X} {B : Set Y} {C : Set Z} {f : X → Y} (p : ℕ) (g : G) (i : ℕ)
  (M : ModuleCat.{u} (ZMod p)) (n : ℕ)

/-- **Equivariant projections along `f` agree in the colimit of Smith special cohomology**:
for coverings `𝒱, 𝒱'` of `X` with equivariant projections `π, π'` along `f` to a covering `𝒰`
of `Y`, the maps `π^*` and `π'^*` followed by the maps to `Ȟⁿ_ρ(X, A; M)` agree. -/
theorem GCovering.IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq
    {𝒰 : GCovering G Y} {𝒱 𝒱' : GCovering G X} {π : 𝒱.Vertex → 𝒰.Vertex}
    {π' : 𝒱'.Vertex → 𝒰.Vertex} (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) (hπ' : IsProjectionAlong f 𝒱' 𝒰 π')
    (hπe' : ∀ (h : G) V, π' (h • V) = h • π' V) (hAB : A ⊆ f ⁻¹' B)
    (hA : ∀ c : G, c • A ⊆ A) (hB : ∀ c : G, c • B ⊆ B) :
    hπ.smithCohomologyMap k p g i M n hπe hAB hA hB ≫ toSmithCohomology hA k p g i M n 𝒱 =
      hπ'.smithCohomologyMap k p g i M n hπe' hAB hA hB ≫
        toSmithCohomology hA k p g i M n 𝒱' := by
  have r₁ := inf_refines_left 𝒱 𝒱'
  have r₂ := inf_refines_right 𝒱 𝒱'
  rw [← IsProjection.smithCohomologyMap_comp_toSmithCohomology hA k p g i M n r₁
      r₁.isProjection_projection r₁.projection_smul,
    ← IsProjection.smithCohomologyMap_comp_toSmithCohomology hA k p g i M n r₂
      r₂.isProjection_projection r₂.projection_smul, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← IsProjectionAlong.smithCohomologyMap_comp (f := id) p g i M n hπ hπe
      r₁.isProjection_projection r₁.projection_smul hAB subset_rfl hAB hA hA hB,
    ← IsProjectionAlong.smithCohomologyMap_comp (f := id) p g i M n hπ' hπe'
      r₂.isProjection_projection r₂.projection_smul hAB subset_rfl hAB hA hA hB]
  exact IsProjectionAlong.smithCohomologyMap_eq (f := f) p g i M n
    (hπ.comp_isProjection r₁.isProjection_projection)
    (comp_equivariant hπe r₁.projection_smul)
    (hπ'.comp_isProjection r₂.isProjection_projection)
    (comp_equivariant hπe' r₂.projection_smul) hAB hA hB

variable (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)

variable (k) in
/-- **The map of an equivariant map of pairs on Čech Smith special cohomology** (Bredon,
p. 142: the groups are natural with respect to equivariant maps): for an equivariant map
`f : (X, A) → (Y, B)` of invariant pairs, `f^* : Ȟⁿ_ρ(Y, B; M) → Ȟⁿ_ρ(X, A; M)`, induced by the
equivariant projections `f⁻¹𝒰 → 𝒰` along `f`. -/
def smithCohomologyMap (hAB : A ⊆ f ⁻¹' B) (hA : ∀ c : G, c • A ⊆ A)
    (hB : ∀ c : G, c • B ⊆ B) :
    smithCohomology G Y hB k p g i M n ⟶ smithCohomology G X hA k p g i M n :=
  colimit.desc (smithCohomologyDiagram G Y hB k p g i M n)
    { pt := smithCohomology G X hA k p g i M n
      ι :=
        { app 𝒰 := (isProjectionAlong_comapProjection hf hfe 𝒰).smithCohomologyMap k p g i M n
            (comapProjection_smul hf hfe 𝒰) hAB hA hB ≫
              toSmithCohomology hA k p g i M n (𝒰.comap f hf hfe)
          naturality {𝒰 𝒰'} h := by
            have r := (leOfHom h : 𝒰'.Refines 𝒰)
            have key := IsProjectionAlong.smithCohomologyMap_comp (g' := id) (f := f) (k := k)
              p g i M n r.isProjection_projection r.projection_smul
              (isProjectionAlong_comapProjection hf hfe 𝒰') (comapProjection_smul hf hfe 𝒰')
              subset_rfl hAB hAB hA hB hB
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key.symm).trans
              (Eq.trans ?_ (Category.comp_id _).symm))
            exact IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq p g i M n
              (r.isProjection_projection.comp_isProjectionAlong
                (isProjectionAlong_comapProjection hf hfe 𝒰'))
              (comp_equivariant r.projection_smul (comapProjection_smul hf hfe 𝒰'))
              (isProjectionAlong_comapProjection hf hfe 𝒰) (comapProjection_smul hf hfe 𝒰)
              hAB hA hB } }

/-- **The map of `f` on the Smith special cohomology of the nerves**: for any covering `𝒱` of
`X` with an equivariant projection `π` along `f` to a covering `𝒰` of `Y`, `f^*` on the image of
the cohomology of the nerve of `𝒰` is `π^*` followed by the map of `𝒱`. -/
theorem toSmithCohomology_comp_smithCohomologyMap {𝒰 : GCovering G Y} {𝒱 : GCovering G X}
    {π : 𝒱.Vertex → 𝒰.Vertex} (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    (hπe : ∀ (h : G) V, π (h • V) = h • π V) (hAB : A ⊆ f ⁻¹' B) (hA : ∀ c : G, c • A ⊆ A)
    (hB : ∀ c : G, c • B ⊆ B) :
    toSmithCohomology hB k p g i M n 𝒰 ≫ smithCohomologyMap k p g i M n hf hfe hAB hA hB =
      hπ.smithCohomologyMap k p g i M n hπe hAB hA hB ≫ toSmithCohomology hA k p g i M n 𝒱 :=
  (colimit.ι_desc _ _).trans (IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq
    p g i M n (isProjectionAlong_comapProjection hf hfe 𝒰) (comapProjection_smul hf hfe 𝒰) hπ
    hπe hAB hA hB)

/-- **Functoriality on Čech Smith special cohomology: the identity** induces the identity. -/
theorem smithCohomologyMap_id (hid : Continuous (id : X → X))
    (hide : ∀ (c : G) x, (id : X → X) (c • x) = c • id x) (hAA : A ⊆ id ⁻¹' A)
    (hA : ∀ c : G, c • A ⊆ A) :
    smithCohomologyMap k p g i M n hid hide hAA hA hA = 𝟙 _ := by
  refine colimit.hom_ext fun 𝒰 => ?_
  refine (toSmithCohomology_comp_smithCohomologyMap p g i M n hid hide (isProjection_id 𝒰)
    (fun _ _ => rfl) hAA hA hA).trans ?_
  exact (congrArg (· ≫ _) (IsProjectionAlong.smithCohomologyMap_id p g i M n _ _ hAA hA)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **Functoriality on Čech Smith special cohomology: composites**, `(g' ∘ f)^* = f^* ∘ g'^*`. -/
theorem smithCohomologyMap_comp {g' : Y → Z} (hg : Continuous g')
    (hge : ∀ (c : G) y, g' (c • y) = c • g' y) (hgf : Continuous (g' ∘ f))
    (hgfe : ∀ (c : G) x, (g' ∘ f) (c • x) = c • (g' ∘ f) x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g' ⁻¹' C) (hAC : A ⊆ (g' ∘ f) ⁻¹' C) (hA : ∀ c : G, c • A ⊆ A)
    (hB : ∀ c : G, c • B ⊆ B) (hC : ∀ c : G, c • C ⊆ C) :
    smithCohomologyMap k p g i M n hgf hgfe hAC hA hC =
      smithCohomologyMap k p g i M n hg hge hBC hB hC ≫
        smithCohomologyMap k p g i M n hf hfe hAB hA hB := by
  refine colimit.hom_ext fun 𝒲 => ?_
  have hq := isProjectionAlong_comapProjection hg hge 𝒲
  have hqe := comapProjection_smul hg hge 𝒲
  have hp := isProjectionAlong_comapProjection hf hfe (𝒲.comap g' hg hge)
  have hpe := comapProjection_smul hf hfe (𝒲.comap g' hg hge)
  refine (toSmithCohomology_comp_smithCohomologyMap p g i M n hgf hgfe (hq.comp hp)
    (comp_equivariant hqe hpe) hAC hA hC).trans ?_
  rw [IsProjectionAlong.smithCohomologyMap_comp p g i M n hq hqe hp hpe hBC hAB hAC hA hB hC,
    Category.assoc, ← toSmithCohomology_comp_smithCohomologyMap p g i M n hf hfe hp hpe hAB hA hB,
    ← Category.assoc, ← toSmithCohomology_comp_smithCohomologyMap p g i M n hg hge hq hqe hBC hB
      hC, Category.assoc]
  rfl

end SmithNaturality

end TopComb.Cech
