module

public import TopComb.Cech.Transfer
public import TopComb.Smith.TopVanishing

/-!
# Čech cohomology by cocycles on directed families of coverings with fixed vertex set

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. For a family `W : ι → Set Y` of nonempty sets let `K(W)` be its nerve, a
complex on the vertex set `ι` (`Cech.IsNerveOf`). For a directed set `J` and open coverings
`W j : ι → Set Y` of `Y` which decrease in `j` and are cofinal among the open coverings
(`Cech.IsCofinalFamily`), the complexes `K(W j)` decrease with `j`, and `Ȟᵐ(Y; M)` is the limit of
the groups `Hᵐ(K(W j); M)` along the restriction maps. The file states this for cocycles:

* `Cech.IsClass f c`: the cocycle `f` represents the class `c` of `Hᵐ(K, L; M)`;
* `Cech.IsLimitClass 𝒲 j f c`: the cocycle `f` on `K(W j)` represents the class `c` of `Ȟᵐ(Y; M)`;
* `Cech.exists_isLimitClass`, `Cech.exists_isLimitClass_eq`, `Cech.IsLimitClass.add`,
  `Cech.IsLimitClass.restrict`: every cocycle represents a class, every class is represented,
  sums, and restriction to smaller coverings;
* `Cech.IsLimitClass.eq_zero_iff`: a cocycle represents `0` if and only if its restriction to a
  smaller covering is a coboundary;
* `Cech.IsLimitClass.comp`: the class of `f ∘ g` is `g^* c`.
-/

@[expose] public section

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

section Classes

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {M : ModuleCat.{u} ℤ} {m : ℕ}

/-- The cochain `f` is a cocycle and represents the class `c`. -/
def IsClass (f : RelChain K L ℤ m →ₗ[ℤ] M) (c : relCohomology K L ℤ M m) : Prop :=
  ∃ z : (relCochainComplex K L ℤ M).cycles m,
    ((relCochainComplex K L ℤ M).iCycles m).hom z = ModuleCat.ofHom f ∧
      ((relCochainComplex K L ℤ M).homologyπ m).hom z = c

/-- Every cocycle represents a class. -/
theorem exists_isClass (f : RelChain K L ℤ m →ₗ[ℤ] M) (hf : f ∘ₗ RelChain.boundary ℤ m = 0) :
    ∃ c, IsClass f c := by
  have h : ((relCochainComplex K L ℤ M).d m (m + 1)).hom (ModuleCat.ofHom f) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 := LinearMap.congr_fun hf x
    change (((relChainComplex K L ℤ).d (m + 1) m) ≫ ModuleCat.ofHom f).hom x = 0
    rw [relChainComplex_d]
    exact h1
  exact ⟨_, (relCochainComplex K L ℤ M).moduleCatCyclesMk (ModuleCat.ofHom f) (m + 1) (by simp) h,
    HomologicalComplex.iCycles_moduleCatCyclesMk .., rfl⟩

/-- Every class is represented by a cocycle. -/
theorem exists_isClass_eq (c : relCohomology K L ℤ M m) :
    ∃ f : RelChain K L ℤ m →ₗ[ℤ] M, f ∘ₗ RelChain.boundary ℤ m = 0 ∧ IsClass f c := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ m c
  let f : ModuleCat.of ℤ (RelChain K L ℤ m) ⟶ M := ((relCochainComplex K L ℤ M).iCycles m).hom z
  refine ⟨f.hom, LinearMap.ext fun x => ?_, z, rfl, rfl⟩
  have h : ((relChainComplex K L ℤ).d (m + 1) m) ≫ f = 0 :=
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ _
  rw [relChainComplex_d] at h
  exact congrArg (fun φ => φ.hom x) h

/-- Sums of cocycles represent sums of classes. -/
theorem IsClass.add {f g : RelChain K L ℤ m →ₗ[ℤ] M} {c d : relCohomology K L ℤ M m}
    (hf : IsClass f c) (hg : IsClass g d) : IsClass (f + g) (c + d) := by
  obtain ⟨z, hz, rfl⟩ := hf
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨z + w, by rw [map_add, hz, hw]; rfl, map_add _ _ _⟩

/-- Differences of cocycles represent differences of classes. -/
theorem IsClass.sub {f g : RelChain K L ℤ m →ₗ[ℤ] M} {c d : relCohomology K L ℤ M m}
    (hf : IsClass f c) (hg : IsClass g d) : IsClass (f - g) (c - d) := by
  obtain ⟨z, hz, rfl⟩ := hf
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨z - w, by rw [map_sub, hz, hw]; rfl, map_sub _ _ _⟩

/-- A cocycle represents `0` if and only if it is a coboundary. -/
theorem IsClass.eq_zero_iff {f : RelChain K L ℤ (m + 1) →ₗ[ℤ] M}
    {c : relCohomology K L ℤ M (m + 1)} (hf : IsClass f c) :
    c = 0 ↔ ∃ g : RelChain K L ℤ m →ₗ[ℤ] M, g ∘ₗ RelChain.boundary ℤ m = f := by
  obtain ⟨z, hz, rfl⟩ := hf
  rw [(relCochainComplex K L ℤ M).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ m)]
  have key (g : ModuleCat.of ℤ (RelChain K L ℤ m) ⟶ M) :
      ((relCochainComplex K L ℤ M).toCycles m (m + 1)).hom g = z ↔
        g.hom ∘ₗ RelChain.boundary ℤ m = f := by
    have h : ((relCochainComplex K L ℤ M).d m (m + 1)).hom g =
        ModuleCat.ofHom (g.hom ∘ₗ RelChain.boundary ℤ m) := by
      change ((relChainComplex K L ℤ).d (m + 1) m) ≫ g = _
      rw [relChainComplex_d]
      rfl
    have h1 := (HomologicalComplex.moduleCat_iCycles_toCycles_apply
      (relCochainComplex K L ℤ M) (m + 1) m g).trans h
    refine ((relCochainComplex K L ℤ M).moduleCat_iCycles_injective (m + 1)).eq_iff.symm.trans
      ((Eq.congr h1 hz).trans ⟨fun h => ?_, fun h => congrArg _ h⟩)
    exact congrArg ModuleCat.Hom.hom h
  exact ⟨fun ⟨g, hg⟩ => ⟨g.hom, (key g).1 hg⟩, fun ⟨g, hg⟩ => ⟨ModuleCat.ofHom g, (key _).2 hg⟩⟩

/-- The class of the pullback of a cocycle by a simplicial map. -/
theorem IsClass.map {f : RelChain K' L' ℤ m →ₗ[ℤ] M} {c : relCohomology K' L' ℤ M m}
    (hf : IsClass f c)
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (hφ : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image φ ∈ L') :
    IsClass (f ∘ₗ RelChain.map ℤ φ hφ m)
      ((Smith.cohomologyMap (relChainComplexMap ℤ φ hφ) M m).hom c) := by
  obtain ⟨z, hz, rfl⟩ := hf
  refine ⟨_, ?_, (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    _ _ _).symm⟩
  refine (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _).trans ?_
  exact congrArg (fun g : ModuleCat.of ℤ (RelChain K' L' ℤ m) ⟶ M =>
    (relChainComplexMap ℤ φ hφ).f m ≫ g) hz

end Classes

section Families

variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {K'' : AbstractSimplicialComplex τ} {L : PreAbstractSimplicialComplex ι}
  {L' : PreAbstractSimplicialComplex κ} {L'' : PreAbstractSimplicialComplex τ}
  {Y Y' Y'' : Type u} {W : ι → Set Y} {W' : κ → Set Y'} {W'' : τ → Set Y''} {f : Y → Y'}
  {g : Y' → Y''} {p q : ι → κ} {r : κ → τ}

omit [LinearOrder ι] in
/-- `K` is the nerve of the family `W`. -/
def IsNerveOf (K : AbstractSimplicialComplex ι) (W : ι → Set Y) : Prop :=
  ∀ s : Finset ι, s ∈ K ↔ s.Nonempty ∧ (⋂ i ∈ s, W i).Nonempty

omit [LinearOrder ι] in
/-- Two vertex maps along `f` are contiguous. -/
theorem IsNerveOf.union_image_mem (hK : IsNerveOf K W) (hK' : IsNerveOf K' W')
    (hp : ∀ i, W i ⊆ f ⁻¹' W' (p i)) (hq : ∀ i, W i ⊆ f ⁻¹' W' (q i)) {s : Finset ι}
    (hs : s ∈ K) : s.image p ∪ s.image q ∈ K' := by
  obtain ⟨hne, y, hy⟩ := (hK s).1 hs
  refine (hK' _).2 ⟨(hne.image p).mono subset_union_left, f y, mem_iInter₂.2 fun k hk => ?_⟩
  rcases Finset.mem_union.1 hk with hk | hk
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact hp i (mem_iInter₂.1 hy i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact hq i (mem_iInter₂.1 hy i hi)

/-- The simplicial map of a vertex map along `f`. -/
def IsNerveOf.simplicialMap (hK : IsNerveOf K W) (hK' : IsNerveOf K' W')
    (hp : ∀ i, W i ⊆ f ⁻¹' W' (p i)) :
    SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex where
  toFun := p
  map_face' s hs := by
    have h := hK.union_image_mem hK' hp hp hs
    rwa [Finset.union_self] at h

/-- The map of a vertex map along `f` on cohomology. -/
def nerveCohomologyMap (hL : ∀ s, s ∉ L) (hK : IsNerveOf K W) (hK' : IsNerveOf K' W')
    (hp : ∀ i, W i ⊆ f ⁻¹' W' (p i)) (M : ModuleCat.{u} ℤ) (m : ℕ) :
    relCohomology K' L' ℤ M m ⟶ relCohomology K L ℤ M m :=
  Smith.cohomologyMap (relChainComplexMap ℤ (hK.simplicialMap hK' hp)
    fun s hs => (hL s hs).elim) M m

/-- The map does not depend on the vertex map. -/
theorem nerveCohomologyMap_eq (hL : ∀ s, s ∉ L) (hK : IsNerveOf K W) (hK' : IsNerveOf K' W')
    (hp : ∀ i, W i ⊆ f ⁻¹' W' (p i)) (hq : ∀ i, W i ⊆ f ⁻¹' W' (q i)) (M : ModuleCat.{u} ℤ)
    (m : ℕ) : nerveCohomologyMap (L' := L') hL hK hK' hp M m =
      nerveCohomologyMap hL hK hK' hq M m :=
  Smith.cohomologyMap_eq_of_areContiguous (f := hK.simplicialMap hK' hq)
    (g := hK.simplicialMap hK' hp) (fun s hs => (hL s hs).elim)
    (fun _ hs => hK.union_image_mem hK' hq hp hs) M m

/-- Functoriality. -/
theorem nerveCohomologyMap_comp (hL : ∀ s, s ∉ L) (hL' : ∀ s, s ∉ L') (hK : IsNerveOf K W)
    (hK' : IsNerveOf K' W') (hK'' : IsNerveOf K'' W'') (hp : ∀ i, W i ⊆ f ⁻¹' W' (p i))
    (hr : ∀ i, W' i ⊆ g ⁻¹' W'' (r i)) (M : ModuleCat.{u} ℤ) (m : ℕ) :
    nerveCohomologyMap (L' := L'') hL' hK' hK'' hr M m ≫ nerveCohomologyMap hL hK hK' hp M m =
      nerveCohomologyMap (f := g ∘ f) (p := r ∘ p) hL hK hK''
        (fun i => (hp i).trans (preimage_mono (hr (p i)))) M m :=
  cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M m

/-- Triangles of vertex maps along the identity. -/
theorem nerveCohomologyMap_comp_eq {W' : κ → Set Y} {W'' : τ → Set Y} {q : ι → τ}
    (hL : ∀ s, s ∉ L) (hL' : ∀ s, s ∉ L') (hK : IsNerveOf K W)
    (hK' : IsNerveOf K' W') (hK'' : IsNerveOf K'' W'') (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i))
    (hr : ∀ i, W' i ⊆ id ⁻¹' W'' (r i)) (hq : ∀ i, W i ⊆ id ⁻¹' W'' (q i)) (M : ModuleCat.{u} ℤ)
    (m : ℕ) :
    nerveCohomologyMap (L' := L'') hL' hK' hK'' hr M m ≫ nerveCohomologyMap hL hK hK' hp M m =
      nerveCohomologyMap hL hK hK'' hq M m :=
  (nerveCohomologyMap_comp hL hL' hK hK' hK'' hp hr M m).trans
    (nerveCohomologyMap_eq hL hK hK'' _ hq M m)

/-- The identity. -/
theorem nerveCohomologyMap_id (hL : ∀ s, s ∉ L) (hK : IsNerveOf K W) {p : ι → ι}
    (hp : ∀ i, W i ⊆ id ⁻¹' W (p i)) (M : ModuleCat.{u} ℤ) (m : ℕ) :
    nerveCohomologyMap (L' := L) hL hK hK hp M m = 𝟙 _ :=
  (nerveCohomologyMap_eq hL hK hK hp (q := id) (fun _ => subset_rfl) M m).trans
    (cohomologyMap_relChainComplexMap_id _ _ (fun _ => rfl) M m)

end Families

section Limits

variable {ι Y : Type u} [LinearOrder ι] [TopologicalSpace Y] {J : Type*} [Preorder J]

omit [LinearOrder ι] in
/-- **Cofinal families of coverings with fixed index set**: for every `j` the sets `W j i` are a
covering of `Y` by nonempty open sets, they decrease in `j`, and beyond every `j` there is a
covering of the family finer than a given open covering. -/
structure IsCofinalFamily (W : J → ι → Set Y) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ j i, IsOpen (W j i)
  /-- The sets are nonempty. -/
  nonempty : ∀ j i, (W j i).Nonempty
  /-- The sets cover the space. -/
  exists_mem : ∀ j y, ∃ i, y ∈ W j i
  /-- The sets decrease. -/
  anti : ∀ {j j'}, j ≤ j' → ∀ i, W j' i ⊆ W j i
  /-- The coverings are cofinal. -/
  exists_refines : ∀ (𝒰 : Covering Y) (j : J), ∃ j', j ≤ j' ∧ ∀ i, ∃ U ∈ 𝒰.sets, W j' i ⊆ U

variable {W : J → ι → Set Y} (hW : IsCofinalFamily W)

omit [LinearOrder ι] in
include hW in
theorem IsCofinalFamily.sUnion_range (j : J) : ⋃₀ range (W j) = univ :=
  eq_univ_of_forall fun y => let ⟨i, hi⟩ := hW.exists_mem j y; ⟨_, ⟨i, rfl⟩, hi⟩

omit [LinearOrder ι] in
/-- The covering `{W j i}`. -/
def IsCofinalFamily.covering (j : J) : Covering Y :=
  GCovering.ofSets (range (W j)) (by rintro _ ⟨i, rfl⟩; exact hW.isOpen j i) (hW.sUnion_range j)

omit [LinearOrder ι] in
/-- The vertex of the covering `{W j i}` of an index. -/
def IsCofinalFamily.toVertex (j : J) (i : ι) : (hW.covering j).Vertex :=
  ⟨W j i, ⟨i, rfl⟩, hW.nonempty j i⟩

omit [LinearOrder ι] in
/-- An index of a vertex of the covering `{W j i}`. -/
def IsCofinalFamily.ofVertex (j : J) (V : (hW.covering j).Vertex) : ι :=
  V.mem.choose

omit [LinearOrder ι] in
theorem IsCofinalFamily.ofVertex_spec (j : J) (V : (hW.covering j).Vertex) :
    W j (hW.ofVertex j V) = V.val :=
  V.mem.choose_spec

/-- The nerve of a covering is the nerve of the family of its nonempty members. -/
theorem isNerveOf_nerve (𝒰 : Covering Y) : IsNerveOf 𝒰.nerve fun V : 𝒰.Vertex => V.val :=
  fun _ => Iff.rfl

theorem notMem_nerve_empty (𝒰 : Covering Y) (s : Finset 𝒰.Vertex) : s ∉ 𝒰.subnerve .rel ∅ :=
  fun h => h.2.some_mem.2

variable {K : J → AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  (hK : ∀ j, IsNerveOf (K j) (W j)) (hL : ∀ s, s ∉ L) {M : ModuleCat.{u} ℤ} {m : ℕ}

/-- The map `Hᵐ(K(W j); M) → Ȟᵐ(Y; M)`. -/
def IsCofinalFamily.toLimit (j : J) :
    relCohomology (K j) L ℤ M m ⟶ cohomology PUnit.{1} Y ∅ M m :=
  nerveCohomologyMap (f := id) (notMem_nerve_empty (hW.covering j)) (isNerveOf_nerve _) (hK j)
    (fun V => (hW.ofVertex_spec j V).symm.subset) M m ≫ toCohomology .rel ∅ M m (hW.covering j)

/-- **The cocycle `f` on `K(W j)` represents the class `c` of `Ȟᵐ(Y; M)`.** -/
def IsLimitClass (j : J) (f : RelChain (K j) L ℤ m →ₗ[ℤ] M) (c : cohomology PUnit.{1} Y ∅ M m) :
    Prop :=
  ∃ c', IsClass f c' ∧ (hW.toLimit hK j).hom c' = c

/-- Every cocycle represents a class. -/
theorem exists_isLimitClass {j : J} (f : RelChain (K j) L ℤ m →ₗ[ℤ] M)
    (hf : f ∘ₗ RelChain.boundary ℤ m = 0) : ∃ c, IsLimitClass hW hK j f c :=
  let ⟨c, hc⟩ := exists_isClass f hf
  ⟨_, c, hc, rfl⟩

variable {hW hK}

/-- Sums. -/
theorem IsLimitClass.add {j : J} {f g : RelChain (K j) L ℤ m →ₗ[ℤ] M}
    {c d : cohomology PUnit.{1} Y ∅ M m} (hf : IsLimitClass hW hK j f c)
    (hg : IsLimitClass hW hK j g d) : IsLimitClass hW hK j (f + g) (c + d) := by
  obtain ⟨c, hf, rfl⟩ := hf
  obtain ⟨d, hg, rfl⟩ := hg
  exact ⟨_, hf.add hg, map_add _ _ _⟩

/-- Differences. -/
theorem IsLimitClass.sub {j : J} {f g : RelChain (K j) L ℤ m →ₗ[ℤ] M}
    {c d : cohomology PUnit.{1} Y ∅ M m} (hf : IsLimitClass hW hK j f c)
    (hg : IsLimitClass hW hK j g d) : IsLimitClass hW hK j (f - g) (c - d) := by
  obtain ⟨c, hf, rfl⟩ := hf
  obtain ⟨d, hg, rfl⟩ := hg
  exact ⟨_, hf.sub hg, map_sub _ _ _⟩

/-- The restriction of the chains of `K(W j')` to those of `K(W j)`, `j ≤ j'`. -/
def restrictChain (hW : IsCofinalFamily W) (hK : ∀ j, IsNerveOf (K j) (W j)) (hL : ∀ s, s ∉ L)
    {j j' : J} (h : j ≤ j') (m : ℕ) : RelChain (K j') L ℤ m →ₗ[ℤ] RelChain (K j) L ℤ m :=
  RelChain.map ℤ ((hK j').simplicialMap (hK j) (f := id) (p := id) (hW.anti h))
    (fun s hs => (hL s hs).elim) m

/-- `Hᵐ(K(W j)) → Hᵐ(K(W j')) → Ȟᵐ(Y)` is the map of `K(W j)`. -/
theorem IsCofinalFamily.nerveCohomologyMap_toLimit {j j' : J} (h : j ≤ j') :
    nerveCohomologyMap (L' := L) (f := id) (p := id) hL (hK j') (hK j) (hW.anti h) M m ≫
      hW.toLimit hK j' = hW.toLimit hK j := by
  have href : (hW.covering j').Refines (hW.covering j) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, hW.anti h i⟩
  obtain ⟨q, hq⟩ := href.exists_isProjection
  have h1 := hq.cohomologyMap_comp_toCohomology (k := .rel) (A := ∅) (M := M) (n := m) href
  rw [toLimit, toLimit, ← h1, ← Category.assoc, ← Category.assoc,
    nerveCohomologyMap_comp (notMem_nerve_empty _) hL (isNerveOf_nerve _) (hK j') (hK j)]
  refine congrArg (· ≫ _) (Eq.trans ?_ (nerveCohomologyMap_comp (notMem_nerve_empty _)
    (notMem_nerve_empty _) (isNerveOf_nerve _) (isNerveOf_nerve _) (hK j) (f := id)
    (p := q) hq _ M m).symm)
  exact nerveCohomologyMap_eq _ _ _ _ _ M m

/-- **Restriction to a smaller covering** does not change the class. -/
theorem IsLimitClass.restrict {j j' : J} (h : j ≤ j') {f : RelChain (K j) L ℤ m →ₗ[ℤ] M}
    {c : cohomology PUnit.{1} Y ∅ M m} (hf : IsLimitClass hW hK j f c) :
    IsLimitClass hW hK j' (f ∘ₗ restrictChain hW hK hL h m) c := by
  obtain ⟨c, hf, rfl⟩ := hf
  refine ⟨_, hf.map _ _, ?_⟩
  have h1 := IsCofinalFamily.nerveCohomologyMap_toLimit (hW := hW) (hK := hK) (M := M) (m := m) hL h
  exact congrArg (fun φ => φ.hom c) h1

omit [LinearOrder ι] in
/-- The limit `Ȟᵐ(Y; M)` is formed on elements. -/
theorem preservesColimit_cohomologyDiagram (M : ModuleCat.{u} ℤ) (m : ℕ) :
    PreservesColimit (cohomologyDiagram PUnit.{1} Y .rel ∅ M m) (forget (ModuleCat.{u} ℤ)) :=
  have : PreservesColimit (cohomologyDiagram PUnit.{1} Y .rel ∅ M m)
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) :=
    inferInstance
  preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
    (C := ModuleCat.{u} ℤ) (D := AddCommGrpCat.{u})))

/-- **Every class is represented by a cocycle.** -/
theorem exists_isLimitClass_eq (hW : IsCofinalFamily W) (hK : ∀ j, IsNerveOf (K j) (W j))
    (hL : ∀ s, s ∉ L) [Nonempty J] (c : cohomology PUnit.{1} Y ∅ M m) :
    ∃ (j : J) (f : RelChain (K j) L ℤ m →ₗ[ℤ] M), f ∘ₗ RelChain.boundary ℤ m = 0 ∧
      IsLimitClass hW hK j f c := by
  have := preservesColimit_cohomologyDiagram (Y := Y) M m
  obtain ⟨𝒰, c, rfl⟩ := Concrete.colimit_exists_rep _ c
  obtain ⟨j, -, hj⟩ := hW.exists_refines 𝒰 (Classical.arbitrary J)
  have href : (hW.covering j).Refines 𝒰 := by
    rintro _ ⟨i, rfl⟩
    exact hj i
  obtain ⟨q, hq⟩ := href.exists_isProjection
  have h1 := hq.cohomologyMap_comp_toCohomology (k := .rel) (A := ∅) (M := M) (n := m) href
  let a := nerveCohomologyMap (L' := 𝒰.subnerve .rel ∅) (f := id)
    (p := fun i => q (hW.toVertex j i)) hL (hK j) (isNerveOf_nerve 𝒰)
    (fun i => hq (hW.toVertex j i)) M m
  obtain ⟨f, hf, hfc⟩ := exists_isClass_eq (a.hom c)
  refine ⟨j, f, hf, _, hfc, ?_⟩
  have h2 : a ≫ hW.toLimit hK j = toCohomology .rel ∅ M m 𝒰 := by
    rw [← h1, IsCofinalFamily.toLimit, ← Category.assoc]
    refine congrArg (· ≫ _) ((nerveCohomologyMap_comp (notMem_nerve_empty _) hL
      (isNerveOf_nerve _) (hK j) (isNerveOf_nerve 𝒰) _ _ M m).trans ?_)
    exact nerveCohomologyMap_eq (notMem_nerve_empty _) (isNerveOf_nerve _) (isNerveOf_nerve 𝒰)
      _ hq M m
  exact congrArg (fun φ => φ.hom c) h2

/-- A covering between the coverings `{W j i}` and `{W j' i}`. -/
theorem IsCofinalFamily.exists_comp_eq_nerveCohomologyMap (hW : IsCofinalFamily W)
    (hK : ∀ j, IsNerveOf (K j) (W j)) (hL : ∀ s, s ∉ L) {j j' : J} (h : j ≤ j') {𝒰 : Covering Y}
    {q : 𝒰.Vertex → (hW.covering j).Vertex} (hq : IsProjection 𝒰 (hW.covering j) q)
    {q' : (hW.covering j').Vertex → 𝒰.Vertex} (hq' : IsProjection (hW.covering j') 𝒰 q') :
    ∃ a, nerveCohomologyMap (f := id) (L' := L) (notMem_nerve_empty (hW.covering j))
        (isNerveOf_nerve _) (hK j) (fun V => (hW.ofVertex_spec j V).symm.subset) M m ≫
          hq.cohomologyMap .rel ∅ M m ≫ a =
      nerveCohomologyMap (f := id) (p := id) hL (hK j') (hK j) (hW.anti h) M m := by
  have h1 (V : 𝒰.Vertex) : V.val ⊆ id ⁻¹' W j (hW.ofVertex j (q V)) :=
    (hq V).trans (hW.ofVertex_spec j (q V)).symm.subset
  refine ⟨nerveCohomologyMap (f := id) (p := fun i => q' (hW.toVertex j' i)) hL (hK j')
    (isNerveOf_nerve 𝒰) (fun i => hq' (hW.toVertex j' i)) M m, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nerveCohomologyMap_comp_eq
    (notMem_nerve_empty _) (notMem_nerve_empty _) (isNerveOf_nerve 𝒰) (isNerveOf_nerve _)
    (hK j) hq _ h1 M m)).trans ?_)
  exact nerveCohomologyMap_comp_eq hL (notMem_nerve_empty _) (hK j') (isNerveOf_nerve 𝒰) (hK j)
    _ h1 _ M m

/-- **A cocycle represents `0` if and only if it is a coboundary on a smaller covering.** -/
theorem IsLimitClass.eq_zero_iff {j : J} {f : RelChain (K j) L ℤ (m + 1) →ₗ[ℤ] M}
    {c : cohomology PUnit.{1} Y ∅ M (m + 1)} (hf : IsLimitClass hW hK j f c) :
    c = 0 ↔ ∃ (j' : J) (h : j ≤ j') (g : RelChain (K j') L ℤ m →ₗ[ℤ] M),
      g ∘ₗ RelChain.boundary ℤ m = f ∘ₗ restrictChain hW hK hL h (m + 1) := by
  constructor
  · rintro rfl
    obtain ⟨c, hf, hc⟩ := hf
    set b := nerveCohomologyMap (f := id) (L' := L) (notMem_nerve_empty (hW.covering j))
      (isNerveOf_nerve _) (hK j) (fun V => (hW.ofVertex_spec j V).symm.subset) M (m + 1) with hb
    have h0 : (toCohomology .rel ∅ M (m + 1) (hW.covering j)).hom (b.hom c) =
        (toCohomology .rel ∅ M (m + 1) (hW.covering j)).hom 0 := by
      rw [map_zero]
      exact hc
    have := preservesColimit_cohomologyDiagram (Y := Y) M (m + 1)
    obtain ⟨𝒰, i₁, i₂, h1⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h0
    have href := leOfHom i₁
    obtain ⟨q, hq⟩ := href.exists_isProjection
    have h5 : (hq.cohomologyMap .rel ∅ M (m + 1)).hom (b.hom c) = 0 := by
      rw [← cohomologyDiagram_map i₁ hq]
      exact h1.trans (map_zero (((cohomologyDiagram PUnit.{1} Y .rel ∅ M (m + 1)).map i₂).hom))
    obtain ⟨j', hjj, hj'⟩ := hW.exists_refines 𝒰 j
    have href' : (hW.covering j').Refines 𝒰 := by
      rintro _ ⟨i, rfl⟩
      exact hj' i
    obtain ⟨q', hq'⟩ := href'.exists_isProjection
    obtain ⟨a, h2⟩ := hW.exists_comp_eq_nerveCohomologyMap (M := M) (m := m + 1) hK hL hjj hq hq'
    have h4 := hf.map ((hK j').simplicialMap (hK j) (f := id) (p := id) (hW.anti hjj))
      (fun s hs => (hL s hs).elim)
    refine ⟨j', hjj, h4.eq_zero_iff.1 ?_⟩
    refine (congrArg (fun φ => φ.hom c) h2.symm).trans ?_
    exact (congrArg a.hom h5).trans (map_zero _)
  · rintro ⟨j', h, g, hg⟩
    obtain ⟨c', hf', rfl⟩ := hf.restrict hL h
    rw [hf'.eq_zero_iff.2 ⟨g, hg⟩, map_zero]

/-- **The class of the pullback of a cocycle by a map of `Y`**: for a map `g : Y → Y` and a vertex
map `p` with `g (W j i) ⊆ W j (p i)`. -/
theorem IsLimitClass.comp {j : J} {f : RelChain (K j) L ℤ m →ₗ[ℤ] M}
    {c : cohomology PUnit.{1} Y ∅ M m} (hf : IsLimitClass hW hK j f c) {g : Y → Y}
    (hg : Continuous g) {p : ι → ι} (hp : ∀ i, W j i ⊆ g ⁻¹' W j (p i)) :
    IsLimitClass (L := L) (M := M) hW hK j (f ∘ₗ RelChain.map ℤ ((hK j).simplicialMap (hK j) hp)
        (fun s (hs : s ∈ L) => (hL s hs).elim) m)
      ((cohomologyMap (G := PUnit.{1}) .rel M m hg (fun _ _ => rfl)
        (empty_subset (g ⁻¹' ∅))).hom c) := by
  obtain ⟨c, hf, rfl⟩ := hf
  refine ⟨_, hf.map _ _, ?_⟩
  have hq : GCovering.IsProjectionAlong g (hW.covering j) (hW.covering j)
      fun V => hW.toVertex j (p (hW.ofVertex j V)) := fun V => by
    have h := hp (hW.ofVertex j V)
    rwa [hW.ofVertex_spec j V] at h
  have h1 := toCohomology_comp_cohomologyMap (k := .rel) (M := M) (n := m) (A := ∅) (B := ∅) hg
    (fun _ _ => rfl) hq (empty_subset (g ⁻¹' ∅))
  have h2 : nerveCohomologyMap (L' := L) hL (hK j) (hK j) hp M m ≫ hW.toLimit hK j =
      hW.toLimit hK j ≫ cohomologyMap (G := PUnit.{1}) .rel M m hg (fun _ _ => rfl)
        (empty_subset (g ⁻¹' ∅)) := by
    rw [IsCofinalFamily.toLimit, Category.assoc, h1, ← Category.assoc, ← Category.assoc,
      nerveCohomologyMap_comp (notMem_nerve_empty _) hL (isNerveOf_nerve _) (hK j) (hK j)]
    refine congrArg (· ≫ _) (Eq.trans ?_ (nerveCohomologyMap_comp (notMem_nerve_empty _)
      (notMem_nerve_empty _) (isNerveOf_nerve _) (isNerveOf_nerve _) (hK j) hq _ M m).symm)
    exact nerveCohomologyMap_eq _ _ _ _ _ M m
  exact congrArg (fun φ => φ.hom c) h2

end Limits

end TopComb.Cech
