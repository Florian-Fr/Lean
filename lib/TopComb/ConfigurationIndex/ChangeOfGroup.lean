module

public import TopComb.BorelGeneralGroups.Maps
public import TopComb.CompactClassifyingFiltration.SimplexDecomposition
public import TopComb.ConfigurationIndex.IndexIdeal
public import TopComb.WreathSquareSpectral.BaseChange

/-!
# The index and change of groups

Let `φ : K → G` be a homomorphism of groups, `X` a `K`-space, `Y` a `G`-space and `f : X → Y` a map
with `f(g x) = φ(g) f(x)`, a **`φ`-equivariant map**. The homomorphism
`(Bφ)^* : H^*(BG; k) → H^*(BK; k)` maps the Fadell–Husseini index of `Y` into the index of `X`, and
it maps the partial index `Index^r(Y)` into `Index^r(X)` for every `r`.

Let `φ` be an isomorphism such that there is also a `φ⁻¹`-equivariant map `Y → X`, for instance the
homotopy inverse of a `φ`-equivariant homotopy equivalence. Then `(Bφ)^*` identifies the indices and
all partial indices of `Y` and `X`.

* `cohomologyMap_mem_partialIndex`, `partialIndexIdeal_le_comap`, `indexIdeal_le_comap`: the
  inclusions;
* `mem_partialIndex_iff_of_mulEquiv`, `partialIndexIdeal_comap_eq`, `indexIdeal_comap_eq`: the
  equalities;
* `image_indexIdeal_eq`, `image_partialIndexIdeal_eq`: for a finite group and an automorphism `φ`,
  one `φ`-equivariant map `X → X` suffices.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 7.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet TauCeti AlgebraicTopology TopComb.JoinBorel

namespace TopComb.ConfigurationIndex

/-! ### Pullback of normalized cocycles -/

section Pullback

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- The composition of a normalized cocycle with a map of simplicial sets. -/
def pullNormalizedCocycle {B B' : SSet.{0}} (β : B ⟶ B') {s : ℕ} (a : normalizedCocycles B' kk s) :
    normalizedCocycles B kk s :=
  ⟨a.1 ∘ β.app (op ⦋s⦌), fun σ hσ ↦ a.2.1 _ (SSet.degenerate_le_preimage β s hσ), by
    refine (simplexCobd_comp β a.1).trans ?_
    have h : simplexCobd B' s a.1 = 0 := a.2.2
    rw [h]
    rfl⟩

/-- The pullback of the class of a normalized cocycle is the class of the composition. -/
theorem cohomologyMap_normalizedClass {Y Y' : TopCat.{0}} (g : Y ⟶ Y') {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj Y') kk s) :
    cohomologyMap (K := k) g s (normalizedClass _ kk s a) =
      normalizedClass _ kk s (pullNormalizedCocycle (TopCat.toSSet.map g) a) := by
  have h := ((isClassOfValues_normalizedClass a).map g).sub
    (isClassOfValues_normalizedClass (pullNormalizedCocycle (TopCat.toSSet.map g) a))
  refine sub_eq_zero.1 (h.eq_zero ?_)
  rw [show (pullNormalizedCocycle (TopCat.toSSet.map g) a).1 =
    a.1 ∘ (TopCat.toSSet.map g).app (op ⦋s⦌) from rfl, sub_self]
  exact isRelCobd_zero _

/-- The pullback of a relative coboundary along a map over a map of the bases. -/
theorem isRelCobd_comp_baseChange {P P' : SSetPair.{0}} {B B' : SSet.{0}} {π : P.right ⟶ B}
    {π' : P'.right ⟶ B'} (Φ : P ⟶ P') (β : B ⟶ B') (hΦ : Φ.right ≫ π' = π ≫ β) {q n : ℕ}
    {x : P'.right _⦋n⦌ → k} (hx : IsRelCobd (stageSub π' q) x) :
    IsRelCobd (stageSub π q) (x ∘ Φ.right.app (op ⦋n⦌)) := by
  cases n with
  | zero =>
    have h : x = 0 := hx
    rw [h]
    exact isRelCobd_zero _
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨_, hw.comp_baseChange Φ β hΦ, simplexCobd_comp Φ.right w⟩

end Pullback

/-! ### The partial indices -/

section Partial

variable {k : Type} [CommRing k] {K G : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type} [TopologicalSpace X]
  [MulAction K X] [ContinuousSMul K X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Partial indices and `φ`-equivariant maps.** Let `φ : K → G` be a continuous homomorphism and
let `f : X → Y` be a map with `f(g x) = φ(g) f(x)`. Then `(Bφ)^* : H^s(BG; k) → H^s(BK; k)` maps
`Index^r(Y)` into `Index^r(X)`. -/
theorem cohomologyMap_mem_partialIndex (φ : K →ₜ* G) (f : C(X, Y))
    (hf : ∀ (g : K) x, f (g • x) = φ g • f x) {r s : ℕ}
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} (ha : a ∈ partialIndex G k Y r s) :
    cohomologyMap (TopCat.ofHom (classifyingMap φ)) s a ∈ partialIndex K k X r s := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rw [partialIndex_of_lt hr, Submodule.mem_bot] at ha
    rw [ha, map_zero]
    exact zero_mem _
  · obtain ⟨a, rfl⟩ := surjective_normalizedClass a
    rw [mem_partialIndex_iff hr, rowZeroMap_normalizedClass_eq_zero_iff] at ha
    rw [cohomologyMap_normalizedClass, mem_partialIndex_iff hr,
      rowZeroMap_normalizedClass_eq_zero_iff]
    let Φ : pair (emptySub K X) ⟶ pair (emptySub G Y) :=
      changePair (emptySub K X) (emptySub G Y) φ f hf fun _ h ↦ h.elim
    have hΦ : (TopPair.toSSetPair.map Φ).right ≫ singularProj (emptySub G Y) =
        singularProj (emptySub K X) ≫
          TopCat.toSSet.map (TopCat.ofHom (classifyingMap φ)) :=
      (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
        (changePair_projHom (emptySub K X) (emptySub G Y) φ f hf fun _ h ↦ h.elim)).trans
          (TopCat.toSSet.map_comp _ _))
    have h := isRelCobd_comp_baseChange (TopPair.toSSetPair.map Φ) _ hΦ ha
    have h₁ : (pullCochain Y r a).1 ∘ (TopPair.toSSetPair.map Φ).right.app (op ⦋s⦌) =
        (pullCochain X r (pullNormalizedCocycle
          (TopCat.toSSet.map (TopCat.ofHom (classifyingMap φ))) a)).1 :=
      funext fun σ ↦ congrArg a.1 (congrArg (fun F ↦ F.app (op ⦋s⦌) σ) hΦ)
    rwa [h₁] at h

/-- The homomorphism `(Bφ)^*` maps the ideal `Index^r(Y)` into `Index^r(X)` if there is a
`φ`-equivariant map `X → Y`. -/
theorem partialIndexIdeal_le_comap (φ : K →ₜ* G) (f : C(X, Y))
    (hf : ∀ (g : K) x, f (g • x) = φ g • f x) (r : ℕ) :
    partialIndexIdeal k G Y r ≤ (partialIndexIdeal k K X r).comap
      (cohomologyRingMap (K := k) (TopCat.ofHom (classifyingMap φ))) := fun x hx ↦ by
  rw [Ideal.mem_comap, mem_partialIndexIdeal_iff]
  intro s
  rw [cohomologyRingMap_apply]
  exact cohomologyMap_mem_partialIndex φ f hf (hx s)

omit [IsTopologicalGroup K] [IsTopologicalGroup G] in
/-- The homomorphism `(Bφ⁻¹)^*` is the inverse of `(Bφ)^*` for an isomorphism `φ`. -/
theorem cohomologyMap_classifyingMap_symm (φ : K ≃ₜ* G) {s : ℕ}
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :
    cohomologyMap (TopCat.ofHom (classifyingMap (φ.symm : G →ₜ* K))) s
      (cohomologyMap (TopCat.ofHom (classifyingMap (φ : K →ₜ* G))) s a) = a := by
  rw [← cohomologyMap_comp, ← TopCat.ofHom_comp]
  have h : (classifyingMap (φ : K →ₜ* G)).comp
      (classifyingMap (φ.symm : G →ₜ* K)) = ContinuousMap.id _ := by
    have h₁ : (φ : K →ₜ* G).comp (φ.symm : G →ₜ* K) = ContinuousMonoidHom.id G :=
      ContinuousMonoidHom.ext fun g ↦ φ.apply_symm_apply g
    refine ContinuousMap.ext fun z ↦ ?_
    induction z using Quotient.inductionOn with
    | _ z =>
      change (Quotient.mk _ (MilnorJoin.mapHom ((φ : K →ₜ* G).comp (φ.symm : G →ₜ* K)) z) :
        MilnorJoin.Base G) = Quotient.mk _ z
      rw [h₁]
      rfl
  rw [h]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) a

/-- **Invariance of the partial indices.** Let `φ : K → G` be an isomorphism, `f : X → Y` a map with
`f(g x) = φ(g) f(x)` and `f' : Y → X` a map with `f'(g y) = φ⁻¹(g) f'(y)`, for instance a
`φ`-equivariant homotopy equivalence and its inverse. A class `a ∈ H^s(BG; k)` lies in `Index^r(Y)`
if and only if `(Bφ)^* a` lies in `Index^r(X)`. -/
theorem mem_partialIndex_iff_of_mulEquiv (φ : K ≃ₜ* G) (f : C(X, Y))
    (hf : ∀ (g : K) x, f (g • x) = φ g • f x) (f' : C(Y, X))
    (hf' : ∀ (g : G) y, f' (g • y) = φ.symm g • f' y) {r s : ℕ}
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} :
    cohomologyMap (TopCat.ofHom (classifyingMap (φ : K →ₜ* G))) s a ∈
      partialIndex K k X r s ↔ a ∈ partialIndex G k Y r s := by
  refine ⟨fun h ↦ ?_, cohomologyMap_mem_partialIndex (φ : K →ₜ* G) f hf⟩
  rw [← cohomologyMap_classifyingMap_symm φ a]
  exact cohomologyMap_mem_partialIndex (φ.symm : G →ₜ* K) f' hf' h

/-- **Invariance of the partial indices**, for the ideals: if there are a `φ`-equivariant map
`X → Y` and a `φ⁻¹`-equivariant map `Y → X`, then `Index^r(Y)` is the preimage of `Index^r(X)` under
the isomorphism `(Bφ)^*`. -/
theorem partialIndexIdeal_comap_eq (φ : K ≃ₜ* G) (f : C(X, Y))
    (hf : ∀ (g : K) x, f (g • x) = φ g • f x) (f' : C(Y, X))
    (hf' : ∀ (g : G) y, f' (g • y) = φ.symm g • f' y) (r : ℕ) :
    (partialIndexIdeal k K X r).comap (cohomologyRingMap (K := k)
      (TopCat.ofHom (classifyingMap (φ : K →ₜ* G)))) = partialIndexIdeal k G Y r := by
  ext x
  rw [Ideal.mem_comap, mem_partialIndexIdeal_iff, mem_partialIndexIdeal_iff]
  refine forall_congr' fun s ↦ ?_
  rw [cohomologyRingMap_apply]
  exact mem_partialIndex_iff_of_mulEquiv φ f hf f' hf'

end Partial

/-! ### The index -/

section Index

variable {k : Type} [CommRing k] {K G : Type} [Group K] [Group G] {X Y : Type} [TopologicalSpace X]
  [MulAction K X] [TopologicalSpace Y] [MulAction G Y]

/-- **The index and `φ`-equivariant maps.** Let `φ : K → G` be a homomorphism and let `f : X → Y` be
a map with `f(g x) = φ(g) f(x)`. Then `(Bφ)^* : H^*(BG; k) → H^*(BK; k)` maps the index of `Y` into
the index of `X`. -/
theorem indexIdeal_le_comap (φ : K →* G) (f : C(X, Y)) (hf : ∀ (g : K) x, f (g • x) = φ g • f x) :
    indexIdeal k G Y ≤ (indexIdeal k K X).comap
      (cohomologyRingMap (K := k) (TopCat.ofHom φ.classifyingSpaceMap)) := fun x hx ↦ by
  rw [Ideal.mem_comap, mem_indexIdeal_iff]
  intro n
  have h : TopCat.ofHom (borelBaseProj K X) ≫ TopCat.ofHom φ.classifyingSpaceMap =
      TopCat.ofHom (borelChangeOfGroup φ f hf) ≫ TopCat.ofHom (borelBaseProj G Y) :=
    congrArg TopCat.ofHom (borelBaseProj_comp_borelChangeOfGroup φ f hf).symm
  rw [cohomologyRingMap_apply, ← cohomologyMap_comp, h, cohomologyMap_comp,
    mem_indexIdeal_iff.1 hx n, map_zero]

omit [TopologicalSpace X] [MulAction K X] [TopologicalSpace Y] [MulAction G Y] in
/-- The homomorphism `(Bφ⁻¹)^*` is the inverse of `(Bφ)^*` for an isomorphism `φ`. -/
theorem cohomologyMap_classifyingSpaceMap_symm (φ : K ≃* G) {n : ℕ}
    (a : CohomologyGroup k (TopCat.of (classifyingSpace G)) n) :
    cohomologyMap (TopCat.ofHom φ.symm.toMonoidHom.classifyingSpaceMap) n
      (cohomologyMap (TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap) n a) = a := by
  rw [← cohomologyMap_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
    show φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id G from
      MonoidHom.ext φ.apply_symm_apply, MonoidHom.classifyingSpaceMap_id]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) a

/-- **Invariance of the index.** Let `φ : K → G` be an isomorphism, `f : X → Y` a map with
`f(g x) = φ(g) f(x)` and `f' : Y → X` a map with `f'(g y) = φ⁻¹(g) f'(y)`, for instance a
`φ`-equivariant homotopy equivalence and its inverse. The index of `Y` is the preimage of the index
of `X` under the isomorphism `(Bφ)^*`. -/
theorem indexIdeal_comap_eq (φ : K ≃* G) (f : C(X, Y)) (hf : ∀ (g : K) x, f (g • x) = φ g • f x)
    (f' : C(Y, X)) (hf' : ∀ (g : G) y, f' (g • y) = φ.symm g • f' y) :
    (indexIdeal k K X).comap (cohomologyRingMap (K := k)
      (TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap)) = indexIdeal k G Y := by
  refine le_antisymm (fun x hx ↦ ?_) (indexIdeal_le_comap φ.toMonoidHom f hf)
  have h := indexIdeal_le_comap (k := k) φ.symm.toMonoidHom f' hf' hx
  rw [Ideal.mem_comap, mem_indexIdeal_iff] at h
  refine mem_indexIdeal_iff.2 fun n ↦ ?_
  have h₁ := h n
  rwa [cohomologyRingMap_apply, cohomologyRingMap_apply,
    cohomologyMap_classifyingSpaceMap_symm φ (x n)] at h₁

end Index

/-! ### Self-maps of a space with an action of a finite group -/

section SelfMaps

variable {R : Type} [CommRing R] {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X]
  [MulAction G X]

/-- For a finite group `G`, an iterate of a `φ`-equivariant self-map is `φ⁻¹`-equivariant. -/
theorem exists_map_symm_smul (φ : G ≃* G) (f : C(X, X))
    (hf : ∀ (g : G) x, f (g • x) = φ g • f x) :
    ∃ f' : C(X, X), ∀ (g : G) x, f' (g • x) = φ.symm g • f' x := by
  let σ : Equiv.Perm G := φ.toEquiv
  have hσ : σ ^ (orderOf σ - 1) = σ.symm := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
  have h (n : ℕ) (g : G) (x : X) : f^[n] (g • x) = (σ ^ n) g • f^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf, pow_succ']
      rfl
  exact ⟨⟨f^[orderOf σ - 1], f.continuous.iterate _⟩, fun g x ↦ (h _ g x).trans (by rw [hσ]; rfl)⟩

/-- **The index and automorphisms of a finite group** (P. V. M. Blagojević, W. Lück, G. M. Ziegler,
*Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 7.1). Let `φ` be an
automorphism of a finite group `G` and let `f : X → X` be a map with `f(g x) = φ(g) f(x)`, for
instance a homotopy equivalence with this property. Then `(Bφ)^*` maps the index of `X` onto
itself. -/
theorem image_indexIdeal_eq (φ : G ≃* G) (f : C(X, X)) (hf : ∀ (g : G) x, f (g • x) = φ g • f x) :
    cohomologyRingMap (K := R) (TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap) ''
      (indexIdeal R G X) = indexIdeal R G X := by
  obtain ⟨f', hf'⟩ := exists_map_symm_smul φ f hf
  have h := congrArg SetLike.coe (indexIdeal_comap_eq (k := R) φ f hf f' hf')
  refine (congrArg _ h.symm).trans (Set.image_preimage_eq _ fun x ↦
    ⟨cohomologyRingMap (K := R) (TopCat.ofHom φ.symm.toMonoidHom.classifyingSpaceMap) x,
      DFinsupp.ext fun n ↦ ?_⟩)
  rw [cohomologyRingMap_apply, cohomologyRingMap_apply]
  exact cohomologyMap_classifyingSpaceMap_symm φ.symm (x n)

/-- **The partial indices and automorphisms of a finite group** (P. V. M. Blagojević, W. Lück,
G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 7.1).
Let `φ` be an automorphism of a finite group `G` and let `f : X → X` be a map with
`f(g x) = φ(g) f(x)`. Then `(Bφ)^*` maps the partial index `Index^r(X)` onto itself for every
`r`. -/
theorem image_partialIndexIdeal_eq [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
    (φ : G ≃ₜ* G) (f : C(X, X)) (hf : ∀ (g : G) x, f (g • x) = φ g • f x) (r : ℕ) :
    cohomologyRingMap (K := R) (TopCat.ofHom (classifyingMap (φ : G →ₜ* G))) ''
      (partialIndexIdeal R G X r) = partialIndexIdeal R G X r := by
  obtain ⟨f', hf'⟩ := exists_map_symm_smul φ.toMulEquiv f hf
  have h := congrArg SetLike.coe
    (partialIndexIdeal_comap_eq (k := R) φ f hf f' hf' r)
  refine (congrArg _ h.symm).trans (Set.image_preimage_eq _ fun x ↦
    ⟨cohomologyRingMap (K := R) (TopCat.ofHom (classifyingMap (φ.symm : G →ₜ* G))) x,
      DFinsupp.ext fun n ↦ ?_⟩)
  rw [cohomologyRingMap_apply, cohomologyRingMap_apply]
  exact cohomologyMap_classifyingMap_symm φ.symm (x n)

end SelfMaps

end TopComb.ConfigurationIndex
