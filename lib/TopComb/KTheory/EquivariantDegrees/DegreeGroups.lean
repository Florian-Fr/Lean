module

public import TopComb.BurnsideRing.CartanContinuousHomotopy
public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges
public import TopComb.TransformationGroups.SigmaSpaceAdjunction

/-!
# The groups `K_G^{-n}(X, A)` of a finite group and their splitting

Let `G` be a finite group. For a pointed `G`-space `Y` the reduced group `K̃_G(Y)` is the kernel of
the restriction `K_G(Y) → K_G(pt)` to the base point. It is a module over the representation ring
`R(G)`. For a pair `(X, A)` of `G`-spaces let `X/A` be the pointed `G`-space obtained from `X` by
collapsing `A` to the base point; for `A = ∅` a disjoint base point is added. The groups in degree
`-n`, `n ≥ 0`, are defined by suspension, `K_G^{-n}(X, A) = K̃_G(Sⁿ ∧ X/A)`, with the trivial action
on `Sⁿ`.

* `reducedContinuousK Y`, `reducedKMap f`: the `R(G)`-modules `K̃_G(Y)` and the induced maps, with
  homotopy invariance `reducedKMap_homotopic`.
* `suspendedPair n P`: the pointed `G`-space `Sⁿ ∧ X/A` of a pair `P = (X, A)`; it is a compact
  Hausdorff space if `X` is one and `A` is closed.
* `degreeK n P`, `degreeKMap n f`: the `R(G)`-modules `K_G^{-n}(X, A)` and the induced maps.
* `cartanProductEquiv_map`: the splitting of `M_(p)` for an `R(G)`-module `M` is natural for
  `A(G)`-linear maps. In particular it is natural for the maps of the groups `K_G^{-n}(X, A)`
  (`degreeKCartanEquiv_natural`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.21), p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped unitInterval

universe u v w

namespace TopComb

open BurnsideRing PointedGSpace

/-! ### Pullback as a homomorphism of `R(G)`-algebras -/

namespace BurnsideRing

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

/-- The pullback homomorphism `K_G(Y) → K_G(X)` as a homomorphism of `R(G)`-algebras. -/
def pullContinuousKAlg (f : X →[G] Y) (hf : Continuous f) :
    ContinuousK G Y →ₐ[repRing ℂ G] ContinuousK G X :=
  { pullContinuousK f hf with
    commutes' := pullContinuousK_productBundleK f hf }

theorem pullContinuousKAlg_apply (f : X →[G] Y) (hf : Continuous f) (y : ContinuousK G Y) :
    pullContinuousKAlg f hf y = pullContinuousK f hf y := rfl

theorem pullContinuousK_comp {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (f : X →[G] Y)
    (hf : Continuous f) (g : Y →[G] Z) (hg : Continuous g) (z : ContinuousK G Z) :
    pullContinuousK (g.comp f) (hg.comp hf) z = pullContinuousK f hf (pullContinuousK g hg z) := by
  suffices h : pullContinuousK (g.comp f) (hg.comp hf) =
      (pullContinuousK f hf).comp (pullContinuousK g hg) from DFunLike.congr_fun h z
  refine SplitK0.ringHom_ext fun E ↦ ?_
  rw [RingHom.comp_apply, pullContinuousK_of, pullContinuousK_of, pullContinuousK_of]
  rfl

theorem pullContinuousK_id (x : ContinuousK G X) :
    pullContinuousK (MulActionHom.id G) continuous_id x = x := by
  suffices h : pullContinuousK (MulActionHom.id G) continuous_id = RingHom.id (ContinuousK G X) from
    DFunLike.congr_fun h x
  refine SplitK0.ringHom_ext fun E ↦ ?_
  rw [pullContinuousK_of]
  rfl

end BurnsideRing

variable {G : Type u} [Group G]

/-! ### Reduced groups -/

/-- The map `pt → Y` with image the base point. -/
def baseMap (Y : PointedGSpace.{v} G) : PUnit.{1} →[G] Y :=
  ⟨fun _ ↦ Y.pt, fun g _ ↦ (Y.smul_pt g).symm⟩

/-- A morphism of pointed `G`-spaces as an equivariant map. -/
def underlyingHom {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') : Y →[G] Y' :=
  ⟨(PointedGSpace.map f).1, (PointedGSpace.map f).1.map_smul⟩

theorem continuous_underlyingHom {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    Continuous (underlyingHom f) := (PointedGSpace.map f).1.continuous

/-- The **reduced group** `K̃_G(Y)` of a pointed `G`-space `Y`: the kernel of the restriction
`K_G(Y) → K_G(pt)` to the base point. -/
def reducedContinuousK (Y : PointedGSpace.{v} G) : Submodule (repRing ℂ G) (ContinuousK G Y) :=
  LinearMap.ker (pullContinuousKAlg (baseMap Y) continuous_const).toLinearMap

theorem mem_reducedContinuousK {Y : PointedGSpace.{v} G} {y : ContinuousK G Y} :
    y ∈ reducedContinuousK Y ↔ pullContinuousK (baseMap Y) continuous_const y = 0 := Iff.rfl

/-- The homomorphism `K̃_G(Y') → K̃_G(Y)` induced by a pointed `G`-map `Y → Y'`. -/
def reducedKMap {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    reducedContinuousK Y' →ₗ[repRing ℂ G] reducedContinuousK Y :=
  (pullContinuousKAlg (underlyingHom f) (continuous_underlyingHom f)).toLinearMap.restrict
    fun y hy ↦ by
      rw [mem_reducedContinuousK] at hy ⊢
      refine (pullContinuousK_comp (baseMap Y) continuous_const _ _ y).symm.trans (Eq.trans ?_ hy)
      have h : (underlyingHom f).comp (baseMap Y) = baseMap Y' :=
        MulActionHom.ext fun _ ↦ (PointedGSpace.map f).2
      congr 1
      simp only [h]

theorem coe_reducedKMap {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') (y : reducedContinuousK Y') :
    (reducedKMap f y : ContinuousK G Y) =
      pullContinuousK (underlyingHom f) (continuous_underlyingHom f) y := rfl

theorem reducedKMap_id (Y : PointedGSpace.{v} G) : reducedKMap (𝟙 Y) = LinearMap.id :=
  LinearMap.ext fun y ↦ Subtype.ext (pullContinuousK_id y.1)

theorem reducedKMap_comp {Y Y' Y'' : PointedGSpace.{v} G} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    reducedKMap (f ≫ g) = (reducedKMap f).comp (reducedKMap g) :=
  LinearMap.ext fun y ↦ Subtype.ext (pullContinuousK_comp (underlyingHom f)
    (continuous_underlyingHom f) (underlyingHom g) (continuous_underlyingHom g) y.1)

/-- **Homotopy invariance** of the reduced groups of compact spaces. -/
theorem reducedKMap_homotopic {Y Y' : PointedGSpace.{v} G} [CompactSpace Y] {f g : Y ⟶ Y'}
    (h : Homotopic f g) : reducedKMap f = reducedKMap g := by
  obtain ⟨F, hF⟩ := h
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  let k : I → Y →[G] Y' := fun t ↦ ⟨fun x ↦ F (t, x), fun a x ↦ F.map_smul t a x⟩
  have h0 : k 0 = underlyingHom f := MulActionHom.ext fun x ↦ F.apply_zero x
  have h1 : k 1 = underlyingHom g := MulActionHom.ext fun x ↦ F.apply_one x
  have h2 := DFunLike.congr_fun (pullContinuousK_homotopy k F.continuous 0 1) y.1
  simp only [h0, h1] at h2
  exact h2

/-! ### Pairs and suspensions -/

section Pairs

variable [TopologicalSpace G]

/-- Homotopic maps of pairs induce homotopic maps of the quotients. -/
theorem _root_.TopComb.GTopPair.quotSpaceMap_homotopic {P Q : GTopPair G} {f g : P ⟶ Q}
    (h : GTopPair.GHomotopic f g) :
    Homotopic (GTopPair.quotSpaceMap f) (GTopPair.quotSpaceMap g) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := h
  let k : I → (P.quotSpace ⟶ Q.quotSpace) := fun t ↦ GTopPair.quotSpaceMap
    ⟨⟨⟨fun x ↦ F (t, x), F.continuous.comp (by fun_prop)⟩, hG t⟩, hs t⟩
  refine homotopic_mk (fun q ↦ (PointedGSpace.map (k q.1)).1 q.2)
    (AdjunctionSpace.continuous_prod_iff.2 ⟨Collapse.continuous_mk.comp F.continuous,
      continuous_const⟩) (fun z ↦ ?_) (fun z ↦ ?_)
    (fun t g z ↦ (PointedGSpace.map (k t)).1.map_smul g z) fun t ↦ (PointedGSpace.map (k t)).2
  · refine congrArg (fun k ↦ (PointedGSpace.map k).1 z) (congrArg GTopPair.quotSpaceMap ?_)
    exact GTopPair.hom_ext h0
  · refine congrArg (fun k ↦ (PointedGSpace.map k).1 z) (congrArg GTopPair.quotSpaceMap ?_)
    exact GTopPair.hom_ext h1

omit [TopologicalSpace G] in
/-- Suspensions of homotopic maps are homotopic. -/
theorem _root_.TopComb.PointedGSpace.Homotopic.suspension_map (V : Type) [NormedAddCommGroup V]
    [DistribMulAction G V] {Y Y' : PointedGSpace.{v} G} {f g : Y ⟶ Y'} (h : Homotopic f g) :
    Homotopic ((suspension V).map f) ((suspension V).map g) := by
  obtain ⟨F, hF⟩ := h
  let k : I → (Y ⟶ Y') := fun t ↦
    ⟨⟨⟨fun x ↦ F (t, x), F.continuous.comp (by fun_prop)⟩, F.map_smul t⟩, hF t⟩
  refine homotopic_mk (fun q ↦ (PointedGSpace.map ((suspension V).map (k q.1))).1 q.2)
    (AdjunctionSpace.continuous_prod_iff.2 ⟨?_, continuous_const⟩) (fun z ↦ ?_) (fun z ↦ ?_)
    (fun t g z ↦ (PointedGSpace.map ((suspension V).map (k t))).1.map_smul g z)
    fun t ↦ (PointedGSpace.map ((suspension V).map (k t))).2
  · have h1 : Continuous fun q : I × (OnePoint V × Y) ↦ (q.2.1, F (q.1, q.2.2)) := by fun_prop
    exact Collapse.continuous_mk.comp h1
  · refine congrArg (fun k ↦ (PointedGSpace.map ((suspension V).map k)).1 z) ?_
    exact hom_ext_apply F.apply_zero
  · refine congrArg (fun k ↦ (PointedGSpace.map ((suspension V).map k)).1 z) ?_
    exact hom_ext_apply F.apply_one

instance compactSpace_quotSpace (P : GTopPair G) [CompactSpace P.carrier] :
    CompactSpace P.quotSpace := by
  have h : Function.Surjective (Sum.elim (Collapse.mk P.sub) fun _ : Unit ↦ Collapse.pt P.sub) :=
    fun z ↦ by
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
  exact h.compactSpace (Collapse.continuous_mk.sumElim continuous_const)

/-- If `X` is a compact Hausdorff space and `A` is closed, then `X/A` is a Hausdorff space. -/
theorem t2Space_quotSpace (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
    (hP : IsClosed (P.sub : Set P.carrier)) : T2Space P.quotSpace :=
  AdjunctionSpace.t2Space hP continuous_const

variable (n : ℕ)

/-- The space `Sⁿ ∧ X/A`. -/
abbrev suspendedPair (P : GTopPair G) : PointedGSpace.{u} G :=
  (suspension (TrivialRep G n)).obj P.quotSpace

/-- The map `Sⁿ ∧ X/A → Sⁿ ∧ X'/A'` of a map of pairs. -/
abbrev suspendedPairMap {P Q : GTopPair G} (f : P ⟶ Q) : suspendedPair n P ⟶ suspendedPair n Q :=
  (suspension (TrivialRep G n)).map (GTopPair.quotSpaceMap f)

instance compactSpace_suspendedPair (P : GTopPair G) [CompactSpace P.carrier] :
    CompactSpace (suspendedPair n P) :=
  compactSpace_repSuspension (TrivialRep G n) P.quotSpace.smul_pt

theorem t2Space_suspendedPair (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
    (hP : IsClosed (P.sub : Set P.carrier)) : T2Space (suspendedPair n P) :=
  have := t2Space_quotSpace P hP
  Smash.t2Space _ _

/-- **The groups `K_G^{-n}(X, A) = K̃_G(Sⁿ ∧ X/A)`** as modules over `R(G)`. The groups
`K_G^{-n}(X)` are given by the pairs `(X, ∅)`, `GTopPair.ofSpace X`. -/
abbrev degreeK (P : GTopPair G) : Submodule (repRing ℂ G) (ContinuousK G (suspendedPair n P)) :=
  reducedContinuousK (suspendedPair n P)

/-- The homomorphism `K_G^{-n}(X', A') → K_G^{-n}(X, A)` induced by a `G`-map of pairs. -/
def degreeKMap {P Q : GTopPair G} (f : P ⟶ Q) : degreeK n Q →ₗ[repRing ℂ G] degreeK n P :=
  reducedKMap (suspendedPairMap n f)

theorem degreeKMap_id (P : GTopPair G) : degreeKMap n (𝟙 P) = LinearMap.id := by
  rw [degreeKMap, suspendedPairMap, GTopPair.quotSpaceMap_id, CategoryTheory.Functor.map_id,
    reducedKMap_id]

theorem degreeKMap_comp {P Q R : GTopPair G} (f : P ⟶ Q) (g : Q ⟶ R) :
    degreeKMap n (f ≫ g) = (degreeKMap n f).comp (degreeKMap n g) := by
  rw [degreeKMap, suspendedPairMap, GTopPair.quotSpaceMap_comp, Functor.map_comp, reducedKMap_comp]
  rfl

/-- Homotopic maps of compact pairs induce the same homomorphism. -/
theorem degreeKMap_homotopic {P Q : GTopPair G} [CompactSpace P.carrier] {f g : P ⟶ Q}
    (h : GTopPair.GHomotopic f g) : degreeKMap n f = degreeKMap n g :=
  reducedKMap_homotopic ((GTopPair.quotSpaceMap_homotopic h).suspension_map _)

end Pairs

/-! ### The splitting -/

section Splitting

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- The splitting of the localization of an `R(G)`-module is natural for `A(G)`-linear maps. -/
theorem cartanProductEquiv_map {M N : Type*} [AddCommGroup M] [Module (BurnsideRing G) M]
    [Module (repRing ℂ G) M] [IsScalarTower (BurnsideRing G) (repRing ℂ G) M] [AddCommGroup N]
    [Module (BurnsideRing G) N] [Module (repRing ℂ G) N]
    [IsScalarTower (BurnsideRing G) (repRing ℂ G) N] (f : M →ₗ[BurnsideRing G] N)
    (x : LocalizedModule (pSubmonoid G p) M) (i : RegularCartanClass G p) :
    cartanProductEquiv N ℂ p (LocalizedModule.map _ f x) i =
      LocalizedModule.map _ f (cartanProductEquiv M ℂ p x i) :=
  pToCartan_natural M f x i

variable [TopologicalSpace G] (p n)

/-- **The splitting of `K_G^{-n}(X, A)_(p)`** into the localizations at the prime ideals `q(H, p)`
of the `p`-regular Cartan subgroups `H`, up to conjugation. -/
def degreeKCartanEquiv (n : ℕ) (P : GTopPair G) :
    LocalizedModule (pSubmonoid G p) (degreeK n P) ≃ₗ[BurnsideRing G]
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (degreeK n P) :=
  cartanProductEquiv (degreeK n P) ℂ p

variable {p}

theorem degreeKCartanEquiv_natural (n : ℕ) {P Q : GTopPair G} (f : P ⟶ Q)
    (y : LocalizedModule (pSubmonoid G p) (degreeK n Q)) (i : RegularCartanClass G p) :
    degreeKCartanEquiv p n P (LocalizedModule.map _
        ((degreeKMap n f).restrictScalars (BurnsideRing G)) y) i =
      LocalizedModule.map _ ((degreeKMap n f).restrictScalars (BurnsideRing G))
        (degreeKCartanEquiv p n Q y i) :=
  cartanProductEquiv_map _ y i

end Splitting

end TopComb
