module

public import TopComb.EquivariantHomotopy.StablePairs.StableExcision
public import TopComb.EquivariantHomotopy.FamilyHomology.Theory
public import TopComb.EquivariantHomotopy.PairTheories.RelativeGroups

/-!
# The homology theory on pairs defined by a theory on pointed `G`-spaces

Let `T` be an unstable equivariant homology theory on the category of all pointed `G`-spaces. For a
pair `(X, A)` of `G`-spaces one defines `h_n(X, A) = T_n(C(A⁺ → X⁺))`. If `T` satisfies excision for
the mapping cones (`TopComb.UnstableHomologyTheory.IsConeExcisive`), these groups form an
equivariant homology theory on the pairs of `G`-spaces
(`TopComb.UnstableHomologyTheory.pairTheory`).

* `TopComb.UnstableHomologyTheory.pairSpaceEquiv`: `T_n(X⁺) ≅ h_n(X, ∅)`;
* `TopComb.UnstableHomologyTheory.pairQuotEquiv`: `h_n(X, A) ≅ T_n(X/A)` if `A ⊆ X` is a closed
  `G`-cofibration;
* `TopComb.UnstableHomologyTheory.isAdditive_pairTheory`: the theory is additive if `T` is;
* `TopComb.UnstableHomologyTheory.Transformation.pairHom`: natural transformations;
* `TopComb.stablePairTheory`: for a finite group `G` and a compact Hausdorff pointed `G`-space `K`
  the groups `ω_nᴳ(K; C(A⁺ → X⁺))` form an additive homology theory on pairs.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 146 and 150.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe u v w

namespace TopComb

open PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The mapping cone of a pair with empty subspace -/

namespace StablePairs

section

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The map `X⁺ → C(∅⁺ → X⁺)`. -/
def spaceToCone : (addBasepoint X : PointedGSpace.{u} G) ⟶ (ofSpace X : GTopPair G).coneSpace :=
  coneIncl (ofSpace X : GTopPair G).plusIncl

/-- The map `C(∅⁺ → X⁺) → X⁺`. -/
def coneToSpace : (ofSpace X : GTopPair G).coneSpace ⟶ (addBasepoint X : PointedGSpace.{u} G) :=
  MappingCone.desc _ (map (ofSpace X : GTopPair G).plusIncl) (fun _ _ ↦ Sum.inr ())
    (fun y ↦ (y : AddBasepoint X)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by rintro (a | a); exacts [a.2.elim, rfl]) continuous_const continuous_id (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl

theorem spaceToCone_comp_coneToSpace :
    spaceToCone X ≫ coneToSpace X = 𝟙 (addBasepoint X : PointedGSpace.{u} G) :=
  hom_ext_apply fun _ ↦ rfl

theorem coneToSpace_comp_spaceToCone :
    coneToSpace X ≫ spaceToCone X = 𝟙 (ofSpace X : GTopPair G).coneSpace :=
  cone_hom_ext _ (fun x t ↦ by
    rcases x with x | x
    · exact x.2.elim
    · exact (conePoint_pt (ofSpace X : GTopPair G).plusIncl t).symm) fun _ ↦ rfl

variable {X} in
theorem spaceToCone_naturality {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y) :
    plusHom f ≫ spaceToCone Y = spaceToCone X ≫ coneSpaceMap (ofMap f) :=
  hom_ext_apply fun _ ↦ rfl

end

/-- The map `X⁺ → C(∅⁺ → X⁺) → C(A⁺ → X⁺)` of a pair is the canonical one. -/
theorem spaceToCone_comp_toPair (P : GTopPair G) :
    spaceToCone P.carrier ≫ coneSpaceMap (toPair P) = coneIncl P.plusIncl :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

end StablePairs

namespace UnstableHomologyTheory

open StablePairs

/-- All pointed `G`-spaces, as the objects of a full subcategory. -/
abbrev topObj (X : PointedGSpace.{u} G) :
    (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory := ⟨X, trivial⟩

/-- A pointed `G`-map as a morphism of the full subcategory of all pointed `G`-spaces. -/
abbrev topHom {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) : topObj X ⟶ topObj Y :=
  ObjectProperty.homMk f

variable (T : UnstableHomologyTheory.{u, u, w} (⊤ : ObjectProperty (PointedGSpace.{u} G)))

/-- **Excision for the mapping cones of pairs**: if `S` is a `G`-subspace of `X` and the closure of
`X ∖ S` is contained in the interior of `A`, the map `C((S ∩ A)⁺ → S⁺) → C(A⁺ → X⁺)` induces
isomorphisms. -/
def IsConeExcisive : Prop :=
  ∀ (n : ℤ) (P : GTopPair G) (S : SubMulAction G P.carrier),
    closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
      Function.Bijective (T.ind n (topHom (coneSpaceMap (withinToPair S P.sub : _ ⟶ P))))

/-! ### The groups of a pair -/

section Groups

variable (n : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The groups of a space**: `T_n(X⁺) ≅ T_n(C(∅⁺ → X⁺))`. -/
def pairSpaceEquiv :
    (T.h n).obj (topObj (addBasepoint X)) ≃+ (T.h n).obj (topObj (ofSpace X).coneSpace) :=
  T.indEquiv n (topHom (spaceToCone X)) (topHom (coneToSpace X))
    (.of_eq (spaceToCone_comp_coneToSpace X)) (.of_eq (coneToSpace_comp_spaceToCone X))

theorem pairSpaceEquiv_apply (x : (T.h n).obj (topObj (addBasepoint X))) :
    T.pairSpaceEquiv n X x = T.ind n (topHom (spaceToCone X)) x := rfl

variable {X}

theorem pairSpaceEquiv_naturality {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y) (x : (T.h n).obj (topObj (addBasepoint X))) :
    T.pairSpaceEquiv n Y (T.ind n (topHom (plusHom f)) x) =
      T.ind n (topHom (coneSpaceMap (ofMap f))) (T.pairSpaceEquiv n X x) := by
  rw [pairSpaceEquiv_apply, pairSpaceEquiv_apply, ← ind_comp, ← ind_comp]
  exact congrArg (fun k ↦ T.ind n k x) (ObjectProperty.hom_ext _ (spaceToCone_naturality f))

variable (P : GTopPair G)

/-- The inclusion `A⁺ → X⁺`. -/
abbrev inclPlus : topObj (addBasepoint P.sub : PointedGSpace.{u} G) ⟶
    topObj (addBasepoint P.carrier) := topHom P.plusIncl

/-- The boundary map `T_{n+1}(C(A⁺ → X⁺)) → T_n(A⁺)`. -/
def pairBoundary : (T.h (n + 1)).obj (topObj P.coneSpace) →+
    (T.h n).obj (topObj (addBasepoint P.sub)) :=
  T.boundary isConeStable_top (inclPlus P) n

theorem ind_toPair (x : (T.h n).obj (topObj (addBasepoint P.carrier))) :
    T.ind n (topHom (coneSpaceMap (toPair P))) (T.pairSpaceEquiv n P.carrier x) =
      T.ind n (isConeStable_top.inclHom (inclPlus P)) x := by
  rw [pairSpaceEquiv_apply, ← ind_comp]
  exact congrArg (fun k ↦ T.ind n k x) (ObjectProperty.hom_ext _ (spaceToCone_comp_toPair P))

theorem ind_fromSub (x : (T.h n).obj (topObj (addBasepoint P.sub))) :
    T.ind n (topHom (coneSpaceMap (fromSub P))) (T.pairSpaceEquiv n P.sub x) =
      T.pairSpaceEquiv n P.carrier (T.ind n (inclPlus P) x) :=
  (T.pairSpaceEquiv_naturality n (inclMap P.sub) x).symm

theorem pairBoundary_naturality {P Q : GTopPair G} (f : P ⟶ Q)
    (z : (T.h (n + 1)).obj (topObj P.coneSpace)) :
    T.pairBoundary n Q (T.ind (n + 1) (topHom (coneSpaceMap f)) z) =
      T.ind n (topHom (plusHom (subMap f))) (T.pairBoundary n P z) :=
  T.boundary_naturality isConeStable_top (inclPlus P) (inclPlus Q) (topHom (plusHom (subMap f)))
    (topHom (plusHom f.toMap)) (plusIncl_naturality f) n z

end Groups

/-- **The homology theory on pairs** `h_n(X, A) = T_n(C(A⁺ → X⁺))` defined by an unstable theory `T`
on the pointed `G`-spaces which satisfies excision for the mapping cones. The connecting
homomorphism is the boundary map `T_{n+1}(C(A⁺ → X⁺)) → T_n(A⁺) ≅ h_n(A, ∅)`. -/
def pairTheory (hT : T.IsConeExcisive) : GHomologyTheory.{w} G where
  h n :=
    { obj := fun P ↦ (T.h n).obj (topObj P.coneSpace)
      map := fun f ↦ (T.h n).map (topHom (coneSpaceMap f))
      map_id := fun P ↦ (congrArg (fun k ↦ (T.h n).map (topHom k)) coneSpaceMap_id).trans
        ((T.h n).map_id _)
      map_comp := fun f g ↦
        (congrArg (fun k ↦ (T.h n).map (topHom k)) (coneSpaceMap_comp f g)).trans
        ((T.h n).map_comp (topHom (coneSpaceMap f)) (topHom (coneSpaceMap g))) }
  δ n :=
    { app := fun P ↦ AddCommGrpCat.ofHom
        ((T.pairSpaceEquiv n P.sub).toAddMonoidHom.comp (T.pairBoundary n P))
      naturality := fun P Q f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        (congrArg (T.pairSpaceEquiv n Q.sub) (T.pairBoundary_naturality n f z)).trans
          (T.pairSpaceEquiv_naturality n (subMap f) _)) }
  exact_sub n P := by
    intro y
    obtain ⟨x, rfl⟩ := (T.pairSpaceEquiv n P.sub).surjective y
    change T.ind n (topHom (coneSpaceMap (fromSub P))) (T.pairSpaceEquiv n P.sub x) = 0 ↔
      ∃ z, T.pairSpaceEquiv n P.sub (T.pairBoundary n P z) = T.pairSpaceEquiv n P.sub x
    rw [ind_fromSub, EmbeddingLike.map_eq_zero_iff]
    refine (T.exact_boundary_ind isConeStable_top (inclPlus P) n x).trans ?_
    exact exists_congr fun z ↦ (T.pairSpaceEquiv n P.sub).injective.eq_iff.symm
  exact_space n P := by
    intro y
    obtain ⟨x, rfl⟩ := (T.pairSpaceEquiv n P.carrier).surjective y
    change T.ind n (topHom (coneSpaceMap (toPair P))) (T.pairSpaceEquiv n P.carrier x) = 0 ↔
      ∃ z, T.ind n (topHom (coneSpaceMap (fromSub P))) z = T.pairSpaceEquiv n P.carrier x
    rw [ind_toPair]
    refine (T.exact_ind_incl isConeStable_top (inclPlus P) n x).trans ?_
    refine Iff.trans ?_ (T.pairSpaceEquiv n P.sub).surjective.exists.symm
    refine exists_congr fun z ↦ ?_
    rw [ind_fromSub, EmbeddingLike.apply_eq_iff_eq]
  exact_pair n P := by
    intro z
    change T.pairSpaceEquiv n P.sub (T.pairBoundary n P z) = 0 ↔
      ∃ y, T.ind (n + 1) (topHom (coneSpaceMap (toPair P))) y = z
    rw [EmbeddingLike.map_eq_zero_iff]
    refine (T.exact_incl_boundary isConeStable_top (inclPlus P) n z).trans ?_
    refine Iff.trans ?_ (T.pairSpaceEquiv (n + 1) P.carrier).surjective.exists.symm
    exact exists_congr fun x ↦ Iff.of_eq (congrArg (· = z) (T.ind_toPair (n + 1) P x).symm)
  homotopy n P Q f₀ f₁ h := T.homotopy_invariance n _ _ (coneSpaceMap_homotopic h)
  excision n P S h := hT n P S h

variable {T} (hT : T.IsConeExcisive)

theorem pairTheory_map (n : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) :
    (T.pairTheory hT).map n f = T.ind n (topHom (coneSpaceMap f)) := rfl

theorem pairTheory_d (n : ℤ) (P : GTopPair G) (z : (T.h (n + 1)).obj (topObj P.coneSpace)) :
    (T.pairTheory hT).d n P z = T.pairSpaceEquiv n P.sub (T.pairBoundary n P z) := rfl

variable (T) in
/-- **The groups of a cofibration**: if `A ⊆ X` is a closed `G`-cofibration, the group `h_n(X, A)`
is isomorphic to `T_n(X/A)`. -/
def pairQuotEquiv (n : ℤ) (P : GTopPair G) (hP : IsGCofibration G (P.sub : Set P.carrier)) :
    (T.h n).obj (topObj P.coneSpace) ≃+ (T.h n).obj (topObj P.quotSpace) :=
  AddEquiv.ofBijective (T.ind n (topHom P.coneToQuot)) (by
    obtain ⟨r, h, h'⟩ := P.exists_coneToQuot_inverse hP
    exact (T.indEquiv n (topHom P.coneToQuot) (topHom r) h h').bijective)

theorem pairQuotEquiv_naturality (n : ℤ) {P Q : GTopPair G} (f : P ⟶ Q)
    (hP : IsGCofibration G (P.sub : Set P.carrier)) (hQ : IsGCofibration G (Q.sub : Set Q.carrier))
    (z : (T.h n).obj (topObj P.coneSpace)) :
    T.pairQuotEquiv n Q hQ (T.ind n (topHom (coneSpaceMap f)) z) =
      T.ind n (topHom (quotSpaceMap f)) (T.pairQuotEquiv n P hP z) := by
  change T.ind n (topHom Q.coneToQuot) _ = T.ind n _ (T.ind n (topHom P.coneToQuot) z)
  rw [← ind_comp, ← ind_comp]
  exact congrArg (fun k ↦ T.ind n k z) (ObjectProperty.hom_ext _ (coneToQuot_naturality f))

/-! ### Additivity -/

section Additivity

variable {J : Type u} (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]

/-- The map `⋁ X_j⁺ → (⨿ X_j)⁺`. -/
def wedgeToSigma : wedge (fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G)) ⟶
    addBasepoint (Σ j, X j) :=
  wedgeDesc fun j ↦ plusHom ⟨⟨Sigma.mk j, continuous_sigmaMk⟩, fun _ _ ↦ rfl⟩

/-- The map `(⨿ X_j)⁺ → ⋁ X_j⁺`. -/
def sigmaToPlusWedge : (addBasepoint (Σ j, X j) : PointedGSpace.{u} G) ⟶
    wedge (fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G)) :=
  ⟨⟨⟨Sum.elim (fun p ↦ (map (wedgeIncl (fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G))
      p.1)).1 (Sum.inl p.2)) fun _ ↦ PointedGSpace.pt _,
      (continuous_sigma fun j ↦ (map (wedgeIncl (fun j ↦ (addBasepoint (X j) :
        PointedGSpace.{u} G)) j)).1.continuous.comp continuous_inl).sumElim continuous_const⟩,
    fun g x ↦ by
      rcases x with x | x
      · exact (map (wedgeIncl (fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G))
          x.1)).1.map_smul g (Sum.inl x.2)
      · exact (PointedGSpace.smul_pt _ g).symm⟩, rfl⟩

omit [TopologicalSpace G] in
theorem sigmaToPlusWedge_comp_wedgeToSigma :
    sigmaToPlusWedge X ≫ wedgeToSigma X = 𝟙 (addBasepoint (Σ j, X j) : PointedGSpace.{u} G) :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

omit [TopologicalSpace G] in
theorem wedgeToSigma_comp_sigmaToPlusWedge : wedgeToSigma X ≫ sigmaToPlusWedge X =
    𝟙 (wedge fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G)) :=
  hom_ext_apply fun z ↦ by
    induction z using Collapse.induction with
    | hmk p =>
      obtain ⟨j, x | x⟩ := p
      · rfl
      · exact (map (wedgeIncl (fun j ↦ (addBasepoint (X j) : PointedGSpace.{u} G)) j)).2.symm
    | hpt => rfl

end Additivity

/-- **Additivity**: if `T` takes wedges to direct sums, the theory on pairs takes disjoint unions of
`G`-spaces to direct sums. -/
theorem isAdditive_pairTheory (h : T.IsAdditive) : (T.pairTheory hT).IsAdditive := by
  classical
  intro n J X _ _ _
  have h1 := h n J (fun j ↦ topObj (addBasepoint (X j))) trivial
  let a : ∀ j, (T.h n).obj (topObj (addBasepoint (X j))) ≃+
      (T.h n).obj (topObj (ofSpace (X j) : GTopPair G).coneSpace) :=
    fun j ↦ T.pairSpaceEquiv n (X j)
  let b := (T.indEquiv n (topHom (wedgeToSigma (G := G) X)) (topHom (sigmaToPlusWedge X))
    (.of_eq (wedgeToSigma_comp_sigmaToPlusWedge X))
      (.of_eq (sigmaToPlusWedge_comp_wedgeToSigma X))).trans (T.pairSpaceEquiv n (Σ j, X j))
  let D := DirectSum.toAddMonoid (β := fun j ↦ (T.h n).obj
    (topObj (ofSpace (X j) : GTopPair G).coneSpace)) fun j ↦
      (T.pairTheory hT).map n (GHomologyTheory.sigmaIncl X j)
  refine (Function.Bijective.of_comp_iff D (DFinsupp.mapRange.addEquiv a).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mp (b.bijective.comp h1)
  refine DFunLike.congr_fun (f := b.toAddMonoidHom.comp (DirectSum.toAddMonoid
    (β := fun j ↦ (T.h n).obj (topObj (addBasepoint (X j)))) _)) (g := D.comp
      (DFinsupp.mapRange.addEquiv a).toAddMonoidHom) (DirectSum.addHom_ext fun j y ↦ ?_) x
  have h2 : (DFinsupp.mapRange.addEquiv a) (DirectSum.of (fun j ↦ (T.h n).obj
      (topObj (addBasepoint (X j)))) j y) = DirectSum.of (fun j ↦ (T.h n).obj
        (topObj (ofSpace (X j) : GTopPair G).coneSpace)) j (a j y) :=
    DFinsupp.mapRange_single (hf := fun j ↦ (a j).map_zero)
  refine (congrArg b (DirectSum.toAddMonoid_of (β := fun j ↦ (T.h n).obj
    (topObj (addBasepoint (X j)))) _ j y)).trans
    (Eq.trans ?_ (congrArg D h2).symm)
  refine Eq.trans ?_ (DirectSum.toAddMonoid_of (β := fun j ↦ (T.h n).obj
    (topObj (ofSpace (X j) : GTopPair G).coneSpace)) _ j (a j y)).symm
  refine Eq.trans ?_ (T.pairSpaceEquiv_naturality n (⟨⟨Sigma.mk j, continuous_sigmaMk⟩,
    fun _ _ ↦ rfl⟩ : EquivariantMap G (X j) (Σ j, X j)) y)
  refine congrArg (T.pairSpaceEquiv n (Σ j, X j)) ?_
  refine (T.ind_comp n _ _ y).symm.trans ?_
  exact congrArg (fun k ↦ T.ind n k y) (ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeDesc _ j))

/-! ### Natural transformations -/

/-- **A natural transformation of theories on pointed `G`-spaces induces a natural transformation of
the theories on pairs.** -/
def Transformation.pairHom {S T : UnstableHomologyTheory.{u, u, w} (⊤ : ObjectProperty
    (PointedGSpace.{u} G))} (t : Transformation S T) (hS : S.IsConeExcisive)
    (hT : T.IsConeExcisive) : GHomologyTheory.Hom (S.pairTheory hS) (T.pairTheory hT) where
  app n :=
    { app := fun P ↦ AddCommGrpCat.ofHom (t.t n (topObj P.coneSpace))
      naturality := fun P Q f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        t.naturality n (topHom (coneSpaceMap f)) z) }
  comm n P := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    change T.pairSpaceEquiv n P.sub (T.pairBoundary n P (t.t (n + 1) _ z)) =
      t.t n _ (S.pairSpaceEquiv n P.sub (S.pairBoundary n P z))
    rw [pairSpaceEquiv_apply, pairSpaceEquiv_apply, t.naturality]
    exact congrArg _ (t.boundary_comm isConeStable_top (inclPlus P) n z).symm)

end UnstableHomologyTheory

/-! ### The stable groups -/

section Stable

open UnstableHomologyTheory StablePairs

variable [Finite G] [DiscreteTopology G] (K : PointedGSpace.{u} G) [CompactSpace K] [T2Space K]
  [ContinuousConstSMul G K]

/-- **The stable groups of the mapping cones satisfy excision**, for a finite group `G` and a
compact Hausdorff pointed `G`-space `K`. -/
theorem isConeExcisive_stableHomotopyHomology :
    (stableHomotopyHomology (⊤ : ObjectProperty (PointedGSpace.{u} G)) K).IsConeExcisive :=
  fun n _ _ h ↦ bijective_stableHomotopyHomology h K n

/-- **The stable equivariant homotopy groups of pairs** `ω_nᴳ(K; (X, A)) = ω_nᴳ(K; C(A⁺ → X⁺))`,
`n ∈ ℤ`, as a homology theory on all pairs of `G`-spaces, for a finite group `G`. -/
def stablePairTheory : GHomologyTheory.{u} G :=
  (stableHomotopyHomology ⊤ K).pairTheory (isConeExcisive_stableHomotopyHomology K)

theorem isAdditive_stablePairTheory : (stablePairTheory K).IsAdditive :=
  isAdditive_pairTheory _ (isAdditive_stableHomotopyHomology K)

end Stable

end TopComb
