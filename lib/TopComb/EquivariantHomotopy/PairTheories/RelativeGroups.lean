module

public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients

/-!
# The relative groups `h_n(X, A) = h̃_n(X/A)` of a homology theory on pointed `G`-spaces

Let `h̃` be an unstable equivariant homology theory on a class `C` of pointed `G`-spaces which is
closed under suspensions and mapping cones. For a pair `(X, A)` with a closed `G`-cofibration
`A ⊆ X`, for instance a `G`-complex and a subcomplex, let `h_n(X, A) = h̃_n(X/A)` (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 146); thus `h_n(X) = h_n(X, ∅) = h̃_n(X⁺)`.

* `TopComb.UnstableHomologyTheory.relBoundary`: the boundary map `h_{n+1}(X, A) → h_n(A)`;
* `exact_relInclusion_relProjection`, `exact_relProjection_relBoundary`,
  `exact_relBoundary_relInclusion`: the long exact sequence of the pair;
* `relBoundary_naturality`, `relMap_eq_of_gHomotopic`: naturality and homotopy invariance;
* `bijective_relMap_excision`: excision for closed subspaces `S`, `A` with `S ∪ A = X`;
* `Transformation.relBoundary_comm`: natural transformations commute with the boundary maps.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u w w'

namespace TopComb

open PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The quotients of the pairs `(X, ∅)` -/

namespace GTopPair

/-- The pointed `G`-map `X⁺ → X/A`. -/
def plusToQuot (P : GTopPair G) : (addBasepoint P.carrier : PointedGSpace.{u} G) ⟶ P.quotSpace :=
  coneIncl P.plusIncl ≫ P.coneToQuot

theorem plusToQuot_inl (P : GTopPair G) (x : P.carrier) :
    (map P.plusToQuot).1 (Sum.inl x) = Collapse.mk P.sub x := rfl

theorem plusToQuot_naturality {P Q : GTopPair G} (f : P ⟶ Q) :
    plusHom f.toMap ≫ Q.plusToQuot = P.plusToQuot ≫ quotSpaceMap f :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

/-- **Excision for quotients**: if `S` and `A` are closed `G`-subspaces of `X` with `S ∪ A = X`,
then `S/(S ∩ A) → X/A` is an isomorphism of pointed `G`-spaces. -/
theorem isIso_quotSpaceMap_withinToPair (P : GTopPair G) (S : SubMulAction G P.carrier)
    (hS : IsClosed (S : Set P.carrier)) (hA : IsClosed (P.sub : Set P.carrier))
    (hSA : ∀ x, x ∈ S ∨ x ∈ P.sub) : IsIso (quotSpaceMap (withinToPair S P.sub)) := by
  classical
  let Q := within S P.sub
  let r₀ : P.carrier → Collapse Q.sub := fun x ↦
    if hx : x ∈ S then Collapse.mk Q.sub ⟨x, hx⟩ else Collapse.pt Q.sub
  have h1 : ∀ x (hx : x ∈ S), r₀ x = Collapse.mk Q.sub ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  have h2 : ∀ x ∈ P.sub, r₀ x = Collapse.pt Q.sub := fun x hx ↦ by
    by_cases hx' : x ∈ S
    · exact (h1 x hx').trans (Collapse.mk_of_mem (E := Q.sub) (x := ⟨x, hx'⟩) hx)
    · exact dite_eq_right hx'
  have hr : Continuous r₀ := by
    rw [← continuousOn_univ, show (univ : Set P.carrier) =
      (S : Set P.carrier) ∪ (P.sub : Set P.carrier) from
      (eq_univ_of_forall hSA).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS hA
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (Collapse.continuous_mk (E := Q.sub)).congr fun x ↦ (h1 x.1 x.2).symm
    · exact continuousOn_const.congr h2
  have hG : ∀ (g : G) x, r₀ (g • x) = g • r₀ x := fun g x ↦ by
    by_cases hx : x ∈ S
    · rw [h1 x hx, h1 (g • x) (S.smul_mem g hx)]
      rfl
    · have hx' := (hSA x).resolve_left hx
      rw [h2 x hx', h2 _ (P.sub.smul_mem g hx'), Collapse.smul_pt]
  refine ⟨⟨Collapse.descendEquivariant (E := P.sub) ⟨⟨r₀, hr⟩, hG⟩ Collapse.smul_pt h2, rfl⟩,
    hom_ext_apply fun z ↦ ?_, hom_ext_apply fun z ↦ ?_⟩
  · induction z using Collapse.induction with
    | hmk x => exact h1 x.1 x.2
    | hpt => rfl
  · induction z using Collapse.induction with
    | hmk x =>
      rcases hSA x with hx | hx
      · exact congrArg (map (quotSpaceMap (withinToPair S P.sub))).1 (h1 x hx)
      · exact (congrArg (map (quotSpaceMap (withinToPair S P.sub))).1 (h2 x hx)).trans
          (Collapse.mk_of_mem hx).symm
    | hpt => rfl

end GTopPair

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The pairs `(X, A)` for which the relative groups of a theory on the class `C` are defined:
`A ⊆ X` is a closed `G`-cofibration, and `A⁺`, `X⁺` and `X/A` belong to `C`. -/
structure IsPairOf (C : ObjectProperty (PointedGSpace.{u} G)) (P : GTopPair G) : Prop where
  isGCofibration : IsGCofibration G (P.sub : Set P.carrier)
  sub : C (addBasepoint P.sub)
  space : C (addBasepoint P.carrier)
  quot : C P.quotSpace

namespace UnstableHomologyTheory

variable (T : UnstableHomologyTheory.{u, u, w} C)

/-- The group `h_n(X) = h̃_n(X⁺)` of a `G`-space `X`. -/
abbrev AbsGroup (n : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    (hX : C (addBasepoint X)) : Type w := (T.h n).obj ⟨_, hX⟩

/-- **The relative group** `h_n(X, A) = h̃_n(X/A)` (T. tom Dieck, *Transformation Groups*,
p. 146). -/
abbrev RelGroup (n : ℤ) (P : GTopPair G) (hP : IsPairOf C P) : Type w := (T.h n).obj ⟨_, hP.quot⟩

variable {P Q : GTopPair G} (hP : IsPairOf C P) (hQ : IsPairOf C Q)

/-- The homomorphism `h_n(X, A) → h_n(Y, B)` of a map of pairs. -/
def relMap (n : ℤ) (f : P ⟶ Q) : T.RelGroup n P hP →+ T.RelGroup n Q hQ :=
  T.ind n (ObjectProperty.homMk (quotSpaceMap f))

/-- The homomorphism `h_n(X) → h_n(Y)` of a `G`-map. -/
def absMap (n : ℤ) {X Y : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (hX : C (addBasepoint X)) (hY : C (addBasepoint Y)) (f : EquivariantMap G X Y) :
    T.AbsGroup n X hX →+ T.AbsGroup n Y hY :=
  T.ind n (ObjectProperty.homMk (plusHom f))

/-- The homomorphism `h_n(A) → h_n(X)` of the inclusion. -/
def relInclusion (n : ℤ) : T.AbsGroup n P.sub hP.sub →+ T.AbsGroup n P.carrier hP.space :=
  T.absMap n hP.sub hP.space (inclMap P.sub)

/-- The homomorphism `h_n(X) → h_n(X, A)`. -/
def relProjection (n : ℤ) : T.AbsGroup n P.carrier hP.space →+ T.RelGroup n P hP :=
  T.ind n (ObjectProperty.homMk P.plusToQuot)

variable (hC : IsConeStable C)

/-- The inclusion `A⁺ → X⁺` as a morphism of `C`. -/
abbrev _root_.TopComb.IsPairOf.incl :
    (⟨_, hP.sub⟩ : C.FullSubcategory) ⟶ ⟨_, hP.space⟩ := ObjectProperty.homMk P.plusIncl

/-- The collapse `C(A⁺ → X⁺) → X/A` as a morphism of `C`. -/
abbrev _root_.TopComb.IsPairOf.collapse : hC.coneObj hP.incl ⟶ ⟨_, hP.quot⟩ :=
  ObjectProperty.homMk P.coneToQuot

theorem bijective_ind_collapse (n : ℤ) : Function.Bijective (T.ind n (hP.collapse hC)) := by
  obtain ⟨r, h, h'⟩ := P.exists_coneToQuot_inverse hP.isGCofibration
  exact (T.indEquiv n (hP.collapse hC) (ObjectProperty.homMk r) h h').bijective

/-- The isomorphism `h̃_n(C(A⁺ → X⁺)) ≅ h_n(X, A)`. -/
def coneEquiv (n : ℤ) : (T.h n).obj (hC.coneObj hP.incl) ≃+ T.RelGroup n P hP :=
  AddEquiv.ofBijective _ (T.bijective_ind_collapse hP hC n)

/-- **The boundary map** `h_{n+1}(X, A) → h_n(A)`. -/
def relBoundary (n : ℤ) : T.RelGroup (n + 1) P hP →+ T.AbsGroup n P.sub hP.sub :=
  (T.boundary hC hP.incl n).comp (T.coneEquiv hP hC (n + 1)).symm.toAddMonoidHom

theorem relBoundary_coneEquiv (n : ℤ) (z) :
    T.relBoundary hP hC n (T.coneEquiv hP hC (n + 1) z) = T.boundary hC hP.incl n z :=
  congrArg (T.boundary hC hP.incl n) ((T.coneEquiv hP hC (n + 1)).symm_apply_apply z)

theorem coneEquiv_ind_incl (n : ℤ) (x : T.AbsGroup n P.carrier hP.space) :
    T.coneEquiv hP hC n (T.ind n (hC.inclHom hP.incl) x) = T.relProjection hP n x :=
  (T.ind_comp n (hC.inclHom hP.incl) (hP.collapse hC) x).symm

include hC in
/-- **Exactness of** `h_n(A) → h_n(X) → h_n(X, A)`. -/
theorem exact_relInclusion_relProjection (n : ℤ) :
    Function.Exact (T.relInclusion hP n) (T.relProjection hP n) := fun x ↦ by
  rw [← T.coneEquiv_ind_incl hP hC, AddEquiv.map_eq_zero_iff]
  exact T.exact_ind_incl hC hP.incl n x

/-- **Exactness of** `h_{n+1}(X) → h_{n+1}(X, A) → h_n(A)`. -/
theorem exact_relProjection_relBoundary (n : ℤ) :
    Function.Exact (T.relProjection hP (n + 1)) (T.relBoundary hP hC n) := fun z ↦ by
  obtain ⟨z, rfl⟩ := (T.coneEquiv hP hC (n + 1)).surjective z
  rw [relBoundary_coneEquiv]
  refine (T.exact_incl_boundary hC hP.incl n z).trans (exists_congr fun x ↦ ?_)
  rw [← T.coneEquiv_ind_incl hP hC, EmbeddingLike.apply_eq_iff_eq]

/-- **Exactness of** `h_{n+1}(X, A) → h_n(A) → h_n(X)`. -/
theorem exact_relBoundary_relInclusion (n : ℤ) :
    Function.Exact (T.relBoundary hP hC n) (T.relInclusion hP n) := fun x ↦ by
  refine (T.exact_boundary_ind hC hP.incl n x).trans ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨_, hz⟩⟩
  exact ⟨T.coneEquiv hP hC (n + 1) z, (T.relBoundary_coneEquiv hP hC n z).trans hz⟩

/-- **Naturality of the boundary map.** -/
theorem relBoundary_naturality (f : P ⟶ Q) (n : ℤ) (z : T.RelGroup (n + 1) P hP) :
    T.relBoundary hQ hC n (T.relMap hP hQ (n + 1) f z) =
      T.absMap n hP.sub hQ.sub (subMap f) (T.relBoundary hP hC n z) := by
  obtain ⟨z, rfl⟩ := (T.coneEquiv hP hC (n + 1)).surjective z
  let κ := hC.coneHom hP.incl hQ.incl (ObjectProperty.homMk (plusHom (subMap f)))
    (ObjectProperty.homMk (plusHom f.toMap)) (plusIncl_naturality f)
  have h1 : T.relMap hP hQ (n + 1) f (T.coneEquiv hP hC (n + 1) z) =
      T.coneEquiv hQ hC (n + 1) (T.ind (n + 1) κ z) := by
    refine (T.ind_comp _ _ _ z).symm.trans (Eq.trans ?_ (T.ind_comp _ _ _ z))
    exact congrArg (fun k ↦ T.ind (n + 1) k z)
      (ObjectProperty.hom_ext _ (coneToQuot_naturality f).symm)
  rw [h1, relBoundary_coneEquiv, relBoundary_coneEquiv]
  exact T.boundary_naturality hC _ _ _ _ _ n z

include hC in
/-- **Homotopy invariance** of the relative groups. -/
theorem relMap_eq_of_gHomotopic {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) (n : ℤ) :
    T.relMap hP hQ n f₀ = T.relMap hP hQ n f₁ := by
  ext z
  obtain ⟨z, rfl⟩ := (T.coneEquiv hP hC n).surjective z
  refine (T.ind_comp _ _ _ z).symm.trans (Eq.trans ?_ (T.ind_comp _ _ _ z))
  refine DFunLike.congr_fun (T.ind_congr n ?_) z
  change Homotopic (P.coneToQuot ≫ quotSpaceMap f₀) (P.coneToQuot ≫ quotSpaceMap f₁)
  rw [← coneToQuot_naturality, ← coneToQuot_naturality]
  exact Homotopic.comp (coneSpaceMap_homotopic h) .rfl'

/-- **Excision**: for closed `G`-subspaces `S`, `A` of `X` with `S ∪ A = X` the inclusion induces
isomorphisms `h_n(S, S ∩ A) ≅ h_n(X, A)`. -/
theorem bijective_relMap_excision (S : SubMulAction G P.carrier)
    (hS : IsClosed (S : Set P.carrier)) (hSA : ∀ x, x ∈ S ∨ x ∈ P.sub)
    (hW : IsPairOf C (within S P.sub)) (n : ℤ) :
    Function.Bijective (T.relMap hW hP n (withinToPair S P.sub)) := by
  have := isIso_quotSpaceMap_withinToPair P S hS hP.isGCofibration.1 hSA
  let r : P.quotSpace ⟶ (within S P.sub).quotSpace := inv (quotSpaceMap (withinToPair S P.sub))
  let r' : (⟨_, hP.quot⟩ : C.FullSubcategory) ⟶ ⟨_, hW.quot⟩ := ObjectProperty.homMk r
  refine (T.indEquiv n (ObjectProperty.homMk (quotSpaceMap (withinToPair S P.sub))) r'
    (.of_eq ?_) (.of_eq ?_)).bijective
  · exact IsIso.hom_inv_id (quotSpaceMap (withinToPair S P.sub))
  · exact IsIso.inv_hom_id (quotSpaceMap (withinToPair S P.sub))

/-- **Natural transformations of homology theories commute with the boundary maps** of pairs. -/
theorem Transformation.relBoundary_comm {S : UnstableHomologyTheory.{u, u, w} C}
    {T : UnstableHomologyTheory.{u, u, w'} C} (t : Transformation S T) (n : ℤ)
    (z : S.RelGroup (n + 1) P hP) :
    t.t n _ (S.relBoundary hP hC n z) = T.relBoundary hP hC n (t.t (n + 1) _ z) := by
  obtain ⟨z, rfl⟩ := (S.coneEquiv hP hC (n + 1)).surjective z
  rw [relBoundary_coneEquiv, t.boundary_comm hC]
  refine (T.relBoundary_coneEquiv hP hC n _).symm.trans ?_
  exact congrArg (T.relBoundary hP hC n) (t.naturality (n + 1) (hP.collapse hC) z).symm

end UnstableHomologyTheory

end TopComb
