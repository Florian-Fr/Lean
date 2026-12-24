module

public import TopComb.EquivariantHomotopy.CohomotopyModules.SphereFunctors
public import TopComb.EquivariantHomotopy.StableTheoryLie.HomotopyTheory
public import TopComb.EquivariantHomotopy.StableTheoryLie.StableExtension

/-!
# Functors with suspension isomorphisms for a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, let `C` be a full subcategory of the pointed
`G`-spaces and `F` a functor on `C`. The structure `SuspensionFunctorOver` consists of natural
isomorphisms `F(X) ≅ F(S^V ∧ X)`, `V ∈ 𝒜`, and `F(X) ≅ F(S¹ ∧ X)` with the properties of the
suspension isomorphisms of a stable equivariant homology theory (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, (6.8), p. 144–145). The direct sum of the groups of a stable homology or
cohomology theory over `𝒜` is of this kind.

* `IsGradedActionStable`: the conditions on the class `C`.
* `SuspensionFunctorOver.sph`: the isomorphisms `F(X) ≅ F(S^U ∧ X)` for `U = V ⊕ ℝⁿ`, `V ∈ 𝒜`.
* `SuspensionFunctorOver.sph_sum`: for an admissible isomorphism `A ⊕ B ≅ N` the composite
  `F(X) ≅ F(S^B ∧ X) ≅ F(S^A ∧ S^B ∧ X) ≅ F(S^N ∧ X)` is the isomorphism of `N`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **Conditions on a class of pointed `G`-spaces**: it is closed under suspensions with the
representations of the class `𝒜` and with the line, under the wedges `X ∨ X` and under mapping
cones, and it contains the one-point spaces. -/
structure IsGradedActionStable (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G)) :
    Prop extends IsActionStable 𝒜 C where
  line : ∀ X, C X → C ((PointedGSpace.suspension (TrivialRep G 1)).obj X)

/-- The class of all pointed `G`-spaces satisfies the conditions. -/
theorem isGradedActionStable_top :
    IsGradedActionStable 𝒜 (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  ⟨isActionStable_top, fun _ _ ↦ trivial⟩

/-- For all representations of a finite group the conditions follow from those for transfer maps. -/
theorem IsTransferStable.isGradedActionStable [TopologicalSpace G] [DiscreteTopology G]
    (hC : IsTransferStable C)
    (hW : ∀ X, C X → C (wedge fun _ : TwoIndex.{u} ↦ X)) : IsGradedActionStable 𝒜 C :=
  ⟨⟨fun V _ X hX ↦ hC.suspension V X hX, hW, hC.cone, hC.point⟩, hC.line⟩

namespace IsGradedActionStable

/-- The suspension `S¹ ∧ X` as an object of `C`. -/
abbrev lineObj (hC : IsGradedActionStable 𝒜 C) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(PointedGSpace.suspension (TrivialRep G 1)).obj X.obj, hC.line _ X.property⟩

/-- The map `S¹ ∧ f` as a morphism of `C`. -/
abbrev lineHom (hC : IsGradedActionStable 𝒜 C) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    hC.lineObj X ⟶ hC.lineObj Y :=
  ObjectProperty.homMk ((PointedGSpace.suspension (TrivialRep G 1)).map f.hom)

end IsGradedActionStable

/-- The space `S^V ∧ X` for a representation `V` of the class `𝒜`, as an object of `C`. -/
abbrev IsSuspensionStableOver.repObj (hC : IsSuspensionStableOver 𝒜 C) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(suspension V).obj X.obj, hC V hV _ X.property⟩

/-- The map `S^V ∧ f` as a morphism of `C`. -/
abbrev IsSuspensionStableOver.map (hC : IsSuspensionStableOver 𝒜 C) {V : ComplexRep G} (hV : V ∈ 𝒜)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) : hC.repObj hV X ⟶ hC.repObj hV Y :=
  ObjectProperty.homMk ((PointedGSpace.suspension V).map f.hom)

/-- The homeomorphism `S^U ∧ S^V ∧ X ≅ S^W ∧ X` of an isomorphism `U ⊕ V ≅ W` as a morphism of
`C`. -/
abbrev IsSuspensionStableOver.sumHom (hC : IsSuspensionStableOver 𝒜 C) {U V W : ComplexRep G}
    (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (X : C.FullSubcategory) :
    hC.repObj hU (hC.repObj hV X) ⟶ hC.repObj hW X := ObjectProperty.homMk (isoSumMap e X.obj)

/-- **A functor with suspension isomorphisms** `F(X) ≅ F(S^V ∧ X)`, for the representations `V` of
the class `𝒜`, and `F(X) ≅ F(S¹ ∧ X)`. The conditions are those for the suspension isomorphisms of
a stable equivariant homology theory (T. tom Dieck, *Transformation Groups*, (6.8), p. 144–145),
without the degrees. -/
structure SuspensionFunctorOver (hC : IsGradedActionStable 𝒜 C) {𝒟 : Type*} [Category 𝒟]
    (F : C.FullSubcategory ⥤ 𝒟) where
  /-- The isomorphisms `F(X) ≅ F(S^V ∧ X)`. -/
  rep : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (X : C.FullSubcategory),
    F.obj X ⟶ F.obj (hC.suspension.repObj hV X)
  /-- The isomorphism `F(X) ≅ F(S¹ ∧ X)`. -/
  line : ∀ X : C.FullSubcategory, F.obj X ⟶ F.obj (hC.lineObj X)
  isIso_rep : ∀ V hV X, IsIso (rep V hV X)
  isIso_line : ∀ X, IsIso (line X)
  rep_naturality : ∀ V hV {X Y : C.FullSubcategory} (f : X ⟶ Y),
    F.map f ≫ rep V hV Y = rep V hV X ≫ F.map (hC.suspension.map hV f)
  line_naturality : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y),
    F.map f ≫ line Y = line X ≫ F.map (hC.lineHom f)
  map_congr : ∀ {X Y : C.FullSubcategory} (f g : X ⟶ Y), Homotopic f.hom g.hom → F.map f = F.map g
  rep_sum : ∀ {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (U.prod V).Iso W) (X : C.FullSubcategory),
    rep V hV X ≫ rep U hU (hC.suspension.repObj hV X) ≫ F.map (hC.suspension.sumHom hU hV hW e X) =
      rep W hW X
  rep_twist : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (X : C.FullSubcategory),
    line X ≫ rep V hV (hC.lineObj X) = rep V hV X ≫ line (hC.suspension.repObj hV X) ≫
      F.map (ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj) :
        hC.lineObj (hC.suspension.repObj hV X) ⟶ hC.suspension.repObj hV (hC.lineObj X))

namespace IsGradedActionStable

variable [C.IsClosedUnderIsomorphisms] (hC : IsGradedActionStable 𝒜 C)

include hC in
/-- The class `C` contains `S^U ∧ X` for `U = V ⊕ ℝⁿ`, `V ∈ 𝒜`. -/
theorem sph_mem {V : ComplexRep G} (hV : V ∈ 𝒜) (n : ℕ) (X : PointedGSpace.{u} G) (hX : C X) :
    C ((PointedGSpace.suspension (GradedRep.Space ⟨V, n⟩)).obj X) := by
  induction n generalizing X with
  | zero => exact C.prop_of_iso (asIso (repRelabel V X)) (hC.suspension V hV X hX)
  | succ n ih => exact C.prop_of_iso (asIso (linePush V n X)) (ih _ (hC.line X hX))

/-- The suspension `S^U ∧ X`, `U = V ⊕ ℝⁿ`, as an object of `C`. -/
abbrev sph (U : GradedRepOver 𝒜) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(PointedGSpace.suspension U.Space).obj X.obj, hC.sph_mem U.mem U.n X.obj X.property⟩

/-- The map `S^U ∧ f` as a morphism of `C`. -/
abbrev sphHom (U : GradedRepOver 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    hC.sph U X ⟶ hC.sph U Y := ObjectProperty.homMk ((PointedGSpace.suspension U.Space).map f.hom)

/-- The homeomorphism `S^A ∧ S^B ∧ X ≅ S^N ∧ X` of an admissible isomorphism `A ⊕ B ≅ N`. -/
abbrev sphPush {A B N : GradedRepOver 𝒜} (φ : SumIsoOver A B N) (X : C.FullSubcategory) :
    hC.sph A (hC.sph B X) ⟶ hC.sph N X := ObjectProperty.homMk (push φ.lin φ.lin_smul X.obj)

/-- The homeomorphism `S^V ∧ X ≅ S^U ∧ X`, `U = V ⊕ ℝ⁰`, as a morphism of `C`. -/
abbrev repRelabelHom {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    hC.suspension.repObj hV X ⟶ hC.sph ⟨⟨V, 0⟩, hV⟩ X := ObjectProperty.homMk (repRelabel V X.obj)

/-- The homeomorphism `S^{V ⊕ ℝⁿ} ∧ S¹ ∧ X ≅ S^{V ⊕ ℝⁿ⁺¹} ∧ X` as a morphism of `C`. -/
abbrev linePushHom {V : ComplexRep G} (hV : V ∈ 𝒜) (n : ℕ) (X : C.FullSubcategory) :
    hC.sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X) ⟶ hC.sph ⟨⟨V, n + 1⟩, hV⟩ X :=
  ObjectProperty.homMk (linePush V n X.obj)

omit [C.IsClosedUnderIsomorphisms] in
/-- The exchange `S¹ ∧ S^V ∧ X ≅ S^V ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev twistHom {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    hC.lineObj (hC.suspension.repObj hV X) ⟶ hC.suspension.repObj hV (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj)

/-- The homeomorphism `S^A ∧ S^W ∧ X ≅ S^N ∧ X` as a morphism of `C`. -/
abbrev repPushHom {A N : GradedRepOver 𝒜} {W : ComplexRep G} (hW : W ∈ 𝒜)
    (μ : SumIsoOver A ⟨⟨W, 0⟩, hW⟩ N) (X : C.FullSubcategory) :
    hC.sph A (hC.suspension.repObj hW X) ⟶ hC.sph N X := ObjectProperty.homMk (repPush μ X.obj)

end IsGradedActionStable

namespace SuspensionFunctorOver

attribute [instance] isIso_rep isIso_line

variable [C.IsClosedUnderIsomorphisms] {hC : IsGradedActionStable 𝒜 C} {𝒟 : Type*} [Category 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctorOver hC F)

open SuspensionFunctor (joinCoord_zero isIso_homMk)

/-- **The isomorphism `F(X) ≅ F(S^U ∧ X)`** for `U = V ⊕ ℝⁿ`. -/
def sphAux {V : ComplexRep G} (hV : V ∈ 𝒜) : ∀ (n : ℕ) (X : C.FullSubcategory),
    F.obj X ⟶ F.obj (hC.sph ⟨⟨V, n⟩, hV⟩ X)
  | 0, X => S.rep V hV X ≫ F.map (hC.repRelabelHom hV X)
  | n + 1, X => S.line X ≫ sphAux hV n (hC.lineObj X) ≫
      F.map (hC.linePushHom hV n X)

/-- **The isomorphism `F(X) ≅ F(S^U ∧ X)`** for `U = V ⊕ ℝⁿ`. -/
def sph (U : GradedRepOver 𝒜) (X : C.FullSubcategory) : F.obj X ⟶ F.obj (hC.sph U X) :=
  S.sphAux U.mem U.n X

instance isIso_sph (U : GradedRepOver 𝒜) (X : C.FullSubcategory) : IsIso (S.sph U X) := by
  obtain ⟨⟨V, n⟩, hV⟩ := U
  change IsIso (S.sphAux hV n X)
  induction n generalizing X with
  | zero => rw [sphAux]; infer_instance
  | succ n ih => rw [sphAux]; infer_instance

theorem sph_naturality (U : GradedRepOver 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    F.map f ≫ S.sph U Y = S.sph U X ≫ F.map (hC.sphHom U f) := by
  obtain ⟨⟨V, n⟩, hV⟩ := U
  change F.map f ≫ S.sphAux hV n Y = S.sphAux hV n X ≫ _
  induction n generalizing X Y with
  | zero =>
    rw [sphAux, sphAux, ← Category.assoc, S.rep_naturality, Category.assoc, Category.assoc,
      ← F.map_comp, ← F.map_comp]
    exact congrArg (S.rep V hV X ≫ F.map ·) (ObjectProperty.hom_ext _
      (relabel_naturality (repMarking V).iso (repMarking V).map_smul f.hom))
  | succ n ih =>
    rw [sphAux, sphAux, ← Category.assoc, S.line_naturality, Category.assoc,
      reassoc_of% ih (hC.lineHom f), Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg (S.line X ≫ S.sphAux hV n _ ≫ F.map ·) (ObjectProperty.hom_ext _
      (push_naturality _ ((lineMarking G).lin_smul (lineSumIso V n)) f.hom).symm)

/-! ### Sums -/

theorem sph_zero {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    S.sph ⟨⟨V, 0⟩, hV⟩ X = S.rep V hV X ≫ F.map (hC.repRelabelHom hV X) := rfl

theorem sph_succ {V : ComplexRep G} (hV : V ∈ 𝒜) (n : ℕ) (X : C.FullSubcategory) :
    S.sph ⟨⟨V, n + 1⟩, hV⟩ X =
      S.line X ≫ S.sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X) ≫ F.map (hC.linePushHom hV n X) := rfl

/-- The isomorphism `F(X) ≅ F(S^A ∧ S^W ∧ X) ≅ F(S^N ∧ X)` for a complex representation `W`. -/
theorem rep_sph_push {W A₀ N₀ : ComplexRep G} (hW : W ∈ 𝒜) (hA : A₀ ∈ 𝒜) (hN : N₀ ∈ 𝒜) (n : ℕ)
    (X : C.FullSubcategory)
    (μ : SumIso (⟨A₀, n⟩ : GradedRep G) ⟨W, 0⟩ ⟨N₀, n⟩) :
    S.rep W hW X ≫ S.sph ⟨⟨A₀, n⟩, hA⟩ (hC.suspension.repObj hW X) ≫ F.map
      (hC.repPushHom (A := ⟨⟨A₀, n⟩, hA⟩) (N := ⟨⟨N₀, n⟩, hN⟩) hW μ X) =
      S.sph ⟨⟨N₀, n⟩, hN⟩ X := by
  induction n generalizing X with
  | zero =>
    rw [sph_zero, sph_zero, ← S.rep_sum hA hW hN ⟨μ.toEquiv, μ.map_smul⟩ X]
    simp only [Category.assoc, ← F.map_comp]
    refine congrArg (S.rep W hW X ≫ S.rep A₀ hA _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    exact relabel_push (repMarking A₀).iso (repMarking A₀).map_smul (repMarking N₀).iso
      (repMarking N₀).map_smul ((repMarking W).lin μ) ((repMarking W).lin_smul μ)
      (μ.toEquiv.restrictScalars ℝ) μ.map_smul (fun a b ↦ Prod.ext rfl
        (funext fun i : Fin 0 ↦ i.elim0)) X.obj
  | succ n ih =>
    let μ' : SumIso (⟨A₀, n⟩ : GradedRep G) ⟨W, 0⟩ ⟨N₀, n⟩ := ⟨μ.toEquiv, μ.map_smul, rfl⟩
    have h2 := S.rep_twist W hW X
    have h3 := S.sph_naturality ⟨⟨A₀, n⟩, hA⟩ (hC.twistHom hW X)
    rw [sph_succ, sph_succ, ← ih (hC.lineObj X) μ']
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h3]
    refine congrArg (S.rep W hW X ≫ S.line _ ≫ S.sph ⟨⟨A₀, n⟩, hA⟩ _ ≫ ·) ?_
    simp only [← F.map_comp]
    refine congrArg F.map (ObjectProperty.hom_ext _ ?_)
    refine push_exchange _ ((lineMarking G).lin_smul (lineSumIso A₀ n)) _
      ((repMarking W).lin_smul μ) _ ((repMarking W).lin_smul μ') _
      ((lineMarking G).lin_smul (lineSumIso N₀ n)) (fun a b w ↦ Prod.ext rfl ?_) X.obj
    exact (joinCoord_zero μ.n_eq (joinCoord G rfl (a.2, b)) 0).trans (congrArg
      (fun s ↦ joinCoord G (rfl : n + 1 = n + 1) (s, b)) (joinCoord_zero μ'.n_eq a.2 0).symm)

/-- **Sums of representations.** For an admissible isomorphism `A ⊕ B ≅ N` the composite
`F(X) ≅ F(S^B ∧ X) ≅ F(S^A ∧ S^B ∧ X) ≅ F(S^N ∧ X)` is the isomorphism of `N`. -/
theorem sph_sum {A B N : GradedRepOver 𝒜} (φ : SumIsoOver A B N) (X : C.FullSubcategory) :
    S.sph B X ≫ S.sph A (hC.sph B X) ≫ F.map (hC.sphPush φ X) = S.sph N X := by
  obtain ⟨⟨A₀, a⟩, hA⟩ := A
  obtain ⟨⟨B₀, b⟩, hB⟩ := B
  obtain ⟨⟨N₀, n⟩, hN⟩ := N
  induction b generalizing n X with
  | zero =>
    obtain rfl : a = n := φ.n_eq
    have h1 := S.sph_naturality ⟨⟨A₀, a⟩, hA⟩ (hC.repRelabelHom hB X)
    rw [sph_zero, Category.assoc, reassoc_of% h1, ← S.rep_sph_push hB hA hN a X φ]
    simp only [← F.map_comp]
    refine congrArg (S.rep B₀ hB X ≫ S.sph ⟨⟨A₀, a⟩, hA⟩ _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    exact map_relabel_push (repMarking B₀).iso (repMarking B₀).map_smul φ.lin φ.lin_smul
      ((repMarking B₀).lin φ) ((repMarking B₀).lin_smul φ) (fun _ _ ↦ rfl) X.obj
  | succ b ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨a + b, φ.n_eq.symm⟩
    let φ' : SumIso (⟨A₀, a⟩ : GradedRep G) ⟨B₀, b⟩ ⟨N₀, n⟩ :=
      ⟨φ.toEquiv, φ.map_smul, Nat.succ_injective φ.n_eq⟩
    have h1 := S.sph_naturality ⟨⟨A₀, a⟩, hA⟩ (hC.linePushHom hB b X)
    have h2 := ih (hC.lineObj X) hB n hN φ'
    rw [sph_succ, sph_succ, ← h2]
    simp only [Category.assoc]
    rw [reassoc_of% h1]
    refine congrArg (S.line X ≫ S.sph ⟨⟨B₀, b⟩, hB⟩ _ ≫ S.sph ⟨⟨A₀, a⟩, hA⟩ _ ≫ ·) ?_
    simp only [← F.map_comp]
    refine congrArg F.map (ObjectProperty.hom_ext _ ?_)
    exact push_assoc _ ((lineMarking G).lin_smul (lineSumIso B₀ b)) φ.lin φ.lin_smul φ'.lin
      φ'.lin_smul _ ((lineMarking G).lin_smul (lineSumIso N₀ n))
      (fun x y z ↦ Prod.ext rfl (joinCoord_assoc rfl φ.n_eq φ'.n_eq rfl x.2 y.2 z).symm) X.obj

end SuspensionFunctorOver

end TopComb
