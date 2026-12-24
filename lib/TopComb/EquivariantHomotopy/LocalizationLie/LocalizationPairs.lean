module

public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTriangle

/-!
# The localization and homology with families for pairs, for compact Lie groups

Let `h` be a stable equivariant homology theory on pointed `G`-spaces, over a class `𝒜` of complex
representations. The homology of a pair `(X, A)` is the group `h_a(C(f))` of the mapping cone of
`f : A⁺ → X⁺`; more generally one can take an arbitrary pointed `G`-map `f : A → X`. The boundary
map `h_{a+1}(X, A) → h_a(A)` is given by the map `C(f) → S¹ ∧ A` and the suspension isomorphism
(`TopComb.StableHomologyTheoryOver.pairBoundary`).

If `G` is a compact Lie group and `h` additive, the groups `(S⁻¹h_*(X, A))_a` and
`h_a[𝔉_∞, 𝔉_S](X, A)` have long exact sequences of the same kind
(`TopComb.StableHomologyTheoryOver.exact_localized_pairBoundary`,
`TopComb.StableHomologyTheoryOver.exact_familyPairBoundary` and the accompanying statements), and
the isomorphisms `(S⁻¹h_*(X, A))_a ≅ h_a[𝔉_∞, 𝔉_S](X, A)` form an isomorphism of these sequences:
they are natural and commute with the boundary maps
(`TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_pairBoundary`). In this sense they are a
natural isomorphism of equivariant homology theories (T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, III.(3.11), p. 194).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (coneInclHom coneToLineHom lineHom smashHom smashLineTwistHom)

namespace StableHomologyTheoryOver

/-! ### Exactness of the localization -/

section Exact

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A] {T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A}
  (hC : IsSuspensionStable C) (S : AddSubmonoid (ComplexRepClass G))

/-- **The localization is exact**: if `h_a(X) → h_a(Y) → h_a(Z)` is exact for all `a`, then
`(S⁻¹h_*(X))_a → (S⁻¹h_*(Y))_a → (S⁻¹h_*(Z))_a` is exact. -/
theorem exact_localizedPieceMap {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ∀ a, Function.Exact ((T.h a).map f) ((T.h a).map g)) (a : A) :
    Function.Exact (T.localizedPieceMap hC S f a) (T.localizedPieceMap hC S g a) := by
  rintro ⟨-, s, x, rfl⟩
  constructor
  · intro hz
    have h1 : (T.eulerAction hC Z).frac (T.push g (.of _ _ x)) s = 0 :=
      (T.localizedPush_frac hC S g _ s).symm.trans (congrArg Subtype.val hz)
    obtain ⟨u, hu⟩ := (GradedMonoidAction.frac_eq_zero_iff _).1 h1
    obtain ⟨x', hx'⟩ := (T.eulerAction hC Y).exists_op_of (u : 𝒜.toAddSubmonoid) rfl x
    have h2 : (T.h _).map g x' = 0 := by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Z) _ ?_
      rw [map_zero, ← T.push_of, ← hx', T.push_op, hu]
    obtain ⟨y, hy⟩ := (hfg _ x').1 h2
    refine ⟨⟨(T.eulerAction hC X).frac (.of _ _ y) (s + u),
      (T.eulerAction hC X).frac_of_mem_piece _ ?_ y⟩, Subtype.ext ?_⟩
    · rw [AddSubmonoid.coe_add, map_add, add_assoc]
      rfl
    · refine (T.localizedPush_frac hC S f _ _).trans ?_
      rw [T.push_of, hy, ← hx']
      exact (T.eulerAction hC Y).frac_op _ s (s + u) rfl
  · rintro ⟨⟨-, t, y, rfl⟩, hz⟩
    rw [← hz, ← localizedPieceMap_comp]
    refine Subtype.ext ((T.localizedPush_frac hC S _ _ _).trans ?_)
    rw [T.push_of, map_apply_comp]
    exact (congrArg (fun z ↦ (T.eulerAction hC Z).frac (.of _ _ z) t)
      ((hfg _ _).2 ⟨y, rfl⟩)).trans (by rw [map_zero, GradedMonoidAction.frac_zero]; rfl)

/-- The suspension isomorphism `σ : (S⁻¹h_*(X))_a ≅ (S⁻¹h_*(S¹ ∧ X))_{a+1}`. -/
def localizedLineEquiv (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) (a : A) :
    T.localizedPiece hC S X a ≃+ T.localizedPiece hC S ⟨_, hL _ X.property⟩ (a + T.ι 1) :=
  AddEquiv.ofBijective
    (((T.localizedLineSusp hC S hL X).toAddMonoidHom.comp
      (T.localizedPiece hC S X a).subtype).codRestrict _ fun z ↦
        localizedLineSusp_mem hC hL X a z.2) (by
    constructor
    · intro z z' h
      exact Subtype.ext ((localizedLineSusp_bijective hC hL X).1 (congrArg Subtype.val h))
    · rintro ⟨-, s, x, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = a + (T.eulerAction hC X).deg (s : 𝒜.toAddSubmonoid) := ⟨_, rfl⟩
      have h1 : ∀ (d : A) (_ : d = b + T.ι 1) (x : (T.h d).obj ⟨_, hL _ X.property⟩),
          ∃ y : (T.h b).obj X, T.lineSusp hL X (.of _ b y) =
            .of (fun a ↦ (T.h a).obj (⟨_, hL _ X.property⟩ : C.FullSubcategory)) d x := by
        rintro d rfl x
        have := T.isIso_σ b X (hL _ X.property)
        obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (T.σ b X (hL _ X.property))).2 x
        exact ⟨y, (T.lineSusp_of hL X b y).trans (congrArg _ hy)⟩
      obtain ⟨y, hy⟩ := h1 _ (by rw [hb, add_right_comm]; rfl) x
      refine ⟨⟨_, (T.eulerAction hC X).frac_of_mem_piece s hb y⟩, Subtype.ext ?_⟩
      exact (T.localizedLineSusp_frac hC S hL X _ s).trans (congrArg (fun z ↦
        (T.eulerAction hC (⟨_, hL _ X.property⟩ : C.FullSubcategory)).frac z s) hy))

/-- The suspension isomorphism of the groups of degree `a` is the restriction of the suspension
isomorphism of the localizations. -/
theorem coe_localizedLineEquiv (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) (a : A) (z : T.localizedPiece hC S X a) :
    (localizedLineEquiv hC S hL X a z : T.Localized hC S ⟨_, hL _ X.property⟩) =
      T.localizedLineSusp hC S hL X z := rfl

end Exact

/-! ### The boundary maps -/

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A}
  {S : AddSubmonoid (ComplexRepClass G)} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
  (hC : IsFamilyStable C) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)
  (hT : T.IsAdditive) (e : E.carrier) (he : ∀ g : G, g • e = e)
  {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)

omit [IsTopologicalGroup G] [CompactSpace G] [DecidableEq A] in
variable (T) in
/-- **The boundary map `h_{a+1}(C(f)) → h_a(X)`** of a pointed `G`-map `f : X → Y`. -/
def pairBoundary : (T.h (a + T.ι 1)).obj (hC.coneObj f) →+ (T.h a).obj X :=
  (T.lineEquiv hC.line X a).symm.toAddMonoidHom.comp ((T.h _).map (coneToLineHom hC f)).hom

variable (T S) in
/-- **The boundary map `(S⁻¹h_*(C(f)))_{a+1} → (S⁻¹h_*(X))_a`.** -/
def localizedPairBoundary : T.localizedPiece hC.suspension S (hC.coneObj f) (a + T.ι 1) →+
    T.localizedPiece hC.suspension S X a :=
  (localizedLineEquiv hC.suspension S hC.line X a).symm.toAddMonoidHom.comp
    (T.localizedPieceMap hC.suspension S (coneToLineHom hC f) (a + T.ι 1))

include hG hSA hSc hE hT e he in
/-- The exchange `S¹ ∧ E ∧ X → E ∧ S¹ ∧ X` induces isomorphisms. -/
theorem bijective_smashLineTwistHom (X : C.FullSubcategory) (a : A) :
    Function.Bijective ((T.h (a + T.ι 1)).map (smashLineTwistHom hC hcof X)) := by
  let θ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a
  let θ' := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.lineObj X) (a + T.ι 1)
  let L := localizedLineEquiv (T := T) hC.suspension S hC.line X a
  let σ' := T.lineEquiv hC.line (hC.smashObj E hcof X) a
  have h1 : (T.h (a + T.ι 1)).map (smashLineTwistHom hC hcof X) ∘ (θ.trans σ') = L.trans θ' :=
    funext fun z ↦ (localizationFamilyEquiv_lineSusp hG hSA hSc hC hcof hE hT e he X a z).symm
  refine (Function.Bijective.of_comp_iff _ (θ.trans σ').bijective).1 ?_
  rw [h1]
  exact (L.trans θ').bijective

/-- The suspension isomorphism `h_a[𝔉_∞, 𝔉_S](X) ≅ h_{a+1}[𝔉_∞, 𝔉_S](S¹ ∧ X)`. -/
def familyLineEquiv (X : C.FullSubcategory) (a : A) :
    (T.h a).obj (hC.smashObj E hcof X) ≃+
      (T.h (a + T.ι 1)).obj (hC.smashObj E hcof (hC.lineObj X)) :=
  (T.lineEquiv hC.line (hC.smashObj E hcof X) a).trans (AddEquiv.ofBijective
    ((T.h (a + T.ι 1)).map (smashLineTwistHom hC hcof X)).hom
      (bijective_smashLineTwistHom hG hSA hSc hC hcof hE hT e he X a))

/-- **The boundary map `h_{a+1}[𝔉_∞, 𝔉_S](C(f)) → h_a[𝔉_∞, 𝔉_S](X)`.** -/
def familyPairBoundary : (T.h (a + T.ι 1)).obj (hC.smashObj E hcof (hC.coneObj f)) →+
    (T.h a).obj (hC.smashObj E hcof X) :=
  (familyLineEquiv hG hSA hSc hC hcof hE hT e he X a).symm.toAddMonoidHom.comp
    ((T.h _).map (smashHom hC hcof (coneToLineHom hC f))).hom

/-- **The isomorphisms `(S⁻¹h_*(X, A))_a ≅ h_a[𝔉_∞, 𝔉_S](X, A)` commute with the boundary maps** (T.
tom Dieck, *Transformation Groups*, III.(3.11), p. 194). -/
theorem localizationFamilyEquiv_pairBoundary
    (z : T.localizedPiece hC.suspension S (hC.coneObj f) (a + T.ι 1)) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a (T.localizedPairBoundary S hC f a z) =
      familyPairBoundary hG hSA hSc hC hcof hE hT e he f a
        (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.coneObj f) (a + T.ι 1) z) := by
  let L := localizedLineEquiv (T := T) hC.suspension S hC.line X a
  have h1 : L (T.localizedPairBoundary S hC f a z) =
      T.localizedPieceMap hC.suspension S (coneToLineHom hC f) (a + T.ι 1) z :=
    L.apply_symm_apply _
  refine (familyLineEquiv hG hSA hSc hC hcof hE hT e he X a).injective ?_
  refine Eq.trans ?_ ((familyLineEquiv hG hSA hSc hC hcof hE hT e he X a).apply_symm_apply _).symm
  refine (localizationFamilyEquiv_lineSusp hG hSA hSc hC hcof hE hT e he X a _).symm.trans ?_
  refine Eq.trans ?_ (localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he
    (coneToLineHom hC f) (a + T.ι 1) z)
  exact congrArg (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.lineObj X) (a + T.ι 1))
    h1

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (T S) in
/-- The canonical maps `h_*(X) → S⁻¹h_*(X)` commute with the boundary maps. -/
theorem localizedPairBoundary_toLocalizedPiece (x : (T.h (a + T.ι 1)).obj (hC.coneObj f)) :
    T.localizedPairBoundary S hC f a (T.toLocalizedPiece hC.suspension S _ _ x) =
      T.toLocalizedPiece hC.suspension S X a (T.pairBoundary hC f a x) := by
  let L := localizedLineEquiv (T := T) hC.suspension S hC.line X a
  refine L.injective ((L.apply_symm_apply _).trans ?_)
  rw [localizedPieceMap_toLocalizedPiece]
  refine Subtype.ext (Eq.symm ?_)
  refine (T.localizedLineSusp_frac hC.suspension S hC.line X _ 0).trans ?_
  rw [T.lineSusp_of]
  exact congrArg (fun y ↦ (T.eulerAction hC.suspension (hC.lineObj X)).frac (.of _ _ y) 0)
    ((T.lineEquiv hC.line X a).apply_symm_apply _)

/-! ### The long exact sequences -/

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (T S) in
/-- Exactness of `(S⁻¹h_*(X))_a → (S⁻¹h_*(Y))_a → (S⁻¹h_*(C(f)))_a`. -/
theorem exact_localized_coneIncl :
    Function.Exact (T.localizedPieceMap hC.suspension S f a)
      (T.localizedPieceMap hC.suspension S (coneInclHom hC f) a) :=
  exact_localizedPieceMap hC.suspension S _ _ (fun a ↦ (T.isConeExact a).exact_map_coneIncl hC f) a

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (T S) in
/-- Exactness of `(S⁻¹h_*(Y))_{a+1} → (S⁻¹h_*(C(f)))_{a+1} → (S⁻¹h_*(X))_a`. -/
theorem exact_localized_pairBoundary :
    Function.Exact (T.localizedPieceMap hC.suspension S (coneInclHom hC f) (a + T.ι 1))
      (T.localizedPairBoundary S hC f a) := fun z ↦
  Iff.trans (EmbeddingLike.map_eq_zero_iff
    (f := (localizedLineEquiv (T := T) hC.suspension S hC.line X a).symm))
    (exact_localizedPieceMap hC.suspension S _ _ (fun a ↦ (T.isConeExact a).exact_coneIncl_collapse
      hC f)
      (a + T.ι 1) z)

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (T S) in
/-- Exactness of `(S⁻¹h_*(C(f)))_{a+1} → (S⁻¹h_*(X))_a → (S⁻¹h_*(Y))_a`. -/
theorem exact_localizedPairBoundary_map :
    Function.Exact (T.localizedPairBoundary S hC f a)
      (T.localizedPieceMap hC.suspension S f a) := fun w ↦ by
  let L (X : C.FullSubcategory) := localizedLineEquiv (T := T) hC.suspension S hC.line X a
  have h1 : L Y (T.localizedPieceMap hC.suspension S f a w) =
      T.localizedPieceMap hC.suspension S (lineHom hC f) (a + T.ι 1) (L X w) := by
    obtain ⟨-, s, x, rfl⟩ := w
    refine Subtype.ext ?_
    change T.localizedLineSusp hC.suspension S hC.line Y (T.localizedPush hC.suspension S f
      ((T.eulerAction hC.suspension X).frac (.of _ _ x) s)) = T.localizedPush hC.suspension S
        (lineHom hC f) (T.localizedLineSusp hC.suspension S hC.line X
          ((T.eulerAction hC.suspension X).frac (.of _ _ x) s))
    rw [localizedPush_frac, localizedLineSusp_frac, localizedLineSusp_frac, localizedPush_frac,
      lineSusp_naturality]
  rw [← EmbeddingLike.map_eq_zero_iff (f := L Y), h1,
    exact_localizedPieceMap hC.suspension S _ _ (fun a ↦ (T.isConeExact a).exact_collapse_suspension
      hC f)
      (a + T.ι 1) (L X w)]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (L X).injective (((L X).apply_symm_apply _).trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, ((L X).apply_symm_apply _).symm⟩

include hG hSA hSc hE hT e he in
/-- Exactness of `h_a[𝔉_∞, 𝔉_S](X) → h_a[𝔉_∞, 𝔉_S](Y) → h_a[𝔉_∞, 𝔉_S](C(f))`. -/
theorem exact_family_coneIncl :
    Function.Exact ((T.h a).map (smashHom hC hcof f))
      ((T.h a).map (smashHom hC hcof (coneInclHom hC f))) :=
  Function.Exact.of_ladder_addEquiv_of_exact
    (e₁ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a)
    (e₂ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y a)
    (e₃ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.coneObj f) a)
    (f₁₂ := T.localizedPieceMap hC.suspension S f a)
    (f₂₃ := T.localizedPieceMap hC.suspension S (coneInclHom hC f) a)
    (g₁₂ := ((T.h a).map (smashHom hC hcof f)).hom)
    (g₂₃ := ((T.h a).map (smashHom hC hcof (coneInclHom hC f))).hom)
    (AddMonoidHom.ext fun z ↦ (localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he f a
      z).symm)
    (AddMonoidHom.ext fun z ↦ (localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he _ a
      z).symm)
    (T.exact_localized_coneIncl S hC f a)

/-- Exactness of `h_{a+1}[𝔉_∞, 𝔉_S](Y) → h_{a+1}[𝔉_∞, 𝔉_S](C(f)) → h_a[𝔉_∞, 𝔉_S](X)`. -/
theorem exact_familyPairBoundary :
    Function.Exact ((T.h (a + T.ι 1)).map (smashHom hC hcof (coneInclHom hC f)))
      (familyPairBoundary hG hSA hSc hC hcof hE hT e he f a) :=
  Function.Exact.of_ladder_addEquiv_of_exact
    (e₁ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y (a + T.ι 1))
    (e₂ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.coneObj f) (a + T.ι 1))
    (e₃ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a)
    (f₁₂ := T.localizedPieceMap hC.suspension S (coneInclHom hC f) (a + T.ι 1))
    (f₂₃ := T.localizedPairBoundary S hC f a)
    (g₁₂ := ((T.h (a + T.ι 1)).map (smashHom hC hcof (coneInclHom hC f))).hom)
    (g₂₃ := familyPairBoundary hG hSA hSc hC hcof hE hT e he f a)
    (AddMonoidHom.ext fun z ↦ (localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he _ _
      z).symm)
    (AddMonoidHom.ext fun z ↦
      (localizationFamilyEquiv_pairBoundary hG hSA hSc hC hcof hE hT e he f a z).symm)
    (T.exact_localized_pairBoundary S hC f a)

/-- Exactness of `h_{a+1}[𝔉_∞, 𝔉_S](C(f)) → h_a[𝔉_∞, 𝔉_S](X) → h_a[𝔉_∞, 𝔉_S](Y)`. -/
theorem exact_familyPairBoundary_map :
    Function.Exact (familyPairBoundary hG hSA hSc hC hcof hE hT e he f a)
      ((T.h a).map (smashHom hC hcof f)) :=
  Function.Exact.of_ladder_addEquiv_of_exact
    (e₁ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.coneObj f) (a + T.ι 1))
    (e₂ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a)
    (e₃ := localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y a)
    (f₁₂ := T.localizedPairBoundary S hC f a)
    (f₂₃ := T.localizedPieceMap hC.suspension S f a)
    (g₁₂ := familyPairBoundary hG hSA hSc hC hcof hE hT e he f a)
    (g₂₃ := ((T.h a).map (smashHom hC hcof f)).hom)
    (AddMonoidHom.ext fun z ↦
      (localizationFamilyEquiv_pairBoundary hG hSA hSc hC hcof hE hT e he f a z).symm)
    (AddMonoidHom.ext fun z ↦ (localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he f a
      z).symm)
    (T.exact_localizedPairBoundary_map S hC f a)

end StableHomologyTheoryOver

end TopComb
