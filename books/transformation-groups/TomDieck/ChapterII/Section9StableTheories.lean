module

public import TomDieck.ChapterII.Section6Theories
public import TomDieck.ChapterIII.Section3Families
public import TopComb.EquivariantHomotopy.StableTheories.CohomologyMackeyStructure
public import TopComb.EquivariantHomotopy.StableTheories.IntegerDegrees
public import TopComb.EquivariantHomotopy.StableTheories.SuspensionCompatibility

/-!
# tom Dieck, Chapter II: stable equivariant theories

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987.

* (6.8), p. 144–146: stable equivariant homotopy is a stable equivariant homology theory, and it is
  additive.
* (8.13), Exercise 9, second sentence, p. 160: the groups of a stable equivariant homology or
  cohomology theory are modules over `ω₀ᴳ`.
* (9.16), Exercise 5, p. 168: the canonical Mackey structure on a stable equivariant homology or
  cohomology theory.

The group `G` is finite, with the discrete topology where a topology is needed.

* The theory of the first item is graded over `R(G) × ℤ`; the maps of `R(G)` and `ℤ` to this group
  are the inclusions. For complex representations `U₀`, `V₀` the group in the degree
  `(U₀ - V₀, m - n)` is `ω₀ᴳ(S^U ∧ K; S^V ∧ X)` with `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`.
* A theory is defined on a full subcategory `C` of the category of pointed `G`-spaces. In the second
  and the third item `C` is closed under suspensions, mapping cones and the products `S⁺ ∧ X` with
  finite `G`-sets `S` (`IsTransferStable`); all pointed `G`-spaces form such a category
  (`isTransferStable_top`).
* `h[S]` is the theory `X ↦ h(S⁺ ∧ X)` on pointed `G`-spaces, which corresponds to
  `(X, A) ↦ h(S × X, S × A)` for pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace Limits

universe u v w

namespace TomDieck

/-! ### Stable homotopy as an additive stable homology theory, p. 144–146 -/

section StableHomotopy

/-- **Stable equivariant homotopy is a stable equivariant homology theory**, (6.8): the groups
`ω_aᴳ(K; X)`, `a ∈ R(G) × ℤ`, for a pointed `G`-space `K`. -/
def theory_II_6_8 {G : Type v} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{u} G))
    (K : PointedGSpace.{u} G) : definition_II_6_8.{u, v, max u v} C (repRing ℂ G × ℤ) :=
  stableHomotopyTheory C K

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (K : PointedGSpace.{u} G)

/-- **The groups of the theory**: for `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` the group in the degree
`(U₀ - V₀, m - n)` is isomorphic to `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. -/
def theory_II_6_8_groups (U₀ V₀ : ComplexRep G) (m n : ℕ) (X : C.FullSubcategory) :
    ((theory_II_6_8 C K).h (U₀.repClass - V₀.repClass, (m : ℤ) - n)).obj X ≃+
      StableClasses (suspBase (U₀ × TrivialRep G m) K.smul_pt)
        (suspBase (V₀ × TrivialRep G n) X.obj.smul_pt) :=
  stableHomotopyTheoryEquiv K (⟨U₀, m⟩, ⟨V₀, n⟩) rfl X

/-- **The integral degrees**: the group in the degree `(0, n)` is `ω_nᴳ(K; X)`, p. 140–141,
naturally in `X`. -/
theorem theory_II_6_8_integral (n : ℤ) : ∃ θ : ∀ X : C.FullSubcategory,
    GradedStableClasses K.smul_pt X.obj.smul_pt n ≃+
      ((theory_II_6_8 C K).h ((theory_II_6_8 C K).ι n)).obj X,
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
      θ Y (gradedMapHom (.id G K.pt) (map f.hom) n z) =
        ((theory_II_6_8 C K).h ((theory_II_6_8 C K).ι n)).map f (θ X z) :=
  ⟨stableHomotopyTheoryIntEquiv K n, stableHomotopyTheoryIntEquiv_map n⟩

end StableHomotopy

section Additive

variable {G : Type u} [Group G] [Finite G]

/-- **Stable equivariant homotopy is additive in the variable `X`**, p. 146: for a compact space
`K` the inclusions induce isomorphisms `⨁ ω_aᴳ(K; X_j) ≅ ω_aᴳ(K; ⋁ X_j)`. -/
theorem additive_II_6 (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G)
    [CompactSpace K] : (theory_II_6_8 C K).IsAdditive :=
  isAdditive_stableHomotopyTheory C K

variable [TopologicalSpace G] [DiscreteTopology G] {S : AddSubmonoid (ComplexRepClass G)}
  {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair Set.univ (eulerFamily S) E) (e : E.carrier) (he : ∀ g : G, g • e = e)

include hE in
/-- The isomorphism of III(3.11) in one degree. -/
theorem proposition_III_3_11_degree {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
    [AddCommGroup A] [DecidableEq A] {T : StableHomologyTheory.{u, u, w} C A}
    (hC : IsFamilyStable C) (hT : T.IsAdditive) (X : C.FullSubcategory) (a : A) :
    ∃ θ : T.localizedPiece hC.suspension S X a ≃+ (T.h a).obj (hC.smashObj E hcof X),
      ∀ x, θ (T.toLocalizedPiece hC.suspension S X a x) =
        (T.h a).map (StableHomologyTheory.pointHom hC hcof e he X) x := by
  obtain ⟨θ, h, -⟩ := proposition_III_3_11 hC hT hcof hE e he
  exact ⟨θ X a, h X a⟩

include hE in
/-- **Proposition III(3.11) for stable equivariant homotopy**, p. 194: the localization of the
groups `ω_*ᴳ(X)` of a pointed `G`-space `X` at the Euler classes of a class of representations is
the homology with families `ω_*ᴳ[𝔉_∞, 𝔉_S](X)`, compatibly with the canonical maps. -/
theorem proposition_III_3_11_stableHomotopy
    (X : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory) (a : repRing ℂ G × ℤ) :
    letI := Classical.decEq (repRing ℂ G × ℤ)
    ∃ θ : (stableHomotopy ⊤).localizedPiece isFamilyStable_top.suspension S X a ≃+
        ((stableHomotopy ⊤).h a).obj (isFamilyStable_top.smashObj E hcof X),
      ∀ x, θ ((stableHomotopy ⊤).toLocalizedPiece isFamilyStable_top.suspension S X a x) =
        ((stableHomotopy ⊤).h a).map
          (StableHomologyTheory.pointHom isFamilyStable_top hcof e he X) x :=
  letI := Classical.decEq (repRing ℂ G × ℤ)
  proposition_III_3_11_degree hcof hE e he isFamilyStable_top (isAdditive_stableHomotopy ⊤) X a

end Additive

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {A : Type*} [AddCommGroup A]

/-! ### Exercise 9 of (8.13), second sentence -/

section Modules

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for homology: the groups `h_a(X)` of a stable
equivariant homology theory are modules over the ring `ω₀ᴳ`. The class of `f : S^V → S^V` acts by
`x ↦ (σ^V)⁻¹ (f ∧ id)_* σ^V(x)`. The induced maps and the suspension maps are linear. -/
theorem exercise_II_8_13_9_homology (T : definition_II_6_8.{u, u, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory), Module (StableStem G) ((T.h a).obj X),
      (∀ a X (V : ComplexRep G) (f : SphereSelfMap G V) x,
        T.σRep V a X (hC.suspension.obj V X).property ((M a X).smul (stemClass f) x) =
          (T.h _).map (StableExtension.smashHom hC.suspension V f X)
            (T.σRep V a X (hC.suspension.obj V X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s x,
        (T.h a).map f ((M a X).smul s x) = (M a Y).smul s ((T.h a).map f x)) ∧
      (∀ a X (V : ComplexRep G) s x,
        T.σRep V a X (hC.suspension.obj V X).property ((M a X).smul s x) =
          (M _ _).smul s (T.σRep V a X (hC.suspension.obj V X).property x)) ∧
      ∀ a X s x, T.σ a X (hC.line X.obj X.property) ((M a X).smul s x) =
        (M _ _).smul s (T.σ a X (hC.line X.obj X.property) x) :=
  ⟨T.stemModule hC, T.stem_smul_stemClass hC, T.map_stem_smul hC,
    fun a X V s x ↦ congrArg (fun f ↦ f.hom x) (T.stemMap_σRep hC.suspension a V X s),
    fun a X s x ↦ congrArg (fun f ↦ f.hom x) (T.stemMap_σ hC.suspension a X
      (hC.line X.obj X.property)
      (fun V ↦ hC.line _ (hC.suspension.obj V X).property) s)⟩

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for cohomology: the groups `h^a(X)` of a
stable equivariant cohomology theory are modules over the ring `ω₀ᴳ`. The class of `f : S^V → S^V`
acts by `x ↦ (σ^V)⁻¹ (f ∧ id)^* σ^V(x)`. The induced maps and the suspension maps are linear. -/
theorem exercise_II_8_13_9_cohomology (T : StableCohomologyTheory.{u, u, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory), Module (StableStem G) ((T.h a).obj (.op X)),
      (∀ a X (V : ComplexRep G) (f : SphereSelfMap G V) x,
        T.σRep V a X (hC.suspension.obj V X).property ((M a X).smul (stemClass f) x) =
          (T.h _).map (StableExtension.smashHom hC.suspension V f X).op
            (T.σRep V a X (hC.suspension.obj V X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s y,
        (T.h a).map f.op ((M a Y).smul s y) = (M a X).smul s ((T.h a).map f.op y)) ∧
      (∀ a X (V : ComplexRep G) s x,
        T.σRep V a X (hC.suspension.obj V X).property ((M a X).smul s x) =
          (M _ _).smul s (T.σRep V a X (hC.suspension.obj V X).property x)) ∧
      ∀ a X s x, T.σ a X (hC.line X.obj X.property) ((M a X).smul s x) =
        (M _ _).smul s (T.σ a X (hC.line X.obj X.property) x) :=
  ⟨T.stemModule hC, T.stem_smul_stemClass hC, T.map_stem_smul hC,
    fun a X V s x ↦ congrArg (fun f ↦ f.hom x) (T.stemMap_σRep hC.suspension a V X s),
    fun a X s x ↦ congrArg (fun f ↦ f.hom x) (T.stemMap_σ hC.suspension a X
      (hC.line X.obj X.property)
      (fun V ↦ hC.line _ (hC.suspension.obj V X).property) s)⟩

end Modules

/-! ### Exercise 5 of (9.16) -/

section Mackey

/-- **A Mackey structure on a stable equivariant homology theory**, p. 163: transformations
`f^! : h[S'] → h[S]` of stable homology theories for maps `f : S → S'` of finite `G`-sets, which are
functorial in `f`, satisfy the Mackey axiom (9.2) for pullback squares and are additive (9.3). -/
abbrev definition_II_9_mackeyStructure_stable (T : definition_II_6_8.{u, u, w} C A) :=
  T.MackeyStructure hC

/-- **A Mackey structure on a stable equivariant cohomology theory**, p. 163. -/
abbrev definition_II_9_mackeyStructure_stableCohomology
    (T : StableCohomologyTheory.{u, u, w} C A) :=
  T.MackeyStructure hC

/-- The Mackey functor `S ↦ h_a[S](X)` of a Mackey structure, p. 163. -/
def display_II_9_mackeyFunctor_stable (T : definition_II_6_8.{u, u, w} C A)
    (μ : definition_II_9_mackeyStructure_stable hC T) (a : A) (X : C.FullSubcategory) :
    MackeyFunctor.{u, w, u} G := μ.mackeyFunctor hC a X

/-- The Mackey functor `S ↦ h^a[S](X)` of a Mackey structure on a cohomology theory, p. 163. -/
def display_II_9_mackeyFunctor_stableCohomology (T : StableCohomologyTheory.{u, u, w} C A)
    (μ : definition_II_9_mackeyStructure_stableCohomology hC T) (a : A) (X : C.FullSubcategory) :
    MackeyFunctor.{u, w, u} G := μ.mackeyFunctor hC a X

/-- **Exercise II(9.16), 5**, p. 168, for homology: the canonical Mackey structure on a stable
equivariant homology theory. The transfers are described in `exercise_II_9_16_5_transfer`. -/
def exercise_II_9_16_5_homology (T : definition_II_6_8.{u, u, w} C A) :
    definition_II_9_mackeyStructure_stable hC T := T.canonicalMackeyStructure hC

/-- **Exercise II(9.16), 5**, p. 168, for cohomology: the canonical Mackey structure on a stable
equivariant cohomology theory. The transfers are described in
`exercise_II_9_16_5_transfer_cohomology`. -/
def exercise_II_9_16_5_cohomology (T : StableCohomologyTheory.{u, u, w} C A) :
    definition_II_9_mackeyStructure_stableCohomology hC T := T.canonicalMackeyStructure hC

/-- **The transfers of the canonical Mackey structure** in homology. For each complex representation
`V` and each embedding `S ⊂ V`, given by points with disjoint balls about them, the transfer of
`f : S → S'` corresponds under the suspension isomorphisms `σ^V` to the map which is induced by
`S^V ∧ S'⁺ ∧ X → S^V ∧ S⁺ ∧ X`, `v ∧ s' ∧ x ↦ c_s(v) ∧ s ∧ x`, where `s` is the point of `f⁻¹(s')`
whose ball contains `v`, and `c_s` is the collapse onto this ball. In particular the transfer does
not depend on the embedding. -/
theorem exercise_II_9_16_5_transfer (T : definition_II_6_8.{u, u, w} C A)
    {S S' : Action FintypeCat.{u} G} (f : S ⟶ S') (V : ComplexRep G) (p : SeparatedPoints G S.V V)
    (a : A) (X : C.FullSubcategory) :
    (((exercise_II_9_16_5_homology hC T).transfer f).t a).app X ≫
        T.σRep V a (hC.obj S.V X) (hC.suspension.obj V (hC.obj S.V X)).property =
      T.σRep V a (hC.obj S'.V X) (hC.suspension.obj V (hC.obj S'.V X)).property ≫
        (T.h _).map ((CollapseData.ofPoints p (BurnsideCat.toHom f)).transferHom hC X) :=
  (congrArg (· ≫ _) ((T.extension hC.suspension a).transfer_eq hC _
    (CollapseData.isHomotopicId_ofPoints p (BurnsideCat.toHom f)) X)).trans
      (T.extension_act_comp hC.suspension a V _)

/-- **The transfers of the canonical Mackey structure** in cohomology, for each embedding `S ⊂ V` in
a complex representation; see `exercise_II_9_16_5_transfer`. -/
theorem exercise_II_9_16_5_transfer_cohomology (T : StableCohomologyTheory.{u, u, w} C A)
    {S S' : Action FintypeCat.{u} G} (f : S ⟶ S') (V : ComplexRep G) (p : SeparatedPoints G S.V V)
    (a : A) (X : C.FullSubcategory) :
    (((exercise_II_9_16_5_cohomology hC T).transfer f).t a).app (.op X) ≫
        T.σRep V a (hC.obj S'.V X) (hC.suspension.obj V (hC.obj S'.V X)).property =
      T.σRep V a (hC.obj S.V X) (hC.suspension.obj V (hC.obj S.V X)).property ≫
        (T.h _).map ((CollapseData.ofPoints p (BurnsideCat.toHom f)).transferHom hC X).op :=
  (congrArg (·.unop ≫ _) ((T.extension hC.suspension a).transfer_eq hC _
    (CollapseData.isHomotopicId_ofPoints p (BurnsideCat.toHom f)) X)).trans
      (T.extension_act_comp hC.suspension a V _)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- **Embeddings exist**: each finite `G`-set embeds in a complex representation with disjoint balls
about its points. -/
theorem exercise_II_9_16_5_embedding (S : Action FintypeCat.{u} G) :
    ∃ V : ComplexRep G, Nonempty (SeparatedPoints G S.V V) :=
  ⟨CollapseData.permRep G S.V, ⟨CollapseData.permPoints G S.V⟩⟩

end Mackey

end TomDieck
