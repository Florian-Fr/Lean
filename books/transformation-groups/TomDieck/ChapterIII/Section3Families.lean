module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.CofinalExistence
public import TopComb.EquivariantHomotopy.LocalizationFamilies.InfiniteSphere
public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationExcision
public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationPairs
public import TomDieck.ChapterI.Section6

/-!
# Chapter III, Section 3. Localization and homology with families

T. tom Dieck, *Transformation Groups*, III.(3.11), (3.12) and (3.15), Exercise 5, pp. 194–197.

For (3.11) and (3.12) the group `G` is finite and `h` is a stable equivariant homology theory
(II.(6.8)) on a full subcategory `C` of the category of pointed `G`-spaces, graded over an abelian
group `A`. The theory is additive (`T.IsAdditive`), and `C` is closed under suspensions, mapping
cones, wedges and the formation of `E ∧ X` (`hC : IsFamilyStable C`); all pointed `G`-spaces form
such a category (`isFamilyStable_top`). A class of representations which contains `0` and is closed
under direct sums is a submonoid `S` of the monoid `ComplexRepClass G`.

* `𝔉_∞` is the set `univ` of all subgroups, `𝔉_S` is `eulerFamily S`.
* `E = (E₁, E₂)` is a pair of classifying spaces for `𝔉_∞` and `𝔉_S` (`IsFamilyPair`), with
  `E₂ ⊆ E₁` a closed `G`-cofibration.
* `h_a[𝔉_∞, 𝔉_S](X)` is the group `h_a(E ∧ X)`, where
  `E ∧ X = E₁ × X / (E₂ × X ∪ E₁ × {x₀})` is the object `hC.smashObj E hcof X`. A pair `(X, A)` of
  `G`-spaces is represented by the mapping cone of `A⁺ → X⁺`.
* `h_a[𝔉_S](X)` is the group `h_a(E₂⁺ ∧ X)`, with the object `hC.halfObj E.sub X`.
* `(S⁻¹h_*(X))_a` is `T.localizedPiece hC.suspension S X a`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.StableHomologyTheory Set

universe u v w

namespace TomDieck

/-! ### The family and the cofinal sequences -/

section Representations

variable {G : Type v} [Group G] [Finite G] {S : AddSubmonoid (ComplexRepClass G)}

omit [Finite G] in
/-- **The family `𝔉_S`** of the isotropy groups on the unit spheres of the representations of the
class `S`, p. 194. -/
theorem definition_III_3_11_family {H : Subgroup G} :
    H ∈ eulerFamily S ↔ ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ v : V, v ≠ 0 ∧ MulAction.stabilizer G v = H := .rfl

/-- **A subrepresentation is a direct summand**, used on p. 195. -/
theorem cofinal_III_3_11_directSummand {U V : ComplexRep G} (f : U →ₗ[ℂ] V)
    (hf : Function.Injective f) (hfG : ∀ (g : G) u, f (g • u) = g • f u) :
    ∃ (R : ComplexRep G) (e : U.prod R ≃ₗ[ℂ] V), (∀ (g : G) p, e (g • p) = g • e p) ∧
      ∀ u, e ((u, 0) : U × R) = f u :=
  ComplexRep.exists_isIsomorphic_prod_of_injective f hf hfG

variable (S) in
/-- **Cofinal sequences exist**, p. 195. -/
theorem cofinal_III_3_11_exists : Nonempty (CofinalSequence S) := CofinalSequence.nonempty S

variable (c : CofinalSequence S)

omit [Finite G] in
/-- **The union `V_∞ = ⋃ V_i` with the colimit topology**, p. 195: there are injective equivariant
linear maps `V_i → V_∞`, compatible with the inclusions `V_i ⊂ V_{i+1}`, whose images cover `V_∞`,
and a subset of `V_∞` is open if and only if its preimages in all `V_i` are open. -/
theorem union_III_3_11 :
    (∀ i, Function.Injective (c.incl i) ∧ ∀ (g : G) v, c.incl i (g • v) = g • c.incl i v) ∧
      (∀ i (v : c.V i), c.incl (i + 1) (c.iso i ((v, 0) : c.V i × c.W i)) = c.incl i v) ∧
        (∀ x : c.Union, ∃ i v, c.incl i v = x) ∧
          ∀ U : Set c.Union, IsOpen U ↔ ∀ i, IsOpen (c.incl i ⁻¹' U) :=
  ⟨fun i ↦ ⟨c.incl_injective i, c.incl_smul i⟩, c.incl_iso, fun x ↦
    let ⟨i, hi⟩ := c.exists_incl_eq x
    ⟨i, _, hi i le_rfl⟩, fun _ ↦ isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)⟩

end Representations

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : AddSubmonoid (ComplexRepClass G)}

/-- **`SV_∞` is a model for `E𝔉_S`**, p. 195. -/
theorem sphere_III_3_11 (c : CofinalSequence S) :
    IsFamilyClassifying (eulerFamily S) c.unionPair.sub := c.isFamilyClassifying_sphere

/-- **`(DV_∞, SV_∞)` is a pair of classifying spaces for `𝔉_∞` and `𝔉_S`**, p. 195, and
`SV_∞ ⊂ DV_∞` is a closed cofibration. -/
theorem pair_III_3_11 (c : CofinalSequence S) : IsFamilyPair univ (eulerFamily S) c.unionPair ∧
    IsGCofibration G (c.unionPair.sub : Set c.unionPair.carrier) :=
  ⟨c.isFamilyPair_unionPair, c.isGCofibration_unionPair⟩

/-! ### Proposition (3.11) -/

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)

include hT in
/-- **The second direct limit**, p. 195: the direct limit of the groups
`h_a((DV_i, SV_i) × X) = h_a(S^{V_i} ∧ X)` is isomorphic to `h_a((DV_∞, SV_∞) × X)` by the maps
induced by the inclusions. -/
theorem limit_III_3_11_union (c : CofinalSequence S) (X : C.FullSubcategory) (a : A) :
    ∃ θ : AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.suspension.obj (c.V i) X))
        (T.sphereTransition hC.suspension c X a) ≃+
          (T.h a).obj (hC.smashObj c.unionPair c.isGCofibration_unionPair X),
      ∀ i y, θ (AddCommGroup.DirectLimit.of _ _ i y) =
        (T.h a).map (diskSmashHom hC c.isGCofibration_unionPair (c.inclPair i) X) y :=
  ⟨sphereUnionEquiv c hC hT X a, sphereUnionEquiv_of c hC hT X a⟩

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair univ (eulerFamily S) E) (e : E.carrier) (he : ∀ g : G, g • e = e)

/-- **Proposition (3.11)**, p. 194. There are isomorphisms
`θ : (S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` for all `X` in `C` and all degrees `a` which

* are compatible with the canonical maps: `h_a(X) → (S⁻¹h_*(X))_a → h_a[𝔉_∞, 𝔉_S](X)` is induced by
  `x ↦ e ∧ x` for a fixed point `e` of `E₁`;
* are natural in `X`;
* commute with the suspension isomorphisms `σ^W` and `σ`;
* commute with the boundary maps `h_{a+1}(X, A) → h_a(A)`, where `(X, A)` stands for a pointed
  `G`-map `f : A → X` and its mapping cone. -/
theorem proposition_III_3_11 : ∃ θ : ∀ (X : C.FullSubcategory) (a : A),
    T.localizedPiece hC.suspension S X a ≃+ (T.h a).obj (hC.smashObj E hcof X),
    (∀ X a (x : (T.h a).obj X), θ X a (T.toLocalizedPiece hC.suspension S X a x) =
      (T.h a).map (pointHom hC hcof e he X) x) ∧
    (∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      θ Y a (T.localizedPieceMap hC.suspension S f a z) =
        (T.h a).map (smashHom hC hcof f) (θ X a z)) ∧
    (∀ (W : ComplexRep G) X a (z : T.localizedPiece hC.suspension S X a),
      θ (hC.suspension.obj W X) (a + T.ρ W.repClass)
          ⟨_, localizedSusp_mem hC.suspension W X a z.2⟩ =
        (T.h _).map (smashTwistHom hC hcof W X)
          (T.σRep W a (hC.smashObj E hcof X) (hC.suspension.obj W _).property (θ X a z))) ∧
    (∀ X a (z : T.localizedPiece hC.suspension S X a),
      θ (hC.lineObj X) (a + T.ι 1) ⟨_, localizedLineSusp_mem hC.suspension hC.line X a z.2⟩ =
        (T.h _).map (smashLineTwistHom hC hcof X)
          (T.σ a (hC.smashObj E hcof X) (hC.lineObj _).property (θ X a z))) ∧
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      θ X a (T.localizedPairBoundary hC S f a z) =
        familyPairBoundary hC hcof hE hT e he f a (θ (hC.coneObj f) (a + T.ι 1) z) :=
  ⟨localizationFamilyEquiv hC hcof hE hT e he,
    localizationFamilyEquiv_toLocalizedPiece hC hcof hE hT e he,
    localizationFamilyEquiv_naturality hC hcof hE hT e he,
    localizationFamilyEquiv_susp hC hcof hE hT e he,
    localizationFamilyEquiv_lineSusp hC hcof hE hT e he,
    localizationFamilyEquiv_pairBoundary hC hcof hE hT e he⟩

/-- **The two sides of (3.11) are homology theories**, p. 194: the long exact sequences of a pair,
that is, of a pointed `G`-map `f : X → Y` and its mapping cone, for `S⁻¹h_*` and `h_*[𝔉_∞, 𝔉_S]`. -/
theorem proposition_III_3_11_exact {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) :
    (Function.Exact (T.localizedPieceMap hC.suspension S f a)
        (T.localizedPieceMap hC.suspension S (coneInclHom hC f) a) ∧
      Function.Exact (T.localizedPieceMap hC.suspension S (coneInclHom hC f) (a + T.ι 1))
        (T.localizedPairBoundary hC S f a) ∧
      Function.Exact (T.localizedPairBoundary hC S f a)
        (T.localizedPieceMap hC.suspension S f a)) ∧
    Function.Exact ((T.h a).map (smashHom hC hcof f))
        ((T.h a).map (smashHom hC hcof (coneInclHom hC f))) ∧
      Function.Exact ((T.h (a + T.ι 1)).map (smashHom hC hcof (coneInclHom hC f)))
        (familyPairBoundary hC hcof hE hT e he f a) ∧
      Function.Exact (familyPairBoundary hC hcof hE hT e he f a)
        ((T.h a).map (smashHom hC hcof f)) :=
  ⟨⟨T.exact_localized_coneIncl hC S f a, T.exact_localized_pairBoundary hC S f a,
    T.exact_localizedPairBoundary_map hC S f a⟩,
    exact_family_coneIncl hC hcof hE hT e he f a, exact_familyPairBoundary hC hcof hE hT e he f a,
    exact_familyPairBoundary_map hC hcof hE hT e he f a⟩

include hE hT in
/-- **The Euler classes of the class `S` act on `h_*[𝔉_∞, 𝔉_S](X)` by isomorphisms, and
`h_*[𝔉_S](X)` is annihilated by them**; the two facts behind (3.11), pp. 194–195. -/
theorem proposition_III_3_11_euler (X : C.FullSubcategory) :
    (∀ V : ComplexRep G, ComplexRepClass.mk V ∈ S →
      Function.Bijective (T.euler hC.suspension V (hC.smashObj E hcof X))) ∧
    ∀ (a : A) (x : (T.h a).obj (hC.halfObj E.sub X)), ∃ V : ComplexRep G,
      ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC.suspension V a _ x = 0 :=
  ⟨fun V hV ↦ T.bijective_euler_relSmash V hC hcof hE hV X, fun a x ↦
    (T.toLocalized_eq_zero_iff hC.suspension _ a x).1 (T.isEulerAcyclic_sub hC hT hE X a x)⟩

/-! ### Remark (3.12) -/

include hcof hE hT in
/-- **Remark (3.12)**, p. 195: there are homomorphisms `∂ : (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X)`,
natural in `X`, such that

`h_{a+1}(X) → (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X) → h_a(X) → (S⁻¹h_*(X))_a`

is exact. -/
theorem remark_III_3_12 : ∃ δ : ∀ (X : C.FullSubcategory) (a : A),
    T.localizedPiece hC.suspension S X (a + T.ι 1) →+ (T.h a).obj (hC.halfObj E.sub X),
    (∀ X a, Function.Exact (T.toLocalizedPiece hC.suspension S X (a + T.ι 1)) (δ X a) ∧
      Function.Exact (δ X a) ((T.h a).map (projHom hC E.sub X)) ∧
      Function.Exact ((T.h a).map (projHom hC E.sub X))
        (T.toLocalizedPiece hC.suspension S X a)) ∧
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      δ Y a (T.localizedPieceMap hC.suspension S f (a + T.ι 1) z) =
        (T.h a).map (smashHom hC (isGCofibration_bot G) f : hC.halfObj E.sub X ⟶ hC.halfObj E.sub Y)
          (δ X a z) := by
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  exact ⟨localizationBoundary hC hcof hE hT e he, fun X a ↦
    ⟨exact_toLocalizedPiece_boundary hC hcof hE hT e he X a,
      exact_boundary_proj hC hcof hE hT e he X a,
      exact_proj_toLocalizedPiece hC hcof hE hT e he X a⟩,
    localizationBoundary_naturality hC hcof hE hT e he⟩

omit [DecidableEq A] in
include hE in
/-- **The excision isomorphism for homology with families**, (3.12), p. 195: for a pointed
`G`-complex `X` of arbitrary dimension the inclusion of `X^S`, with the base point added, induces
isomorphisms `h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`. -/
theorem remark_III_3_12_excision (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective ((T.h a).map
      (smashHom hC hcof (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS))) :=
  bijective_map_smashHom_localizedSub hC hcof hE X K hXS a

include hT in
/-- **The localization theorem (3.9) for additive homology theories without a condition on the
dimension**; it corresponds to the excision isomorphism under (3.11), p. 195. -/
theorem display_III_3_9_additive (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective (T.localizedPieceMap hC.suspension S
      (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS) a) :=
  bijective_localizedPieceMap_localizedSub hC hT X K hXS a

/-! ### Exercise 5 of (3.15) -/

section Exercise

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (h : GHomologyTheory.{v} G) {𝔉 : Set (Subgroup G)}

omit [IsTopologicalGroup G] in
/-- An isotropy family contains with `H` also `g H g⁻¹`, p. 46. -/
theorem family_III_3_15_5_conj (h𝔉 : IsIsotropyFamily 𝔉) :
    ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉 := fun H hH g ↦
  h𝔉.2 H hH _ g⁻¹ fun k ↦ ⟨by rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh,
    fun hk ↦ ⟨_, hk, by simp [mul_assoc]⟩⟩

/-- **Exercise III.(3.15), 5**, p. 197, for a pair `(E₁, E₂)` of classifying spaces of an arbitrary
set of subgroups `𝔉₁` and an open family `𝔉`. -/
theorem exercise_III_3_15_5_pair {𝔉₁ : Set (Subgroup G)} {E : GTopPair G}
    (hE : IsFamilyPair 𝔉₁ 𝔉 E) (h𝔉 : IsIsotropyFamily 𝔉) (hopen : IsOpenFamily 𝔉) {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) ∅) (q : ℤ) :
    Function.Bijective ((h.relative E hE.halo).map q
      (GTopPair.fromSub ⟨X, isotropyComplement 𝔉 (family_III_3_15_5_conj h𝔉) X⟩)) :=
  h.bijective_relative_isotropyComplement _ hopen hE K q

/-- **Exercise III.(3.15), 5**, p. 197. Let `X` be a `G`-complex, `𝔉` an open family and `𝔉_∞` the
family of all closed subgroups. The inclusion of `X^𝔉 = {x | G_x ∉ 𝔉}` induces isomorphisms
`h_q[𝔉_∞, 𝔉](X^𝔉) ≅ h_q[𝔉_∞, 𝔉](X)`. The condition on the inverse limit over the neighbourhoods of
`X^𝔉` is not needed. -/
theorem exercise_III_3_15_5 (h𝔉 : IsIsotropyFamily 𝔉) (hopen : IsOpenFamily 𝔉) {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) ∅) (q : ℤ) :
    Function.Bijective ((h.familyTheory {H | IsClosed (H : Set G)} 𝔉).map q
      (GTopPair.fromSub ⟨X, isotropyComplement 𝔉 (family_III_3_15_5_conj h𝔉) X⟩)) :=
  exercise_III_3_15_5_pair h (isFamilyPair_familyPair fun H hH ↦ h𝔉.1 H hH) h𝔉 hopen K q

end Exercise

end TomDieck
