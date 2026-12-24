module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.LineExchange
public import TopComb.EquivariantHomotopy.CohomotopyProducts.TheoryProducts

/-!
# Signs in the compatibility of stable maps with the suspension isomorphism of the line

Let `F` be a half exact functor with suspension isomorphisms `σ : F(X) ≅ F(S¹ ∧ X)`. A stable map
`z : S^U ∧ X → S^V ∧ Y` with `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` for complex representations `U₀`,
`V₀` induces a map `F(X) → F(Y)`. The suspension `S¹ ∧ z` has, after the exchange of the line with
the representations, the same property for `S¹ ∧ X` and `S¹ ∧ Y`, and the two maps correspond to
each other under `σ` up to the sign `(-1)^{m-n}`. The suspension isomorphisms of the complex
representations are compatible with the maps without a sign. The results are applied to the products
of equivariant theories with stable cohomotopy
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `SuspensionFunctor.line_sph_twist`: the exchange of the suspension isomorphisms of the line and of
  `V ⊕ ℝⁿ`, with the sign `(-1)ⁿ`.
* `SuspensionFunctor.line_stableMap`: the suspension of a stable map, with the sign.

The automorphism `(-1)ⁿ` on the elements of degree `(a, n) ∈ R(G) × ℤ` and the products with stable
cohomotopy are treated in `TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

theorem zsmul_exchange {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
    {X X' Y Y' U U' V V' BU BV : 𝒟} {b : X ⟶ X'} {b' : Y ⟶ Y'} {z : X ⟶ Y} {z' : X' ⟶ Y'}
    {u : X ⟶ U} {v : Y ⟶ V} {u' : X' ⟶ U'} {v' : Y' ⟶ V'} {e : U ⟶ V} {e' : U' ⟶ V'}
    {bu : U ⟶ BU} {bv : V ⟶ BV} {be : BU ⟶ BV} {t₁ : U' ⟶ BU} {t₂ : V' ⟶ BV} {c₁ c₂ : ℤ}
    (h1 : z' ≫ v' = u' ≫ e') (h2 : z ≫ v = u ≫ e) (h3 : bu ≫ be = e ≫ bv)
    (h4 : e' ≫ t₂ = t₁ ≫ be) (h5 : b ≫ u' ≫ t₁ = c₁ • (u ≫ bu))
    (h6 : b' ≫ v' ≫ t₂ = c₂ • (v ≫ bv)) :
    c₂ • ((b ≫ z') ≫ v') ≫ t₂ = c₁ • ((z ≫ b') ≫ v') ≫ t₂ := by
  have h7 : ((b ≫ z') ≫ v') ≫ t₂ = c₁ • (z ≫ v ≫ bv) := by
    simp only [Category.assoc]
    rw [reassoc_of% h1, h4]
    have h8 := congrArg (· ≫ be) h5
    simp only [Category.assoc, Preadditive.zsmul_comp] at h8
    rw [h8, h3, reassoc_of% h2]
  have h9 : ((z ≫ b') ≫ v') ≫ t₂ = c₂ • (z ≫ v ≫ bv) := by
    simp only [Category.assoc]
    rw [h6, Preadditive.comp_zsmul]
  rw [h7, h9, smul_comm]

namespace SuspensionFunctor

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (S : SuspensionFunctor hC F)

omit [C.IsClosedUnderIsomorphisms] in
/-- The value of the suspension of a stable map with the line. -/
theorem line_onStable_suspend {X Y : C.FullSubcategory}
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    S.line X ≫ S.extension.onStable (hC.lineObj X) (hC.lineObj Y)
        (StableClasses.suspend (TrivialRep G 1) z) =
      S.extension.onStable X Y z ≫ S.line Y := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.obj M.rep X ⟶ hC.suspension.obj M.rep Y := ObjectProperty.homMk f
  let k' : hC.suspension.obj M.rep (hC.lineObj X) ⟶ hC.suspension.obj M.rep (hC.lineObj Y) :=
    ObjectProperty.homMk (suspendMap (TrivialRep G 1) f)
  have h1 := S.extension.onStable_mk M.rep k
  have h2 : S.extension.onStable (hC.lineObj X) (hC.lineObj Y)
      (StableClasses.suspend (TrivialRep G 1) (stableClass (.mk f))) = S.extension.act M.rep k' :=
    (congrArg _ (StableClasses.suspend_stableClass (TrivialRep G 1) _)).trans
      (S.extension.onStable_mk M.rep k')
  refine (congrArg (S.line X ≫ ·) h2).trans (Eq.trans ?_ (congrArg (· ≫ S.line Y) h1).symm)
  rw [← cancel_mono (S.rep M.rep (hC.lineObj Y)), Category.assoc, Category.assoc, act_comp_rep,
    S.rep_twist, reassoc_of% S.act_comp_rep M.rep k, reassoc_of% S.rep_twist M.rep X,
    reassoc_of% S.line_naturality k, ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep M.rep X ≫ S.line _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine hom_ext_apply fun y ↦ ?_
  induction y using Smash.mk_induction with
  | h a z =>
    cases a with
    | infty =>
      refine (congrArg _ (Smash.mk_left _)).trans (Eq.trans ?_ (congrArg _ (Smash.mk_left _)).symm)
      exact ((twist (TrivialRep G 1) M.rep X.obj ≫ k'.hom).2).trans
        (((suspension (TrivialRep G 1)).map k.hom ≫ twist (TrivialRep G 1) M.rep Y.obj).2).symm
    | coe a => exact suspendMap_insertPoint f a z

section Signs

variable [Preadditive 𝒟] (hF : IsHalfExact F)

/-- The exchange map `S¹ ∧ S^A ∧ X → S^A ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev lineSphTwist (hC : IsTransferStable C) (A : GradedRep G) (X : C.FullSubcategory) :
    hC.lineObj (hC.sph A X) ⟶ hC.sph A (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) A.Space X.obj)

/-- The exchange map `S^A ∧ S¹ ∧ X → S¹ ∧ S^A ∧ X` as a morphism of `C`. -/
abbrev sphLineTwist (hC : IsTransferStable C) (A : GradedRep G) (X : C.FullSubcategory) :
    hC.sph A (hC.lineObj X) ⟶ hC.lineObj (hC.sph A X) :=
  ObjectProperty.homMk (twist A.Space (TrivialRep G 1) X.obj)

include hF in
/-- **The exchange of the suspension isomorphisms of the line and of `V ⊕ ℝⁿ`** has the sign
`(-1)ⁿ`. -/
theorem line_sph_twist (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) :
    S.line X ≫ S.sph ⟨V, n⟩ (hC.lineObj X) =
      ((-1 : ℤ) ^ n) • (S.sph ⟨V, n⟩ X ≫ S.line (hC.sph ⟨V, n⟩ X) ≫
        F.map (lineSphTwist hC ⟨V, n⟩ X)) := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero, one_smul, sph_zero, sph_zero, reassoc_of% S.rep_twist V X, Category.assoc,
      reassoc_of% S.line_naturality (hC.repRelabelHom V X), ← F.map_comp, ← F.map_comp]
    refine congrArg (S.rep V X ≫ S.line _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    refine smash₂_ext fun l a x ↦ ?_
    exact (comp_eq_of_eq (twist (TrivialRep G 1) V X.obj)
      (repRelabel V ((suspension (TrivialRep G 1)).obj X.obj)) (twist_mk X.obj l a x)
        (relabel_mk _ (repMarking V).map_smul ((suspension (TrivialRep G 1)).obj X.obj) a
          (Smash.mk l x))).trans
      (comp_eq_of_eq ((suspension (TrivialRep G 1)).map (repRelabel V X.obj))
        (twist (TrivialRep G 1) (GradedRep.Space ⟨V, 0⟩) X.obj) (suspension_map_mk _ l
          (relabel_mk _ (repMarking V).map_smul X.obj a x)) (twist_mk X.obj l _ x)).symm
  | succ n ih =>
    have h1 : S.line X ≫ S.line (hC.lineObj X) =
        -(S.line X ≫ S.line (hC.lineObj X) ≫ F.map (lineTwistHom hC X)) := by
      rw [S.map_twist_line hF X, Preadditive.comp_neg, Preadditive.comp_neg, neg_neg,
        Category.comp_id]
    have h2 := S.sph_naturality ⟨V, n⟩ (lineTwistHom hC X)
    rw [sph_succ, sph_succ, reassoc_of% h1, Preadditive.neg_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% ih (hC.lineObj X)]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    rw [reassoc_of% S.line_naturality (hC.linePushHom V n X), pow_succ, mul_neg_one, neg_smul]
    simp only [← F.map_comp]
    refine congrArg (fun k ↦ -((-1 : ℤ) ^ n • (S.line X ≫ S.sph ⟨V, n⟩ (hC.lineObj X) ≫
      S.line _ ≫ F.map k))) (ObjectProperty.hom_ext _ ?_)
    refine smash₃_ext fun l a l' x ↦ ?_
    let χ := (lineMarking G).lin (lineSumIso V n)
    have hχ := (lineMarking G).lin_smul (lineSumIso V n)
    have h3 := comp_eq_of_eq (twist (TrivialRep G 1) (GradedRep.Space ⟨V, n⟩)
      ((suspension (TrivialRep G 1)).obj X.obj))
      ((suspension (GradedRep.Space ⟨V, n⟩)).map (twist (TrivialRep G 1) (TrivialRep G 1) X.obj) ≫
        linePush V n ((suspension (TrivialRep G 1)).obj X.obj))
      (twist_mk ((suspension (TrivialRep G 1)).obj X.obj) l a (Smash.mk l' x))
      (comp_eq_of_eq ((suspension (GradedRep.Space ⟨V, n⟩)).map _)
        (linePush V n ((suspension (TrivialRep G 1)).obj X.obj))
        (suspension_map_mk _ a (twist_mk X.obj l l' x))
          (push_mk χ hχ ((suspension (TrivialRep G 1)).obj X.obj) a l' (Smash.mk l x)))
    have h4 := comp_eq_of_eq ((suspension (TrivialRep G 1)).map (linePush V n X.obj))
      (twist (TrivialRep G 1) (GradedRep.Space ⟨V, n + 1⟩) X.obj)
      (suspension_map_mk _ l (push_mk χ hχ X.obj a l' x)) (twist_mk X.obj l _ x)
    exact h3.trans h4.symm

omit [Preadditive 𝒟] in
theorem lineSphTwist_comp_sphLineTwist (A : GradedRep G) (X : C.FullSubcategory) :
    F.map (lineSphTwist hC A X) ≫ F.map (sphLineTwist hC A X) = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (ObjectProperty.hom_ext _ (twist_twist X.obj))

omit [Preadditive 𝒟] in
theorem sphLineTwist_comp_lineSphTwist (A : GradedRep G) (X : C.FullSubcategory) :
    F.map (sphLineTwist hC A X) ≫ F.map (lineSphTwist hC A X) = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (ObjectProperty.hom_ext _ (twist_twist X.obj))

include hF in
/-- **The suspension of a stable map with the line.** Let `w'` be a stable map
`S^U ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which corresponds to the suspension `S¹ ∧ w` of a stable map
`w : S^U ∧ X → S^V ∧ Y` under the exchange maps. Then the maps induced by `w'` and `w` correspond to
each other under the suspension isomorphisms of the line, up to the sign `(-1)^{m + n}` for
`U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`. -/
theorem line_stableMap {P : DegreePair G} {X Y : C.FullSubcategory} (w : P.Classes X.obj Y.obj)
    (w' : P.Classes (hC.lineObj X).obj (hC.lineObj Y).obj)
    (h : (StableClasses.map (.id G Smash.base) (twistMap Y.obj.smul_pt P.2.Space (TrivialRep G 1))
        w' : StableClasses (suspBase P.1.Space (suspBase (TrivialRep G 1) X.obj.smul_pt))
          (suspBase (TrivialRep G 1) (suspBase P.2.Space Y.obj.smul_pt))) =
      StableClasses.map (twistMap X.obj.smul_pt P.1.Space (TrivialRep G 1)) (.id G Smash.base)
        (StableClasses.suspend (TrivialRep G 1) w)) :
    S.line X ≫ S.stableMap w' =
      ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (S.stableMap w ≫ S.line Y) := by
  have h1 := S.stableMap_comp_sph w'
  have h2 := S.stableMap_comp_sph w
  have h3 := S.line_onStable_suspend (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) w
  have h4 : S.extension.onStable (hC.sph P.1 (hC.lineObj X)) (hC.sph P.2 (hC.lineObj Y)) w' ≫
      F.map (sphLineTwist hC P.2 Y) = F.map (sphLineTwist hC P.1 X) ≫
        S.extension.onStable (hC.lineObj (hC.sph P.1 X)) (hC.lineObj (hC.sph P.2 Y))
          (StableClasses.suspend (TrivialRep G 1) w) := by
    have h5 := S.extension.onStable_map (𝟙 (hC.sph P.1 (hC.lineObj X))) (sphLineTwist hC P.2 Y) w'
    have h6 := S.extension.onStable_map (sphLineTwist hC P.1 X)
      (𝟙 (hC.lineObj (hC.sph P.2 Y))) (StableClasses.suspend (TrivialRep G 1) w)
    rw [F.map_id, Category.id_comp] at h5
    rw [F.map_id, Category.comp_id] at h6
    exact h5.symm.trans (Eq.trans (congrArg _ h) h6)
  have h7 : ∀ (A : GradedRep G) (Z : C.FullSubcategory), S.line Z ≫ S.sph A (hC.lineObj Z) ≫
      F.map (sphLineTwist hC A Z) = ((-1 : ℤ) ^ A.n) • (S.sph A Z ≫ S.line (hC.sph A Z)) := by
    intro A Z
    rw [reassoc_of% S.line_sph_twist hF A.rep A.n Z]
    simp only [Preadditive.zsmul_comp, Category.assoc]
    rw [lineSphTwist_comp_sphLineTwist, Category.comp_id]
  have h8 := zsmul_exchange h1 h2 h3 h4 (h7 P.1 X) (h7 P.2 Y)
  have hi : IsIso (F.map (sphLineTwist hC P.2 Y)) :=
    ⟨F.map (lineSphTwist hC P.2 Y), sphLineTwist_comp_lineSphTwist P.2 Y,
      lineSphTwist_comp_sphLineTwist P.2 Y⟩
  rw [← cancel_mono (S.sph P.2 (hC.lineObj Y)), ← cancel_mono (F.map (sphLineTwist hC P.2 Y))]
  have h9 := congrArg (((-1 : ℤ) ^ P.2.n) • ·) h8
  simp only [smul_smul, ← pow_add] at h9
  rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, add_comm] at h9
  rw [h9]
  simp only [Preadditive.zsmul_comp]

end Signs

end SuspensionFunctor

end TopComb
