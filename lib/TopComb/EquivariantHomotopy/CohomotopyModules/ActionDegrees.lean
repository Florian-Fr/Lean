module

public import TopComb.EquivariantHomotopy.CohomotopyModules.TheoryModules

/-!
# The degrees of the action of stable cohomotopy

Let `h` be a stable equivariant homology or cohomology theory, with groups graded by a group `A`,
and let `δ : R(G) × ℤ → A` be the homomorphism of the degrees. The product with an element of the
group `ω_b` of the stable maps `S^U → S^V`, `b = U - V`, is a map `h_a(X) → h_{a + δ(b)}(X)` for a
homology theory and a map `h^a(X) → h^{a - δ(b)}(X)` for a cohomology theory. In particular a stable
map `S^m → S^n` of integral degree acts by `h^a(X) → h^{a + n - m}(X)`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `StableHomologyTheory.smul_ofDegree`, `StableCohomologyTheory.smul_ofDegree`
* `SuspensionFunctor.op_line`: the operators of stable maps `S^V → S^W` of complex representations
  commute with the suspension isomorphism of the line.
* `CohomotopyRing.integralSubring`: the elements of integral degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-! ### The suspension isomorphism of the line -/

section Line

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (S : SuspensionFunctor hC F)

/-- The operators of stable maps `S^V → S^W` of complex representations commute with the suspension
isomorphisms of all representations `B = E ⊕ ℝⁿ`. -/
theorem SuspensionFunctor.op_sph_of_complex {V W : ComplexRep G}
    (z : Classes (pointedZeroSphere G) (pointedZeroSphere G) ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G))
    (B : GradedRep G) (X : C.FullSubcategory) :
    S.sph B X ≫ S.op z (hC.sph B X) = S.op z X ≫ S.sph B X := by
  let P : DegreePair G := (⟨V, 0⟩, ⟨W, 0⟩)
  let t : ∀ A : GradedRep G, hC.sph A (hC.sph B X) ⟶ hC.sph B (hC.sph A X) := fun A ↦
    ObjectProperty.homMk (twist A.Space B.Space X.obj)
  let t' : ∀ A : GradedRep G, hC.sph B (hC.sph A X) ⟶ hC.sph A (hC.sph B X) := fun A ↦
    ObjectProperty.homMk (twist B.Space A.Space X.obj)
  have ht : ∀ A, t A ≫ t' A = 𝟙 _ := fun A ↦ ObjectProperty.hom_ext _ (twist_twist X.obj)
  have ht' : ∀ A, t' A ≫ t A = 𝟙 _ := fun A ↦ ObjectProperty.hom_ext _ (twist_twist X.obj)
  have hi : ∀ A, IsIso (t A) := fun A ↦ ⟨t' A, ht A, ht' A⟩
  rw [← cancel_mono (S.sph P.2 (hC.sph B X)), ← cancel_mono (F.map (t P.2))]
  have h1 := S.stableMap_comp_sph (P.smashWith (hC.sph B X).obj z)
  have h2 := S.stableMap_comp_sph (P.smashWith X.obj z)
  have h3 := S.sph_onStable_suspend B (X := hC.sph P.1 X) (Y := hC.sph P.2 X)
    (P.smashWith X.obj z)
  have h4 : S.extension.onStable (hC.sph P.1 (hC.sph B X)) (hC.sph P.2 (hC.sph B X))
      (P.smashWith (hC.sph B X).obj z) ≫ F.map (t P.2) =
        F.map (t P.1) ≫ S.extension.onStable (hC.sph B (hC.sph P.1 X)) (hC.sph B (hC.sph P.2 X))
          (StableClasses.suspend B.Space (P.smashWith X.obj z)) := by
    have h5 := S.extension.onStable_map (𝟙 (hC.sph P.1 (hC.sph B X))) (t P.2)
      (P.smashWith (hC.sph B X).obj z)
    have h6 := S.extension.onStable_map (t P.1) (𝟙 (hC.sph B (hC.sph P.2 X)))
      (StableClasses.suspend B.Space (P.smashWith X.obj z))
    rw [F.map_id, Category.id_comp] at h5
    rw [F.map_id, Category.comp_id] at h6
    refine h5.symm.trans (Eq.trans (congrArg _ ?_) h6)
    exact StableClasses.map_twistMap_smashSpace B.Space X.obj.smul_pt z
  have h7 : ∀ E : ComplexRep G, S.sph ⟨E, 0⟩ X ≫ S.sph B (hC.sph ⟨E, 0⟩ X) =
      S.sph B X ≫ S.sph ⟨E, 0⟩ (hC.sph B X) ≫ F.map (t ⟨E, 0⟩) := fun E ↦ by
    have h8 := S.sph_sph_twist B E X
    rw [reassoc_of% h8]
    have h9 : F.map (t' ⟨E, 0⟩) ≫ F.map (t ⟨E, 0⟩) = 𝟙 _ := by
      rw [← F.map_comp, ht', F.map_id]
    exact (congrArg (S.sph ⟨E, 0⟩ X ≫ S.sph B _ ≫ ·) h9 |>.trans (by rw [Category.comp_id])).symm
  exact exchange_aux h1 h2 h3 h4 (h7 V) (h7 W)

/-- **The operators of stable maps `S^V → S^W` of complex representations commute with the
suspension isomorphism of the line.** -/
theorem SuspensionFunctor.op_line {V W : ComplexRep G}
    (z : Classes (pointedZeroSphere G) (pointedZeroSphere G) ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G))
    (X : C.FullSubcategory) :
    S.line X ≫ S.op z (hC.lineObj X) = S.op z X ≫ S.line X := by
  have h1 := S.op_sph_of_complex z ⟨.zero G, 1⟩ X
  have h2 := S.op_sph_of_complex z ⟨.zero G, 0⟩ (hC.lineObj X)
  have h3 := S.op_naturality z (hC.linePushHom (.zero G) 0 X)
  rw [S.sph_succ, Category.assoc, Category.assoc, ← h3, reassoc_of% h2] at h1
  rw [← cancel_mono (S.sph ⟨.zero G, 0⟩ (hC.lineObj X) ≫ F.map (hC.linePushHom (.zero G) 0 X)),
    Category.assoc, Category.assoc]
  exact h1

end Line

/-! ### Degrees of morphisms -/

section Degrees

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}

/-- A notion of degree for the morphisms between the values of a functor with suspension
isomorphisms: the induced maps have degree `0`, the suspension isomorphisms have degrees which
depend only on the representation, and degrees add under composition. -/
structure SuspensionFunctor.DegreeRelation (S : SuspensionFunctor hC F) (A : Type*)
    [AddCommGroup A] where
  /-- The morphism has degree `a`. -/
  Has : ∀ {X Y : C.FullSubcategory}, (F.obj X ⟶ F.obj Y) → A → Prop
  /-- The degree of the suspension isomorphism of `V`. -/
  ρ : ComplexRep G → A
  /-- The degree of the suspension isomorphism of the line. -/
  ι : A
  comp : ∀ {X Y Z : C.FullSubcategory} {f : F.obj X ⟶ F.obj Y} {g : F.obj Y ⟶ F.obj Z} {a b : A},
    Has f a → Has g b → Has (f ≫ g) (a + b)
  map : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y), Has (F.map f) 0
  rep : ∀ V X, Has (S.rep V X) (ρ V)
  rep_inv : ∀ V X, Has (inv (S.rep V X)) (-ρ V)
  line : ∀ X, Has (S.line X) ι
  line_inv : ∀ X, Has (inv (S.line X)) (-ι)

namespace SuspensionFunctor.DegreeRelation

variable {S : SuspensionFunctor hC F} {A : Type*} [AddCommGroup A] (H : S.DegreeRelation A)

/-- The degree of the suspension isomorphism of `V ⊕ ℝⁿ`. -/
def deg (U : GradedRep G) : A := H.ρ U.rep + U.n • H.ι

theorem has_sph (U : GradedRep G) (X : C.FullSubcategory) : H.Has (S.sph U X) (H.deg U) := by
  obtain ⟨V, n⟩ := U
  induction n generalizing X with
  | zero =>
    have h := H.comp (H.rep V X) (H.map (hC.repRelabelHom V X))
    rwa [add_zero, ← add_zero (H.ρ V), ← zero_nsmul H.ι] at h
  | succ n ih =>
    have h := H.comp (H.line X) (H.comp (ih (hC.lineObj X)) (H.map (hC.linePushHom V n X)))
    have h1 : H.ι + (H.deg ⟨V, n⟩ + 0) = H.deg ⟨V, n + 1⟩ := by
      simp only [deg, succ_nsmul]
      abel
    rwa [h1] at h

theorem has_inv_sph (U : GradedRep G) (X : C.FullSubcategory) :
    H.Has (inv (S.sph U X)) (-H.deg U) := by
  obtain ⟨V, n⟩ := U
  induction n generalizing X with
  | zero =>
    have h := H.comp (H.map (inv (hC.repRelabelHom V X))) (H.rep_inv V X)
    have h2 : inv (S.sph ⟨V, 0⟩ X) = F.map (inv (hC.repRelabelHom V X)) ≫ inv (S.rep V X) :=
      IsIso.inv_eq_of_hom_inv_id (by
        rw [S.sph_zero, Category.assoc, ← F.map_comp_assoc, IsIso.hom_inv_id, F.map_id,
          Category.id_comp, IsIso.hom_inv_id])
    rw [h2]
    have h1 : 0 + -H.ρ V = -H.deg ⟨V, 0⟩ := by simp only [deg, zero_nsmul]; abel
    rwa [h1] at h
  | succ n ih =>
    have h := H.comp (H.map (inv (hC.linePushHom V n X)))
      (H.comp (ih (hC.lineObj X)) (H.line_inv X))
    have h2 : inv (S.sph ⟨V, n + 1⟩ X) = F.map (inv (hC.linePushHom V n X)) ≫
        inv (S.sph ⟨V, n⟩ (hC.lineObj X)) ≫ inv (S.line X) :=
      IsIso.inv_eq_of_hom_inv_id (by
        rw [S.sph_succ, Category.assoc, Category.assoc, ← F.map_comp_assoc, IsIso.hom_inv_id,
          F.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id])
    rw [h2]
    have h1 : 0 + (-H.deg ⟨V, n⟩ + -H.ι) = -H.deg ⟨V, n + 1⟩ := by
      simp only [deg, succ_nsmul]
      abel
    rwa [h1] at h

/-- **The operator of a stable map `S^U → S^V` has the degree `U - V`.** -/
theorem has_op {P : DegreePair G} (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G))
    (X : C.FullSubcategory) : H.Has (S.op z X) (H.deg P.1 - H.deg P.2) := by
  obtain ⟨M, c, hc⟩ := exists_stableClass_eq (P.smashWith X.obj z)
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.obj M.rep (hC.sph P.1 X) ⟶ hC.suspension.obj M.rep (hC.sph P.2 X) :=
    ObjectProperty.homMk f
  have h1 : S.extension.onStable (hC.sph P.1 X) (hC.sph P.2 X) (P.smashWith X.obj z) =
      S.rep M.rep _ ≫ F.map k ≫ inv (S.rep M.rep _) :=
    (congrArg _ hc.symm).trans (S.extension.onStable_mk M.rep k)
  have h2 := H.comp (H.has_sph P.1 X) (H.comp (H.comp (H.rep M.rep (hC.sph P.1 X))
    (H.comp (H.map k) (H.rep_inv M.rep (hC.sph P.2 X)))) (H.has_inv_sph P.2 X))
  have h3 : H.deg P.1 + (H.ρ M.rep + (0 + -H.ρ M.rep) + -H.deg P.2) = H.deg P.1 - H.deg P.2 := by
    abel
  rw [h3] at h2
  refine (congrArg (H.Has · _) ?_).mpr h2
  exact congrArg (fun k ↦ S.sph P.1 X ≫ k ≫ inv (S.sph P.2 X)) h1

end SuspensionFunctor.DegreeRelation

end Degrees

/-! ### The degrees for homology and cohomology theories -/

section Theories

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C) {A : Type v} [AddCommGroup A] [DecidableEq A]

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [DecidableEq A] in
theorem degree_sub_eq (δ : repRing ℂ G × ℤ →+ A) (P : DegreePair G) :
    (δ (P.1.rep.repClass, 0) + P.1.n • δ (0, 1)) - (δ (P.2.rep.repClass, 0) + P.2.n • δ (0, 1)) =
      δ P.degree := by
  have h1 : ∀ U : GradedRep G, δ (U.rep.repClass, 0) + U.n • δ (0, 1) = δ U.degree := fun U ↦ by
    rw [← map_nsmul, ← map_add]
    refine congrArg δ (Prod.ext ?_ ?_)
    · change U.rep.repClass + U.n • (0 : repRing ℂ G) = _
      rw [nsmul_zero, add_zero]
      rfl
    · change (0 : ℤ) + U.n • (1 : ℤ) = _
      rw [nsmul_one, zero_add]
      rfl
  rw [h1, h1, ← map_sub]
  rfl

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- The degrees of the homomorphisms between the sums of the groups of a homology theory. -/
def degreeRelation : (T.totalSuspension hC).DegreeRelation A where
  Has {X Y} k d := ∀ (a b : A) (_ : b = a + d) (x : (T.h a).obj X), ∃ y : (T.h b).obj Y,
    k.hom (.of (fun a ↦ (T.h a).obj X) a x : T.Total X) = .of (fun a ↦ (T.h a).obj Y) b y
  ρ V := T.degreeHom (V.repClass, 0)
  ι := T.degreeHom (0, 1)
  comp {X Y Z f g a b} hf hg c d hd x := by
    obtain ⟨y, hy⟩ := hf c (c + a) rfl x
    obtain ⟨z, hz⟩ := hg (c + a) d (hd.trans (add_assoc _ _ _).symm) y
    exact ⟨z, (congrArg g.hom hy).trans hz⟩
  map f a b hb x := by
    obtain rfl : b = a := hb.trans (add_zero a)
    exact ⟨_, T.push_of f b x⟩
  rep V X a b hb x := by
    obtain rfl : b = a + T.ρ V.repClass := hb.trans (congrArg (a + ·) (by
      change T.ρ V.repClass + T.ι 0 = _
      rw [map_zero, add_zero]))
    exact ⟨_, T.susp_of hC.suspension V X a x⟩
  rep_inv V X a b hb x := by
    obtain rfl : a = b + T.ρ V.repClass := by
      have h1 : T.degreeHom (V.repClass, 0) = T.ρ V.repClass := by
        change T.ρ V.repClass + T.ι 0 = _
        rw [map_zero, add_zero]
      rw [hb, h1, neg_add_cancel_right]
    have := T.isIso_σRep V b X (hC.suspension.obj V X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σRep V b X (hC.suspension.obj V X).property)).2 x
    refine ⟨y, ?_⟩
    have h2 := (T.totalSuspension hC).isIso_rep V X
    exact (congrArg (inv ((T.totalSuspension hC).rep V X)).hom
      (T.susp_of hC.suspension V X b y).symm).trans
        (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj X) b y : T.Total X))
          (IsIso.hom_inv_id ((T.totalSuspension hC).rep V X)))
  line X a b hb x := by
    obtain rfl : b = a + T.ι 1 := hb.trans (congrArg (a + ·) (by
      change T.ρ 0 + T.ι 1 = _
      rw [map_zero, zero_add]))
    exact ⟨_, T.lineSusp_of hC.line X a x⟩
  line_inv X a b hb x := by
    obtain rfl : a = b + T.ι 1 := by
      have h1 : T.degreeHom (0, 1) = T.ι 1 := by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add]
      rw [hb, h1, neg_add_cancel_right]
    have := T.isIso_σ b X (hC.lineObj X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σ b X (hC.lineObj X).property)).2 x
    refine ⟨y, ?_⟩
    have h2 := (T.totalSuspension hC).isIso_line X
    exact (congrArg (inv ((T.totalSuspension hC).line X)).hom
      (T.lineSusp_of hC.line X b y).symm).trans
        (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj X) b y : T.Total X))
          (IsIso.hom_inv_id ((T.totalSuspension hC).line X)))

/-- **The product with the element of a stable map `S^U → S^V`** maps `h_a(X)` to
`h_{a + δ(U - V)}(X)`. -/
theorem smul_ofPair (P : DegreePair G) (z : CohomotopyRing.Maps P) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj X) :
    letI := T.cohomotopyModule hC X
    ∃ y : (T.h (a + T.degreeHom P.degree)).obj X,
      (CohomotopyRing.ofPair P z • .of (fun a ↦ (T.h a).obj X) a x : T.Total X) =
        .of (fun a ↦ (T.h a).obj X) _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_op z X a (a + T.degreeHom P.degree)
    (congrArg (a + ·) (degree_sub_eq T.degreeHom P).symm) x
  exact ⟨y, (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj X) a x : T.Total X))
    ((T.totalSuspension hC).action_ofPair
    (T.totalFunctor_isHalfExact hC.point) X P z)).trans hy⟩

/-- **The degrees of the action**: `ω_b · h_a(X) ⊆ h_{a + δ(b)}(X)`. -/
theorem smul_ofDegree (b : repRing ℂ G × ℤ) (z : CohomotopyRing.Maps (pairOf b))
    (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    letI := T.cohomotopyModule hC X
    ∃ y : (T.h (a + T.degreeHom b)).obj X,
      (CohomotopyRing.ofDegree b z • .of (fun a ↦ (T.h a).obj X) a x : T.Total X) =
        .of (fun a ↦ (T.h a).obj X) _ y := by
  have h := T.smul_ofPair hC (pairOf b) z X a x
  rwa [CohomotopyRing.ofPair_pairOf, degree_pairOf] at h

/-- The product with the element of a stable map `S^V → S^W` of complex representations commutes
with the suspension isomorphism of the line. -/
theorem lineSusp_smul {V W : ComplexRep G}
    (z : CohomotopyRing.Maps ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G)) (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.lineObj X)
    T.lineSusp hC.line X (CohomotopyRing.ofPair _ z • x) =
      CohomotopyRing.ofPair _ z • T.lineSusp hC.line X x := by
  have h := (T.totalSuspension hC).op_line z X
  rw [← (T.totalSuspension hC).action_ofPair (T.totalFunctor_isHalfExact hC.point),
    ← (T.totalSuspension hC).action_ofPair (T.totalFunctor_isHalfExact hC.point)] at h
  exact congrArg (fun k ↦ k.hom x) h.symm

end StableHomologyTheory

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- The degrees of the homomorphisms between the sums of the groups of a cohomology theory. -/
def degreeRelation : (T.totalSuspension hC).DegreeRelation A where
  Has {X Y} k d := ∀ (a b : A) (_ : b = a - d) (x : (T.h a).obj (.op Y)), ∃ y : (T.h b).obj (.op X),
    k.unop.hom (.of (fun a ↦ (T.h a).obj (.op Y)) a x : T.Total Y) =
      .of (fun a ↦ (T.h a).obj (.op X)) b y
  ρ V := T.degreeHom (V.repClass, 0)
  ι := T.degreeHom (0, 1)
  comp {X Y Z f g a b} hf hg c d hd x := by
    obtain ⟨y, hy⟩ := hg c (c - b) rfl x
    obtain ⟨z, hz⟩ := hf (c - b) d (hd.trans (by rw [add_comm, sub_sub])) y
    exact ⟨z, (congrArg f.unop.hom hy).trans hz⟩
  map f a b hb x := by
    obtain rfl : b = a := hb.trans (sub_zero a)
    exact ⟨_, T.res_of f b x⟩
  rep V X a b hb x := by
    obtain rfl : a = b + T.ρ V.repClass := by
      have h1 : T.degreeHom (V.repClass, 0) = T.ρ V.repClass := by
        change T.ρ V.repClass + T.ι 0 = _
        rw [map_zero, add_zero]
      rw [hb, h1, sub_add_cancel]
    have := T.isIso_σRep V b X (hC.suspension.obj V X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σRep V b X (hC.suspension.obj V X).property)).2 x
    exact ⟨y, (congrArg (T.suspIso hC V X).inv.hom (T.susp_of hC.suspension V X b y).symm).trans
      ((T.suspIso hC V X).hom_inv_id_apply _)⟩
  rep_inv V X a b hb x := by
    obtain rfl : b = a + T.ρ V.repClass := hb.trans ((sub_neg_eq_add _ _).trans
      (congrArg (a + ·) (by
        change T.ρ V.repClass + T.ι 0 = _
        rw [map_zero, add_zero])))
    refine ⟨_, Eq.trans ?_ (T.susp_of hC.suspension V X a x)⟩
    have h1 : inv ((T.totalSuspension hC).rep V X) = (T.suspIso hC V X).hom.op :=
      IsIso.inv_eq_of_hom_inv_id (congrArg Quiver.Hom.op (T.suspIso hC V X).hom_inv_id)
    exact congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X)) h1
  line X a b hb x := by
    obtain rfl : a = b + T.ι 1 := by
      have h1 : T.degreeHom (0, 1) = T.ι 1 := by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add]
      rw [hb, h1, sub_add_cancel]
    have := T.isIso_σ b X (hC.lineObj X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σ b X (hC.lineObj X).property)).2 x
    exact ⟨y, (congrArg (T.lineShiftIso hC X).inv.hom (T.lineShift_of hC X b y).symm).trans
      ((T.lineShiftIso hC X).hom_inv_id_apply _)⟩
  line_inv X a b hb x := by
    obtain rfl : b = a + T.ι 1 := hb.trans ((sub_neg_eq_add _ _).trans
      (congrArg (a + ·) (by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add])))
    refine ⟨_, Eq.trans ?_ (T.lineShift_of hC X a x)⟩
    have h1 : inv ((T.totalSuspension hC).line X) = (T.lineShiftIso hC X).hom.op :=
      IsIso.inv_eq_of_hom_inv_id (congrArg Quiver.Hom.op (T.lineShiftIso hC X).hom_inv_id)
    exact congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X)) h1

/-- **The product with the element of a stable map `S^U → S^V`** maps `h^a(X)` to
`h^{a + δ(V - U)}(X)`. -/
theorem smul_ofPair (P : DegreePair G) (z : CohomotopyRing.Maps P) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) :
    letI := T.cohomotopyModule hC X
    ∃ y : (T.h (a - T.degreeHom P.degree)).obj (.op X),
      (MulOpposite.op (CohomotopyRing.ofPair P z) •
        .of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X) =
          .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_op z X a (a - T.degreeHom P.degree)
    (congrArg (a - ·) (degree_sub_eq T.degreeHom P).symm) x
  exact ⟨y, (congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X))
    ((T.totalSuspension hC).action_ofPair (T.totalFunctor_isHalfExact hC.point) X P z)).trans hy⟩

/-- **The degrees of the action**: `h^a(X) · ω_b ⊆ h^{a - δ(b)}(X)`. -/
theorem smul_ofDegree (b : repRing ℂ G × ℤ) (z : CohomotopyRing.Maps (pairOf b))
    (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    letI := T.cohomotopyModule hC X
    ∃ y : (T.h (a - T.degreeHom b)).obj (.op X),
      (MulOpposite.op (CohomotopyRing.ofDegree b z) •
        .of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X) =
          .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  have h := T.smul_ofPair hC (pairOf b) z X a x
  rwa [CohomotopyRing.ofPair_pairOf, degree_pairOf] at h

/-- The product with the element of a stable map `S^V → S^W` of complex representations commutes
with the suspension isomorphism of the line. -/
theorem lineShift_smul {V W : ComplexRep G}
    (z : CohomotopyRing.Maps ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G)) (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.lineObj X)
    T.lineShift hC X (MulOpposite.op (CohomotopyRing.ofPair _ z) • x) =
      MulOpposite.op (CohomotopyRing.ofPair _ z) • T.lineShift hC X x := by
  have h := (T.totalSuspension hC).op_line z X
  rw [← (T.totalSuspension hC).action_ofPair (T.totalFunctor_isHalfExact hC.point),
    ← (T.totalSuspension hC).action_ofPair (T.totalFunctor_isHalfExact hC.point)] at h
  let a : AddCommGrpCat.of (T.Total X) ⟶ AddCommGrpCat.of (T.Total X) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X
      (CohomotopyRing.ofPair _ z)).unop
  let b : AddCommGrpCat.of (T.Total (hC.lineObj X)) ⟶ AddCommGrpCat.of (T.Total (hC.lineObj X)) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) (hC.lineObj X)
      (CohomotopyRing.ofPair _ z)).unop
  have h1 : (T.lineShiftIso hC X).inv ≫ a = b ≫ (T.lineShiftIso hC X).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom x) (comp_hom_eq_hom_comp _ _ h1)

end StableCohomologyTheory

end Theories

/-! ### Integral degrees -/

namespace CohomotopyRing

variable [Finite G]

variable (G) in
/-- **The elements of integral degrees**: the subring generated by the groups `ω_{(0, n)}`, `n ∈ ℤ`,
of the stable maps `S^{V ⊕ ℝᵐ} → S^{V ⊕ ℝᵏ}`, `n = m - k`. -/
def integralSubring : Subring (CohomotopyRing G) :=
  { AddSubgroup.closure {x | ∃ (n : ℤ) (z : Maps (pairOf ((0, n) : repRing ℂ G × ℤ))),
      ofDegree _ z = x} with
    one_mem' := by
      obtain ⟨z, hz⟩ := one_eq_ofDegree (G := G)
      exact AddSubgroup.subset_closure ⟨0, z, hz.symm⟩
    mul_mem' := fun {x y} hx hy ↦ by
      refine AddSubgroup.closure_induction₂ (p := fun x y _ _ ↦ x * y ∈ AddSubgroup.closure _)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
      · rintro _ _ ⟨m, z, rfl⟩ ⟨n, w, rfl⟩
        obtain ⟨y, hy⟩ := ofDegree_mul _ _ z w
        rw [hy]
        have h1 : ((0, m) + (0, n) : repRing ℂ G × ℤ) = (0, m + n) :=
          Prod.ext (add_zero _) rfl
        rw [← ofPair_pairOf, ← ofPair_transition (degree_pairOf_eq h1), ofPair_pairOf]
        exact AddSubgroup.subset_closure ⟨m + n, _, rfl⟩
      · intro x _; rw [zero_mul]; exact zero_mem _
      · intro x _; rw [mul_zero]; exact zero_mem _
      · intro x y z _ _ _ h h'; rw [add_mul]; exact add_mem h h'
      · intro x y z _ _ _ h h'; rw [mul_add]; exact add_mem h h'
      · intro x y _ _ h; rw [neg_mul]; exact neg_mem h
      · intro x y _ _ h; rw [mul_neg]; exact neg_mem h }

theorem ofDegree_mem_integralSubring (n : ℤ)
    (z : Maps (pairOf ((0, n) : repRing ℂ G × ℤ))) : ofDegree _ z ∈ integralSubring G :=
  AddSubgroup.subset_closure ⟨n, z, rfl⟩

/-- The stable maps `S^m → S^n` give elements of integral degrees. -/
theorem ofPair_mem_integralSubring {P : DegreePair G} (h : P.degree.1 = 0) (z : Maps P) :
    ofPair P z ∈ integralSubring G := by
  have h1 : P.degree = (0, P.degree.2) := Prod.ext h rfl
  rw [← ofPair_transition (h1.trans (degree_pairOf _).symm), ofPair_pairOf]
  exact ofDegree_mem_integralSubring _ _

end CohomotopyRing

end TopComb
