module

public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges
public import TopComb.EquivariantHomotopy.PairTheories.UnstableAdditivity
public import TopComb.EquivariantHomotopy.StableTheoryLie.CohomotopyTheory

/-!
# Additive stable theories over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. A stable equivariant homology theory over `𝒜` is
additive if it takes arbitrary wedges to direct sums (T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 146).

* `TopComb.StableHomologyTheoryOver.isAdditive_iff`: a stable theory is additive if and only if the
  unstable theories in it are;
* `TopComb.StableHomologyTheoryOver.isHalfExact`, `TopComb.StableCohomologyTheoryOver.isHalfExact`:
  the functors of the theories are half exact homotopy functors;
* `TopComb.exists_homotopic_finiteRetract`: a map from a compact space to `S^M ∧ S^V ∧ ⋁ X_j` is
  homotopic to a map into a finite subwedge;
* `TopComb.isAdditive_stableHomotopyTheoryOver`: for a compact pointed `G`-space `K` the theory
  `ω_aᴳ(K; -)` over `𝒜` is additive.

For `K = S⁰` the theories are stable equivariant homotopy (`TopComb.stableHomotopyOver`) and stable
equivariant cohomotopy (`TopComb.stableCohomotopyOver`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver

/-! ### Half exact functors and additive theories -/

section Functors

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A]

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

theorem unstable_h_zero (a : A) : (T.unstable a).h 0 = T.h a :=
  congrArg T.h (by rw [map_zero, add_zero])

/-- The functors `h_a` of a stable equivariant homology theory are half exact. -/
theorem isHalfExact (hP : ContainsPoints C) (a : A) : IsHalfExact (T.h a) :=
  T.unstable_h_zero a ▸ (T.unstable a).isHalfExact hP 0

/-- **An additive stable theory** (T. tom Dieck, *Transformation Groups*, p. 146): for each `a ∈ A`
the unstable theory of the functors `h_{a+n}`, `n ∈ ℤ`, takes wedges to direct sums. -/
def IsAdditive : Prop := ∀ a : A, (T.unstable a).IsAdditive

open scoped Classical in
/-- **Additivity in all degrees**: a stable theory is additive if and only if for each family
`(X_j)` of pointed `G`-spaces of `C` whose wedge belongs to `C` and for each `a ∈ A` the inclusions
induce an isomorphism `⨁ h_a(X_j) ≅ h_a(⋁ X_j)`. -/
theorem isAdditive_iff : T.IsAdditive ↔
    ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
      Function.Bijective (DirectSum.toAddMonoid (β := fun j ↦ (T.h a).obj (X j)) fun j ↦
        ((T.h a).map (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
          X j ⟶ ⟨_, hX⟩)).hom) := by
  refine ⟨fun h a J X hX ↦ ?_, fun h a n J X hX ↦ h _ J X hX⟩
  have key : ∀ b : A, b = a → Function.Bijective (DirectSum.toAddMonoid
      (β := fun j ↦ (T.h b).obj (X j)) fun j ↦ ((T.h b).map (ObjectProperty.homMk
        (wedgeIncl (fun j ↦ (X j).obj) j) : X j ⟶ ⟨_, hX⟩)).hom) → Function.Bijective
          (DirectSum.toAddMonoid (β := fun j ↦ (T.h a).obj (X j)) fun j ↦
            ((T.h a).map (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
              X j ⟶ ⟨_, hX⟩)).hom) := by
    rintro b rfl h
    exact h
  exact key (a + T.ι 0) (by rw [map_zero, add_zero]) (h a 0 J X hX)

end StableHomologyTheoryOver

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- A morphism homotopic to a constant one induces the zero map. -/
theorem map_eq_zero_of_homotopic_const (hP : ContainsPoints C) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) (hf : Homotopic f.hom (constHom X.obj Y.obj)) : (T.h a).map f.op = 0 := by
  let P : C.FullSubcategory := ⟨point G, hP _ inferInstance⟩
  have h1 : ∀ x : (T.h a).obj (.op P), x = 0 := by
    have : Subsingleton (cone (𝟙 P : P ⟶ P).hom) :=
      subsingleton_cone (X := point G) (Y := point G) _
    have hQ : C (cone (𝟙 P : P ⟶ P).hom) := hP _ this
    have h2 := T.exact a (𝟙 P) hQ
    let i : P ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk (coneIncl (𝟙 P : P ⟶ P).hom)
    let j : (⟨_, hQ⟩ : C.FullSubcategory) ⟶ P := ObjectProperty.homMk (constHom _ _)
    have hij : i ≫ j = 𝟙 P := ObjectProperty.hom_ext _
      (Subtype.ext (EquivariantMap.ext fun _ ↦ Subsingleton.elim (α := point.{u} G) _ _))
    intro x
    have h3 : (T.h a).map i.op ((T.h a).map j.op x) = x := by
      rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, ← op_comp, hij, op_id, (T.h a).map_id]
      rfl
    have h4 := (h2 x).2 ⟨_, h3⟩
    rw [op_id, (T.h a).map_id] at h4
    exact h4
  let p : X ⟶ P := ObjectProperty.homMk (constHom _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (constHom _ _)
  have h2 : (T.h a).map f.op = (T.h a).map (p ≫ q).op := T.homotopy_invariance a _ _ hf
  rw [h2, op_comp, (T.h a).map_comp]
  ext x
  exact (congrArg ((T.h a).map p.op) (h1 _)).trans (map_zero ((T.h a).map p.op).hom)

/-- The functors `h^a` of a stable equivariant cohomology theory, as covariant functors into the
opposite category of the category of abelian groups, are half exact. -/
theorem isHalfExact (hP : ContainsPoints C) (a : A) : IsHalfExact (T.h a).rightOp where
  map_congr f g h := congrArg Quiver.Hom.op (T.homotopy_invariance a f g h)
  map_const f h := congrArg Quiver.Hom.op (T.map_eq_zero_of_homotopic_const hP a f h)
  factor {X Y} i p hi hip Z u hu := by
    refine Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext (AddMonoidHom.ext
      fun (y : (T.h a).obj (.op Y)) ↦ ?_))
    have h1 : (T.h a).map i.op ((T.h a).map p.op ((T.h a).map i.op y)) = (T.h a).map i.op y := by
      rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, ← op_comp, hip, op_id,
        (T.h a).map_id]
      rfl
    obtain ⟨x, hx⟩ := (T.exact a i hi (y - (T.h a).map p.op ((T.h a).map i.op y))).1
      ((map_sub ((T.h a).map i.op).hom _ _).trans (sub_eq_zero.2 h1.symm))
    have h2 := congrArg (fun f ↦ f.unop.hom x) hu
    change u.unop _ = 0 at h2
    change u.unop ((T.h a).map p.op ((T.h a).map i.op y)) = u.unop y
    refine (sub_eq_zero.1 ((map_sub u.unop.hom _ _).symm.trans ?_)).symm
    exact (congrArg u.unop.hom hx.symm).trans h2

end StableCohomologyTheoryOver

end Functors

/-! ### Maps from compact spaces to wedges -/

section Wedges

variable {G : Type v} [Group G]

/-- **Finite support in wedges**: a pointed `G`-map from a compact space to `S^M ∧ S^V ∧ ⋁ X_j` is
homotopic to its composite with the retraction onto a finite subwedge. -/
theorem exists_homotopic_finiteRetract {L : Type*} [TopologicalSpace L] [MulAction G L] {l₀ : L}
    [CompactSpace L] {J : Type u} (X : J → PointedGSpace.{u} G) (M V : Type)
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [DistribMulAction G M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    (f : PointedEquivariantMap G L (RepSuspension G M (suspBase V (wedge X).smul_pt)) l₀
      Smash.base) :
    ∃ F : Finset J, PointedEquivariantHomotopic f ((map ((suspension M).map ((suspension V).map
      (finiteRetract X F)))).comp f) := by
  classical
  -- The endomorphism of `S^M ∧ S^V ∧ Y` which is induced by a map of `Y`.
  let T : ∀ {Y Z : PointedGSpace.{u} G} (g : Y ⟶ Z), (suspension M).obj
      ((suspension V).obj Y) ⟶ (suspension M).obj ((suspension V).obj Z) :=
    fun {Y Z} g ↦ (suspension M).map ((suspension V).map g)
  have hTc : ∀ {Y Z W : PointedGSpace.{u} G} (g : Y ⟶ Z) (g' : Z ⟶ W) y,
      (map (T g')).1 ((map (T g)).1 y) = (map (T (g ≫ g'))).1 y := fun {Y Z W} g g' y ↦ by
    induction y using smash₂_induction with
    | h m v x => rfl
  have hT₀ : ∀ {Y Z : PointedGSpace.{u} G} y, (map (T (constHom Y Z))).1 y = Smash.base := by
    intro Y Z y
    induction y using smash₂_induction with
    | h m v x =>
      exact (congrArg (Smash.mk m) (Smash.mk_right v)).trans (Smash.mk_right m)
  have hw := isWedgeTopology_suspension (isWedgeTopology_suspension
    (isWedgeTopology_wedge (X := X)) V) M
  obtain ⟨F, hF⟩ := hw.exists_finite (fun j ↦ (map (T (finiteRetract X {j}))).1)
    (fun j x ↦ (hTc _ _ x).trans (by
      rw [wedgeIncl_comp_finiteRetract_of_mem (Finset.mem_singleton_self j)]))
    (fun j k x hk ↦ (hTc _ _ x).trans (by
      rw [wedgeIncl_comp_finiteRetract_of_notMem fun h ↦ hk (Finset.mem_singleton.1 h)]
      exact hT₀ x))
    (fun j ↦ (map (T (finiteRetract X {j}))).1.continuous)
    (fun j ↦ (map (T (finiteRetract X {j}))).2)
    f.1.continuous
  refine ⟨F, .of_specializes fun y ↦ ?_⟩
  change f.1 y ⤳ (map (T (finiteRetract X F))).1 (f.1 y)
  rcases hw.exists_eq (f.1 y) with hy | ⟨j, x, hy⟩
  · rw [hy, (map (T (finiteRetract X F))).2]
    exact specializes_rfl
  · by_cases hj : j ∈ F
    · rw [← hy, hTc, wedgeIncl_comp_finiteRetract_of_mem hj]
      exact specializes_rfl
    · have h1 : (map (T (finiteRetract X F))).1 (f.1 y) = Smash.base := by
        rw [← hy, hTc, wedgeIncl_comp_finiteRetract_of_notMem hj]
        exact hT₀ x
      rw [h1]
      exact hF j hj y x hy

/-- Each element of `ω₀ᴳ(L; S^V ∧ ⋁ X_j)` for a compact space `L` is fixed by the retraction onto a
finite subwedge. -/
theorem StableClassesOver.exists_finiteRetract_eq {𝒜 : AdmissibleReps G} {L : Type*}
    [TopologicalSpace L] [MulAction G L] {l₀ : L} (hl₀ : ∀ g : G, g • l₀ = l₀) [CompactSpace L]
    {J : Type u} (X : J → PointedGSpace.{u} G) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V]
    (z : StableClassesOver 𝒜 hl₀ (suspBase V (wedge X).smul_pt)) :
    ∃ F : Finset J, StableClassesOver.mapHom (.id G l₀)
      (repSmashMap (wedge X).smul_pt (wedge X).smul_pt V (map (finiteRetract X F))) z = z := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  have hL := compactSpace_repSuspension M hl₀
  obtain ⟨F, hF⟩ := exists_homotopic_finiteRetract X M V f
  refine ⟨F, (StableClassesOver.mapHom_stableClassOver _ _ hM _).trans
    (congrArg (stableClassOver hM) ?_)⟩
  refine Eq.trans (congrArg PointedEquivariantHomotopyClasses.mk ?_) (Quotient.sound hF).symm
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  exact congrArg (fun k ↦ (map ((suspension M).map ((suspension V).map
    (finiteRetract X F)))).1 (f.1 (k.1 y))) (repSmashMap_id (hx₀ := hl₀) (V := M))

end Wedges

/-! ### Stable homotopy -/

variable {G : Type u} [Group G] (𝒜 : AdmissibleReps G)

/-- **Stable equivariant homotopy is an additive stable homology theory**: for a compact pointed
`G`-space `K` the theory `ω_aᴳ(K; -)` over a class of representations takes arbitrary wedges of
pointed `G`-spaces to direct sums (T. tom Dieck, *Transformation Groups*, p. 146). -/
theorem isAdditive_stableHomotopyTheoryOver (C : ObjectProperty (PointedGSpace.{u} G))
    (K : PointedGSpace.{u} G) [CompactSpace K] : (stableHomotopyTheoryOver 𝒜 C K).IsAdditive := by
  have h1 : (stableHomotopyTheoryOver 𝒜 ⊤ K).IsAdditive := fun a ↦
    UnstableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      fun n J X _ z ↦ by
        let P : DegreePairOver 𝒜 := StableOver.pairOf (a + (stableHomotopyTheoryOver 𝒜 ⊤ K).ι n)
        have hK := compactSpace_repSuspension P.1.Space K.smul_pt
        exact StableClassesOver.exists_finiteRetract_eq (suspBase P.1.Space K.smul_pt)
          (fun j ↦ (X j).obj) P.2.Space z
  exact fun a n J X _ ↦ h1 a n J (fun j ↦ ⟨(X j).obj, trivial⟩) trivial

/-- **Stable equivariant homotopy** `X ↦ ω_aᴳ(X) = ω_aᴳ(S⁰; X)` over a class of representations as
a stable homology theory. -/
def stableHomotopyOver (C : ObjectProperty (PointedGSpace.{u} G)) :
    StableHomologyTheoryOver.{u, u, u} 𝒜 C (𝒜.RepGroup × ℤ) :=
  stableHomotopyTheoryOver 𝒜 C (pointedZeroSphere G)

theorem isAdditive_stableHomotopyOver (C : ObjectProperty (PointedGSpace.{u} G)) :
    (stableHomotopyOver 𝒜 C).IsAdditive := isAdditive_stableHomotopyTheoryOver 𝒜 C _

/-- **Stable equivariant cohomotopy** `ω_Gᵃ(X) = ω_Gᵃ(X; S⁰)` over a class of representations as a
stable cohomology theory. -/
def stableCohomotopyOver (C : ObjectProperty (PointedGSpace.{u} G)) :
    StableCohomologyTheoryOver.{u, u, u} 𝒜 C (𝒜.RepGroup × ℤ) :=
  stableCohomotopyTheoryOver 𝒜 C (pointedZeroSphere G)

end TopComb
