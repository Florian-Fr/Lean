module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TopComb.AdditiveInvariant.PointedClasses.ConeHomology
public import TopComb.BurnsideRingLie.Restriction.OrbitTypeDecomposition
public import TopComb.BurnsideRingLie.Restriction.SimplyConnectedInvariants
public import TopComb.Connectivity.ProductHomology

/-!
# The class of finite-dimensional `G`-complexes with finitely generated homology

T. tom Dieck, *Transformation Groups*, IV (1.34), Exercise 7 (pp. 239, 240). Let `𝔄_G` be the class
of the pointed `G`-complexes `X` which are finite-dimensional, have finitely many orbit types, and
for which the groups `H_*(X^H; ℤ)` are finitely generated for all closed subgroups `H` of `G`.

* `PointedGSpace.IsFiniteTypeGComplex`: the class `𝔄_G`;
* `PointedGSpace.IsFiniteTypeGSpace`: the `G`-spaces of the pointed `G`-homotopy type of an object
  of `𝔄_G`;
* `PointedGSpace.isConeClass_isFiniteTypeGSpace`: the second class contains the point and is closed
  under mapping cones, for a compact group `G`;
* `PointedGSpace.IsFiniteTypeGComplex.exists_cone`: the mapping cone of a pointed `G`-map between
  objects of `𝔄_G` is homotopy equivalent to an object of `𝔄_G`; it is an object of `𝔄_G` if the
  map is cellular;
* `ConeGroup.finiteTypeEquiv`: the two classes have the same universal additive invariant.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval Function Limits MonoidalCategory

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### Two forms of integral singular homology -/

theorem _root_.Module.Finite.congr_int {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (e : A ≃+ B) : Module.Finite ℤ A ↔ Module.Finite ℤ B :=
  Module.Finite.equiv_iff (e.toLinearEquiv fun c x ↦ by simpa using map_intCast_smul e ℤ ℤ c x)

/-- The homology theory `(X, A) ↦ H_*(X^H, A^H; ℤ)`. -/
abbrev integralFixedPointHomology (H : Subgroup G) : GHomologyTheory.{0} G :=
  fixedPointHomology H (AddCommGrpCat.of ℤ)

theorem nonempty_integralFixedPointHomology_addEquiv (H : Subgroup G) (X : Type)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (n : ℕ) :
    Nonempty ((singH n).obj (TopCat.of (MulAction.fixedPoints H X)) ≃+
      ((integralFixedPointHomology H).h n).obj (GTopPair.ofSpace X)) := by
  let F : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _
  have e₁ := (F.singularHomologyFunctorObjCompIso (𝟙_ (ModuleCat.{0} ℤ)) n).app
    (TopCat.of (MulAction.fixedPoints H X))
  have e₂ := asIso ((FixedPointHomology.fixedPair H (GTopPair.ofSpace X)).singularHomologyπ
    (AddCommGrpCat.of ℤ) n)
  exact ⟨(e₁ ≪≫ e₂).addCommGroupIsoToAddEquiv⟩

theorem isFinitelyGenerated_integralFixedPointHomology_iff (H : Subgroup G)
    (X : Type)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    (integralFixedPointHomology H).IsFinitelyGenerated (GTopPair.ofSpace X) ↔
      ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (MulAction.fixedPoints H X))) := by
  constructor
  · intro h n
    exact (Module.Finite.congr_int (nonempty_integralFixedPointHomology_addEquiv H X n).some).2
      (h n)
  · rintro h (n | n)
    · exact (Module.Finite.congr_int (nonempty_integralFixedPointHomology_addEquiv H X n).some).1
        (h n)
    · have : Subsingleton (((integralFixedPointHomology H).h (Int.negSucc n)).obj
          (GTopPair.ofSpace X)) := inferInstanceAs (Subsingleton PUnit)
      infer_instance

theorem isFinitelyGeneratedOn_integralFixedPointHomology_iff (H : Subgroup G)
    (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    (integralFixedPointHomology H).IsFinitelyGeneratedOn X ↔
      ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (MulAction.fixedPoints H X))) :=
  isFinitelyGenerated_integralFixedPointHomology_iff H X

namespace PointedGSpace

instance : Unique (point.{0} G) := inferInstanceAs (Unique PUnit)

instance (H : Subgroup G) : Unique (MulAction.fixedPoints H (point.{0} G)) where
  default := ⟨(point G).pt, fun _ ↦ rfl⟩
  uniq _ := Subtype.ext rfl

instance : ContinuousSMul G (point.{0} G) := ⟨continuous_const⟩

theorem isFinitelyGeneratedOn_point (H : Subgroup G) :
    (integralFixedPointHomology H).IsFinitelyGeneratedOn (point.{0} G) := by
  intro q
  by_cases hq : q = 0
  · subst hq
    obtain ⟨e⟩ := nonempty_fixedPointHomology_point H (AddCommGrpCat.of ℤ) (point.{0} G)
    exact (Module.Finite.congr_int e).2 (inferInstanceAs (Module.Finite ℤ ℤ))
  · have := subsingleton_fixedPointHomology_point H (AddCommGrpCat.of ℤ) hq (point.{0} G)
    change Module.Finite ℤ (((integralFixedPointHomology H).h q).obj (GTopPair.ofSpace (point G)))
    infer_instance

/-! ### The class of complexes -/

/-- **The class `𝔄_G`** (tom Dieck IV (1.34), Exercise 7, p. 239): the pointed `G`-spaces `X` which
admit the structure of a finite-dimensional pointed `G`-complex, have finitely many orbit types,
and for which the groups `H_n(X^H; ℤ)` are finitely generated for all closed subgroups `H`. -/
structure IsFiniteTypeGComplex (X : PointedGSpace.{0} G) : Prop where
  continuousSMul : ContinuousSMul G X
  exists_complex : ∃ (K : RelGCWComplex G (univ : Set X) {X.pt}) (n : ℕ), K.skeletonLT n = univ
  finite_orbitTypes : (orbitTypes X).Finite
  finite_homology : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ n,
    Module.Finite ℤ ((singH n).obj (TopCat.of (MulAction.fixedPoints H X)))

/-- **The spaces of the homotopy type of objects of `𝔄_G`**: the pointed `G`-spaces with a
continuous action which are pointed `G`-homotopy equivalent to an object of `𝔄_G`. -/
def IsFiniteTypeGSpace (X : PointedGSpace.{0} G) : Prop :=
  ContinuousSMul G X ∧ ∃ X', IsFiniteTypeGComplex X' ∧ HomotopyEquivalent X X'

theorem IsFiniteTypeGComplex.isFiniteTypeGSpace {X : PointedGSpace.{0} G}
    (h : IsFiniteTypeGComplex X) : IsFiniteTypeGSpace X :=
  ⟨h.continuousSMul, X, h, .refl X⟩

theorem IsFiniteTypeGComplex.isGComplex {X : PointedGSpace.{0} G} (h : IsFiniteTypeGComplex X) :
    isGComplex G X := h.exists_complex.nonempty

theorem IsFiniteTypeGComplex.isFinitelyGeneratedOn {X : PointedGSpace.{0} G}
    [ContinuousSMul G X] (h : IsFiniteTypeGComplex X) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (integralFixedPointHomology H).IsFinitelyGeneratedOn X :=
  (isFinitelyGeneratedOn_integralFixedPointHomology_iff H X).2 (h.finite_homology H hH)

/-- The class `𝔄_G` contains the one-point space. -/
theorem isFiniteTypeGComplex_of_subsingleton (X : PointedGSpace.{0} G) [Subsingleton X] :
    IsFiniteTypeGComplex X := by
  have hX : ContinuousSMul G X := ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim (α := X) _ _⟩
  have hu : ({X.pt} : Set X) = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim (α := X) _ _
  have he : orbitTypes X = ∅ := eq_empty_of_forall_notMem fun _ ⟨x, hx, _⟩ ↦
    hx (Subsingleton.elim (α := X) _ _)
  refine ⟨hX, ⟨{ skeletonLT := fun _ ↦ univ
                 skeletonLT_zero := hu.symm
                 isGCellAttachment := fun n ↦ ⟨noCells rfl (fun _ _ _ ↦ mem_univ _) n⟩
                 isClosed_base := hu ▸ isClosed_univ
                 iUnion_skeletonLT := iUnion_const _
                 isClosed_of_inter := fun S _ h ↦ by
                   have h' : IsClosed (S ∩ univ) := h 0
                   rwa [inter_univ] at h' }, 0, rfl⟩,
    he ▸ finite_empty, fun H _ ↦ ?_⟩
  exact (isFinitelyGeneratedOn_integralFixedPointHomology_iff H X).1
    ((isFinitelyGeneratedOn_point H).congr (.of_subsingleton _ _))

omit [TopologicalSpace G] in
/-- The orbit types of a mapping cone. -/
theorem orbitTypes_cone_subset {X Y : PointedGSpace.{0} G} (f : X ⟶ Y) :
    orbitTypes (cone f) ⊆ orbitTypes X ∪ orbitTypes Y := by
  rintro _ ⟨z, hz, rfl⟩
  rcases cone_cases z with ⟨y, rfl⟩ | ⟨x, t, h, rfl⟩
  · exact .inr ⟨y, fun hy ↦ hz (hy ▸ (map (coneIncl f)).2), (orbitTypeOf_coneIncl f y).symm⟩
  · exact .inl ⟨x, fun hx ↦ h (.inl hx), (orbitTypeOf_conePoint f h).symm⟩

variable [LocallyCompactSpace G]

/-- **The mapping cone of a cellular map** between objects of `𝔄_G` is an object of `𝔄_G`. -/
theorem IsFiniteTypeGComplex.cone {X Y : PointedGSpace.{0} G} (hX : IsFiniteTypeGComplex X)
    (hY : IsFiniteTypeGComplex Y) (K : RelGCWComplex G (univ : Set X) {X.pt})
    (KY : RelGCWComplex G (univ : Set Y) {Y.pt}) {m n : ℕ} (hK : K.skeletonLT m = univ)
    (hKY : KY.skeletonLT n = univ) (f : X ⟶ Y) (hf : IsCellular K KY f) :
    IsFiniteTypeGComplex (PointedGSpace.cone f) := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  have hc := continuousSMul_cone f
  have : ContinuousSMul G (ConeCylinder X) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  refine ⟨hc, ⟨coneComplex K KY hf, max m n + 1, coneComplex_skeletonLT_eq_univ hf
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left m n))))
    (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (le_max_right m n))))⟩,
    (hX.finite_orbitTypes.union hY.finite_orbitTypes).subset (orbitTypes_cone_subset f),
    fun H hH ↦ ?_⟩
  exact (isFinitelyGeneratedOn_integralFixedPointHomology_iff H _).1
    (GHomologyTheory.isFinitelyGeneratedOn_cone f (coneCylinderComplex K).isGCofibration
      (isFinitelyGeneratedOn_point H) (hX.isFinitelyGeneratedOn hH) (hY.isFinitelyGeneratedOn hH))

variable [IsTopologicalGroup G]

/-- The mapping cone of a pointed `G`-map between objects of `𝔄_G` is homotopy equivalent to an
object of `𝔄_G`, the mapping cone of a cellular approximation. -/
theorem IsFiniteTypeGComplex.exists_cone {X Y : PointedGSpace.{0} G} (hX : IsFiniteTypeGComplex X)
    (hY : IsFiniteTypeGComplex Y) (f : X ⟶ Y) : ∃ f' : X ⟶ Y, Homotopic f f' ∧
      IsFiniteTypeGComplex (PointedGSpace.cone f') ∧
        HomotopyEquivalent (PointedGSpace.cone f) (PointedGSpace.cone f') := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  obtain ⟨K, m, hK⟩ := hX.exists_complex
  obtain ⟨KY, n, hKY⟩ := hY.exists_complex
  obtain ⟨f', hf, hc⟩ := exists_cellular K KY f
  refine ⟨f', hf, hX.cone hY K KY hK hKY f' hc, ?_⟩
  refine .cone (isHomotopyEquivalence_of_iso (Iso.refl X)) (isHomotopyEquivalence_of_iso
    (Iso.refl Y)) ?_
  simpa using hf

/-- **The conditions of Exercise 7 for the class `𝔄_G`**: the class of the spaces of the homotopy
type of objects of `𝔄_G` contains the point, and with `f : X → Y` the mapping cone. -/
theorem isConeClass_isFiniteTypeGSpace : IsConeClass (IsFiniteTypeGSpace (G := G)) where
  point := (isFiniteTypeGComplex_of_subsingleton _).isFiniteTypeGSpace
  cone {X Y} f hX hY := by
    obtain ⟨cX, X', hX', a, ha⟩ := hX
    obtain ⟨cY, Y', hY', b, hb⟩ := hY
    obtain ⟨a', h₁, h₂⟩ := id ha
    obtain ⟨f', hf, hc, he⟩ := hX'.exists_cone hY' (a' ≫ f ≫ b)
    refine ⟨continuousSMul_cone f, _, hc, HomotopyEquivalent.trans (.cone ha hb ?_) he⟩
    have := h₁.symm.comp (Homotopic.rfl' (f := f ≫ b))
    simpa only [Category.id_comp, Category.assoc] using this

end PointedGSpace

open PointedGSpace

/-- **The two classes have the same universal additive invariant**: `K(𝔄_G) ≅ K(𝔄'_G)` for the class
`𝔄'_G` of the spaces of the homotopy type of objects of `𝔄_G`. -/
def ConeGroup.finiteTypeEquiv :
    ConeGroup (IsFiniteTypeGComplex (G := G)) ≃+ ConeGroup (IsFiniteTypeGSpace (G := G)) :=
  ConeGroup.homotopyTypeEquiv (fun _ h ↦ h.isFiniteTypeGSpace) fun _ h ↦ h.2

theorem ConeGroup.finiteTypeEquiv_univ
    (X : ObjectProperty.FullSubcategory (IsFiniteTypeGComplex (G := G))) :
    ConeGroup.finiteTypeEquiv ((ConeGroup.univ _).k X) =
      (ConeGroup.univ (IsFiniteTypeGSpace (G := G))).k ⟨X.obj, X.property.isFiniteTypeGSpace⟩ :=
  ConeGroup.homotopyTypeEquiv_univ _ _ X

end TopComb
