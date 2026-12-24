module

public import TopComb.SerreCollapse.PairTower
public import TopComb.RelativeLerayHirsch.LocalProduct
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Skeleton

/-!
# Degeneration for local products with extending classes

Let `(E, Z) → Y` be locally a product with fibre `(F, A)` and suppose that classes of `(E, Z)`
restrict to bases of the cohomology of the fibres, with field coefficients.

* `TopComb.bijective_lerayHirschRestrict_of_localProduct`: the Leray–Hirsch map is bijective over
  every subset of the base.
* `TopComb.degenerates_preimageTower_of_localProduct`: the spectral sequence of the tower of
  restrictions to the parts over `B j` degenerates, if every class of `B j` agrees on `B i`,
  `i < j`, with a class of `Y`.
* `TopComb.exists_extension_skeleton`: the skeleta of a CW complex have this property.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology

universe w

namespace TopComb

namespace PairChart

variable {F : TopCat.{w}} {A : Set F} {E Y : TopCat.{w}} {π : E ⟶ Y} {Z : Set E} {T : Set Y}
  (C : PairChart A π Z T) {S : Set Y} (hST : S ⊆ T)

/-- The restriction of a product chart to a subset of its domain. -/
def restrict : PairChart A π Z S where
  base := TopCat.of {x : C.base // (C.baseHomeo x : Y) ∈ S}
  total :=
    { toFun z := ⟨C.total (z.1.1, z.2), by
        rw [mem_preimage, C.proj]
        exact z.1.2⟩
      invFun e := (⟨(C.total.symm ⟨e.1, hST e.2⟩).1, by
        rw [← C.proj, C.total.apply_symm_apply]
        exact e.2⟩, (C.total.symm ⟨e.1, hST e.2⟩).2)
      left_inv z := by
        have h : C.total.symm ⟨(C.total (z.1.1, z.2) : E), _⟩ = (z.1.1, z.2) :=
          C.total.symm_apply_apply _
        exact Prod.ext (Subtype.ext (congrArg (fun w : C.base × F ↦ w.1) h))
          (congrArg (fun w : C.base × F ↦ w.2) h)
      right_inv e := Subtype.ext (congrArg (fun w : ↥(π ⁻¹' T) ↦ (w : E))
        (C.total.apply_symm_apply ⟨e.1, hST e.2⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  baseHomeo :=
    { toFun x := ⟨C.baseHomeo x.1, x.2⟩
      invFun y := ⟨C.baseHomeo.symm ⟨y.1, hST y.2⟩, by
        rw [C.baseHomeo.apply_symm_apply]
        exact y.2⟩
      left_inv x := Subtype.ext (C.baseHomeo.symm_apply_apply x.1)
      right_inv y := Subtype.ext (congrArg (fun w : T ↦ (w : Y))
        (C.baseHomeo.apply_symm_apply ⟨y.1, hST y.2⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  mem_iff z := C.mem_iff (z.1.1, z.2)
  proj z := C.proj (z.1.1, z.2)

theorem restrict_fiber (x : (C.restrict hST).base) : (C.restrict hST).fiber x = C.fiber x.1 := rfl

end PairChart

variable {k : Type w} [Field k] {ι : ℕ → Type w} [∀ p, Fintype (ι p)] {F : TopCat.{w}} {A : Set F}
  {E Y : TopCat.{w}} (π : E ⟶ Y) (Z : Set E)
  (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
  {κ : Type w} {V : κ → Set Y}

/-- **The Leray–Hirsch map over an arbitrary subset of the base.** Let `(E, Z) → Y` be a product
with fibre `(F, A)` over the members of an open covering, and let `c p i` be classes that restrict
to a basis of the cohomology of the fibres. Then the Leray–Hirsch map over every subset `S` of `Y`
is bijective. -/
theorem bijective_lerayHirschRestrict_of_localProduct (hVo : ∀ i, IsOpen (V i))
    (hV : ⋃ i, V i = univ)
    (hloc : ∀ i, ∃ C : PairChart A π Z (V i), ∀ (x : C.base) (p : ℕ),
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (C.fiber x) p (c p i))) (S : Set Y) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict (ModuleCat.of k k) π Z S c m) := by
  have key := bijective_pairLerayHirsch_of_isOpenCover_field (X := of ↥(π ⁻¹' S)) (Y := of S)
    (ModuleCat.of k k)
    (ofHom (π.hom.restrictPreimage S)) (Subtype.val ⁻¹' (π ⁻¹' S ∩ Z) : Set ↥(π ⁻¹' S))
    (V := fun i ↦ (Subtype.val ⁻¹' V i : Set S))
    (fun i ↦ (hVo i).preimage continuous_subtype_val)
    (by rw [← preimage_iUnion, hV, preimage_univ]) (restrictClasses π Z S c)
    (fun T _ ⟨i, hT⟩ q ↦ by
      obtain ⟨C, hC⟩ := hloc i
      have hT' : Subtype.val '' T ⊆ V i := image_subset_iff.2 hT
      have := (bijective_lerayHirschRestrict_restrict_iff (ModuleCat.of k k) π Z
        (show Subtype.val '' T ⊆ S from Subtype.coe_image_subset S T) c q).2
          ((C.restrict hT').bijective_lerayHirschRestrict c (fun x p ↦ hC x.1 p) q)
      rwa [preimage_image_eq _ Subtype.val_injective] at this) m
  exact (bijective_pairLerayHirsch_iff_of_isIso (TopPair.ofSubsetPreimageValIso
    (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).hom (𝟙 _)
    (g := ofHom (π.hom.restrictPreimage S))
    (by rw [TopPair.ofSubsetPreimageValIso_hom_fst]; exact TopCat.ext fun _ ↦ rfl) _ m).1 key

/-- **Degeneration for local products with extending classes.** Under the assumptions of the
Leray–Hirsch theorem the spectral sequence of the restrictions to the parts over `B j` degenerates,
if every cohomology class of `B j` has the same restriction to `B i`, `i < j`, as a class of
`Y`. -/
theorem degenerates_preimageTower_of_localProduct (hVo : ∀ i, IsOpen (V i))
    (hV : ⋃ i, V i = univ)
    (hloc : ∀ i, ∃ C : PairChart A π Z (V i), ∀ (x : C.base) (p : ℕ),
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (C.fiber x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (C.fiber x) p (c p i)))
    {B : ℤ → Set Y} (hB : Monotone B)
    (hext : ∀ (i j : ℤ) (hij : i < j) (q : ℕ)
      (a : (of ↥(B j)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q),
      ∃ b : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q,
        TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (B i))) q b =
          TopCat.singularCohomologyMap (ofHom (ContinuousMap.inclusion (hB hij.le))) q a) :
    (preimageTower π Z (ModuleCat.of k k) (ModuleCat.of k k) hB).Degenerates := by
  refine RestrictionTower.degenerates_of_lifts _ fun i j hij n α ↦ ?_
  obtain ⟨a, rfl⟩ := (bijective_lerayHirschRestrict_of_localProduct π Z c hVo hV hloc (B j) n).2 α
  choose b hb using fun l : LHIndex ι n ↦ hext i j hij _ (a l)
  refine ⟨pairLerayHirsch (ModuleCat.of k k) (TopPair.ofSubset Z) π c n b, ?_⟩
  change TopPair.singularCohomologyMap (restrictPreimagePairMap π Z (B i)) n _ =
    TopPair.singularCohomologyMap (overPairMap π (hB hij.le)) n _
  refine (pairLerayHirsch_naturality (restrictPreimagePairMap π Z (B i))
    (restrictPreimageHom π Z (B i)) π (ofHom (ContinuousMap.subtypeVal (B i)))
    (TopCat.ext fun x ↦ congrArg π (restrictPreimagePairMap_fst_apply π Z _ x)) c n b).symm.trans ?_
  refine Eq.trans ?_ (lerayHirschRestrict_naturality π Z (hB hij.le) c n a)
  exact congrArg _ (funext hb)

/-! ### Skeleta -/

section Skeleton

open RelCWComplex TauCeti

variable (Y) [T2Space Y] [CWComplex (univ : Set Y)]

/-- The `q`-skeleton of a CW complex `Y`, `q ∈ ℤ`; it is empty for `q < 0`. -/
abbrev skeletonStage (q : ℤ) : Set Y := skeletonLT (univ : Set Y) ((q + 1).toNat : ℕ∞)

theorem monotone_skeletonStage : Monotone (skeletonStage Y) :=
  fun _ _ h ↦ skeletonLT_mono (by exact_mod_cast Int.toNat_le_toNat (by lia))

theorem skeletonStage_eq_empty {q : ℤ} (hq : q < 0) : skeletonStage Y q = ∅ := by
  rw [skeletonStage, Int.toNat_of_nonpos (by lia), Nat.cast_zero, skeletonLT_zero_eq_base]

/-- The cohomology of the `q`-skeleton vanishes above degree `q`. -/
theorem isZero_singularCohomology_skeletonStage (q : ℤ) (n : ℕ) (hn : q < n) :
    IsZero ((of ↥(skeletonStage Y q)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      n) := by
  rcases n with _ | n
  · have : IsEmpty ↥(skeletonStage Y q) := by
      rw [skeletonStage_eq_empty Y (by simpa using hn)]
      infer_instance
    exact isZero_singularCohomology_of_isEmpty _ _ _ _ _
  · have : IsEmpty (cell (skeletonLT (univ : Set Y) ((q + 1).toNat : ℕ∞) : Set Y) (n + 1)) := by
      refine ⟨fun e ↦ ?_⟩
      have h := e.2
      simp only [skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] at h
      lia
    exact isZero_singularCohomology_succ_of_isEmpty_cell _ _ _ n

/-- **Classes on skeleta.** Every cohomology class of the `j`-skeleton of a CW complex `Y` has the
same restriction to the `i`-skeleton, `i < j`, as a class of `Y`. -/
theorem exists_extension_skeleton {i j : ℤ} (hij : i < j) (q : ℕ)
    (a : (of ↥(skeletonStage Y j)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    ∃ b : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q,
      TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (skeletonStage Y i))) q b =
        TopCat.singularCohomologyMap
          (ofHom (ContinuousMap.inclusion (monotone_skeletonStage Y hij.le))) q a := by
  rcases lt_or_ge (q : ℤ) j with hq | hq
  · have hj : skeletonStage Y j ⊆ univ := subset_univ _
    have hA : (skeletonLT (univ : Set Y) ((j.toNat : ℕ) + 1) : Set Y) = skeletonStage Y j := by
      rw [skeletonStage, show (j + 1).toNat = j.toNat + 1 by lia, Nat.cast_add, Nat.cast_one]
    have h₁ : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (ofHom (ContinuousMap.inclusion hj)) q) :=
      (isNConnected_inclusion_skeletonLT hA hj).isIso_singularCohomologyMap k k _
        (show q < j.toNat by lia)
    have h₂ : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k)
          (isoOfHomeo (X := of ↥(univ : Set Y)) (Homeomorph.Set.univ Y)).hom q) :=
      isIso_singularCohomologyMap_of_isIso _ q
    obtain ⟨a', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h₁).2 a
    obtain ⟨b, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h₂).2 a'
    refine ⟨b, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
    rfl
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_skeletonStage (k := k) Y i q (by lia))
    exact ⟨0, Subsingleton.elim _ _⟩

end Skeleton

end TopComb
