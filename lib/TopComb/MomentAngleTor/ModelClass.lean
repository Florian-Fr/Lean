module

public import TopComb.MomentAngleRing.TopPart
public import TopComb.MomentAngleRing.Vanishing
public import TopComb.MomentAngleTor.Gluing

/-!
# The cohomology ring of the complement of the coordinate subspaces

Let `K` be a simplicial complex on the finite linearly ordered set `ι` and `U` the complement of the
coordinate subspaces of `ℂ^ι` for the nonfaces of `K`. The comparison map from the finite Koszul
model to the cochains induces a map `modelClass` from the cocycles of the model, modulo the ideal of
`K`, to the singular cohomology ring of `U`. It is surjective, its kernel consists of the
coboundaries modulo the ideal, over every commutative ring. The file
`TopComb.MomentAngleTor.ModelProduct` proves that it preserves products.

## Main definitions and statements

* `TopComb.MomentAngleTor.Represents`: the relation between cocycles of the model and classes.
* `TopComb.MomentAngleTor.modelClass`: the class of a cocycle of the model.
* `TopComb.MomentAngleTor.modelClass_eq_zero_iff`, `TopComb.MomentAngleTor.exists_modelClass_eq`:
  the kernel and the surjectivity.
* `TopComb.MomentAngleTor.modelClass_mem_cohomologyPart`: the part of a set.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Finset TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.MomentAngleTor

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : PreAbstractSimplicialComplex ι}

omit [Fintype ι] [LinearOrder ι] in
variable (K) in
theorem isLowerSet_augFaces : IsLowerSet (augFaces K) := fun σ τ h hσ => augFaces_down σ hσ τ h

variable (K) in
/-- The complement of the coordinate subspaces for the nonfaces of `K`. -/
abbrev Complement : TopCat.{0} := TopCat.of (coordinateComplement K fun _ : ι => ℂ)

variable (K) in
/-- The inclusion of the complement into `ℂ^ι`. -/
abbrev complIncl : Complement K ⟶ Affine ι :=
  subIncl (X := Affine ι) (coordinateComplement K fun _ : ι => ℂ)

variable (K) in
/-- The open cover of the complement by the sets `openPart σ` for the faces `σ` and `σ = ∅`. -/
def complCover (σ : augFaces K) : Set (Complement K) := {x | x.1 ∈ openPart σ.1}

omit [LinearOrder ι] in
theorem isOpen_complCover (σ : augFaces K) : IsOpen (complCover K σ) :=
  (isOpen_openPart σ.1).preimage continuous_subtype_val

omit [Fintype ι] [LinearOrder ι] in
theorem iUnion_complCover : ⋃ σ, complCover K σ = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨σ, hσ, h⟩ := x.2
    exact Set.mem_iUnion.mpr ⟨⟨σ, hσ⟩, h⟩

omit [Fintype ι] [LinearOrder ι] in
/-- A cochain of `ℂ^ι` vanishes on the small simplices if and only if its restriction to the
complement does. -/
theorem complRes_mem_iff {a : CochRing R (Affine ι)} :
    cochMap (complIncl K) a ∈ cochVan R (complCover K) ↔ a ∈ famVan R (augFaces K) := by
  constructor
  · intro h
    refine mem_famVan.mpr fun σ hσ => ?_
    have e : subIncl (X := Affine ι) (openPart σ) =
        TopCat.ofHom ⟨fun x : openPart σ => (⟨⟨x.1, σ, hσ, x.2⟩, x.2⟩ : complCover K ⟨σ, hσ⟩),
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ ≫
            subIncl (X := Complement K) (complCover K ⟨σ, hσ⟩) ≫ complIncl K := rfl
    rw [openRes, e, cochMap_comp, cochMap_comp, mem_cochVan.mp h ⟨σ, hσ⟩, map_zero]
  · exact cochMap_mem_cochVan _ fun σ => ⟨σ, fun _ hx => hx⟩

/-! ### The classes -/

/-- The class `c` of the cohomology ring of the complement is represented by the element `a` of the
finite model: it is the class of a cocycle that agrees with the image of `a` on the small
simplices. -/
def Represents (K : PreAbstractSimplicialComplex ι) (a : KoszulModel ι R)
    (c : CohomologyRing R (Complement K)) : Prop :=
  ∃ z, cochD z = 0 ∧ cohClass z = c ∧
    z - cochMap (complIncl K) (modelMap R a) ∈ cochVan R (complCover K)

omit [LinearOrder ι] in
/-- A cocycle that vanishes on the small simplices has the class zero. -/
theorem cohClass_eq_zero_of_mem {z : CochRing R (Complement K)} (hz : cochD z = 0)
    (h : z ∈ cochVan R (complCover K)) : cohClass z = 0 := by
  obtain ⟨w, -, hw⟩ := exists_cochD_eq_of_mem_cochVan isOpen_complCover iUnion_complCover h hz
  exact (cohClass_eq_zero_iff hz).mpr ⟨w, hw⟩

theorem Represents.unique {a : KoszulModel ι R} {c c' : CohomologyRing R (Complement K)}
    (h : Represents K a c) (h' : Represents K a c') : c = c' := by
  obtain ⟨z, hz, rfl, hza⟩ := h
  obtain ⟨z', hz', rfl, hza'⟩ := h'
  rw [← sub_eq_zero, ← cohClass_sub hz hz']
  refine cohClass_eq_zero_of_mem (by rw [map_sub, hz, hz', sub_zero]) ?_
  have := Submodule.sub_mem _ hza hza'
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_represents {a : KoszulModel ι R} (ha : modelD a ∈ modelIdeal R (augFaces K)) :
    ∃ c, Represents K a c := by
  have h : cochD (cochMap (complIncl K) (modelMap R a)) ∈ cochVan R (complCover K) := by
    rw [← cochMap_cochD, cochD_modelMap]
    exact complRes_mem_iff.mpr (modelMap_mem_famVan (isLowerSet_augFaces K) ha)
  obtain ⟨w, hw, hw'⟩ := exists_cochD_eq_of_mem_cochVan isOpen_complCover iUnion_complCover h
    (cochD_cochD _)
  refine ⟨_, cochMap (complIncl K) (modelMap R a) - w, by rw [map_sub, hw', sub_self], rfl, ?_⟩
  rw [sub_sub_cancel_left]
  exact Submodule.neg_mem _ hw

theorem Represents.add {a b : KoszulModel ι R} {c c' : CohomologyRing R (Complement K)}
    (h : Represents K a c) (h' : Represents K b c') : Represents K (a + b) (c + c') := by
  obtain ⟨z, hz, rfl, hza⟩ := h
  obtain ⟨z', hz', rfl, hza'⟩ := h'
  refine ⟨z + z', by rw [map_add, hz, hz', add_zero], cohClass_add hz hz', ?_⟩
  rw [map_add, map_add, add_sub_add_comm]
  exact Submodule.add_mem _ hza hza'

theorem Represents.smul (r : R) {a : KoszulModel ι R} {c : CohomologyRing R (Complement K)}
    (h : Represents K a c) : Represents K (r • a) (r • c) := by
  obtain ⟨z, hz, rfl, hza⟩ := h
  refine ⟨r • z, by rw [map_smul, hz, smul_zero], cohClass_smul r hz, ?_⟩
  rw [map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ r hza

variable (R K) in
/-- The cocycles of the finite model modulo the ideal of `K`. -/
def modelCocycles : Submodule R (KoszulModel ι R) :=
  (modelIdeal R (augFaces K)).comap modelD

theorem mem_modelCocycles {a : KoszulModel ι R} :
    a ∈ modelCocycles R K ↔ modelD a ∈ modelIdeal R (augFaces K) := Iff.rfl

variable (R K) in
/-- **The class of a cocycle of the finite model** in the cohomology ring of the complement. -/
def modelClass : modelCocycles R K →ₗ[R] CohomologyRing R (Complement K) where
  toFun a := (exists_represents a.2).choose
  map_add' a b := (exists_represents (a + b).2).choose_spec.unique
    ((exists_represents a.2).choose_spec.add (exists_represents b.2).choose_spec)
  map_smul' r a := (exists_represents (r • a).2).choose_spec.unique
    ((exists_represents a.2).choose_spec.smul r)

theorem represents_modelClass (a : modelCocycles R K) : Represents K a.1 (modelClass R K a) :=
  (exists_represents a.2).choose_spec

theorem modelClass_eq {a : KoszulModel ι R} (ha : a ∈ modelCocycles R K)
    {c : CohomologyRing R (Complement K)} (h : Represents K a c) : modelClass R K ⟨a, ha⟩ = c :=
  (represents_modelClass ⟨a, ha⟩).unique h

/-- **The kernel**: the class of a cocycle is zero if and only if the cocycle is a coboundary modulo
the ideal. -/
theorem modelClass_eq_zero_iff (a : modelCocycles R K) :
    modelClass R K a = 0 ↔ ∃ y, modelD y - a.1 ∈ modelIdeal R (augFaces K) := by
  constructor
  · intro h
    obtain ⟨z, hz, hz₀, hza⟩ := represents_modelClass a
    rw [h] at hz₀
    obtain ⟨e, rfl⟩ := (cohClass_eq_zero_iff hz).mp hz₀
    obtain ⟨e', rfl⟩ := cochMap_subtypeVal_surjective (X := Affine ι)
      (coordinateComplement K fun _ : ι => ℂ) e
    rw [← cochMap_cochD, ← map_sub] at hza
    obtain ⟨y, -, hy, -⟩ := isQuasiIsoFor (R := R) (isLowerSet_augFaces K) a.1 e' a.2
      (complRes_mem_iff.mp hza)
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    refine modelClass_eq a.2 ⟨cochD (cochMap (complIncl K) (modelMap R y)), cochD_cochD _,
      (cohClass_eq_zero_iff (cochD_cochD _)).mpr ⟨_, rfl⟩, ?_⟩
    rw [← cochMap_cochD, cochD_modelMap, ← map_sub, ← map_sub]
    exact complRes_mem_iff.mpr (modelMap_mem_famVan (isLowerSet_augFaces K) hy)

/-- **Surjectivity**: each class of the complement is the class of a cocycle of the model. -/
theorem exists_modelClass_eq (c : CohomologyRing R (Complement K)) :
    ∃ a, modelClass R K a = c := by
  obtain ⟨z, hz, rfl⟩ := exists_cohClass_eq c
  obtain ⟨z', rfl⟩ := cochMap_subtypeVal_surjective (X := Affine ι)
    (coordinateComplement K fun _ : ι => ℂ) z
  have h : cochD z' - modelMap R (0 : KoszulModel ι R) ∈ famVan R (augFaces K) := by
    rw [map_zero, sub_zero, ← complRes_mem_iff, cochMap_cochD, hz]
    exact Submodule.zero_mem _
  obtain ⟨a, b, ha, hb⟩ := isQuasiIsoFor (R := R) (isLowerSet_augFaces K) 0 z'
    (by rw [map_zero]; exact Submodule.zero_mem _) h
  rw [sub_zero] at ha
  refine ⟨⟨a, ha⟩, modelClass_eq ha ⟨cochMap (complIncl K) z' - cochD (cochMap (complIncl K) b),
    by rw [map_sub, hz, cochD_cochD, sub_zero], ?_, ?_⟩⟩
  · rw [cohClass_sub hz (cochD_cochD _), (cohClass_eq_zero_iff (cochD_cochD _)).mpr ⟨_, rfl⟩,
      sub_zero]
  · rw [← cochMap_cochD, ← map_sub, ← map_sub, complRes_mem_iff, sub_right_comm]
    exact hb

/-! ### Resets of coordinates -/

omit [Fintype ι] in
/-- Two maps of algebras that agree on the letters agree on the words. -/
theorem LetterSystem.map_word_congr {T T' : Type*} [Ring T] [Algebra R T] [Ring T'] [Algebra R T']
    {S : ι → Type*} [∀ i, Ring (S i)] (A : LetterSystem ι R T S) {ψ ψ' : T →ₐ[R] T'} {L : List ι}
    (hu : ∀ i ∈ L, ψ (A.u i) = ψ' (A.u i)) (hv : ∀ i ∈ L, ψ (A.v i) = ψ' (A.v i))
    (ρ : Finset ι) : ψ (A.word L ρ) = ψ' (A.word L ρ) := by
  induction L with
  | nil => rw [A.word_nil, map_one, map_one]
  | cons x L ih =>
    have ih' := ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))
      (fun i hi => hv i (List.mem_cons_of_mem _ hi))
    rw [A.word_cons]
    by_cases hx : x ∈ ρ
    · rw [consFam_of_mem _ _ _ hx, map_mul, map_mul, ih', hv x List.mem_cons_self]
    · rw [consFam_of_notMem _ _ _ hx, map_smul, map_smul, map_mul, map_mul, ih',
        hu x List.mem_cons_self]

omit [Fintype ι] in
/-- A map of algebras that is zero on the letters with the index `i` is zero on the words that
contain such a letter. -/
theorem LetterSystem.map_word_eq_zero {T T' : Type*} [Ring T] [Algebra R T] [Ring T']
    [Algebra R T'] {S : ι → Type*} [∀ i, Ring (S i)] (A : LetterSystem ι R T S) {ψ : T →ₐ[R] T'}
    {L : List ι} {i : ι} (hi : i ∈ L) (hu : ψ (A.u i) = 0) (hv : ψ (A.v i) = 0)
    (ρ : Finset ι) : ψ (A.word L ρ) = 0 := by
  induction L with
  | nil => simp at hi
  | cons x L ih =>
    rw [A.word_cons]
    by_cases hx : x ∈ ρ
    · rw [consFam_of_mem _ _ _ hx, map_mul]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hv, zero_mul]
      · rw [ih hi, mul_zero]
    · rw [consFam_of_notMem _ _ _ hx, map_smul, map_mul]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hu, zero_mul, smul_zero]
      · rw [ih hi, mul_zero, smul_zero]

/-- The function `a` is supported on the pairs `(α, ρ)` with the union `I`. -/
def InStrand (I : Finset ι) (a : KoszulModel ι R) : Prop := ∀ α ρ, α ∪ ρ ≠ I → a α ρ = 0

theorem InStrand.modelMap_eq {I : Finset ι} {a : KoszulModel ι R} (h : InStrand I a) :
    modelMap R a = ∑ ρ ∈ I.powerset, strand a I ρ • sortedWord R I ρ := by
  rw [modelMap_apply, sum_eq_single I]
  · intro J _ hJ
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    rw [strand, h _ _ (by rwa [sdiff_union_of_subset (mem_powerset.mp hρ)]), zero_smul]
  · exact fun h => absurd (mem_univ I) h

omit [Fintype ι] in
variable (K) in
/-- The complement is closed under replacing coordinates by `1`. -/
theorem hReset : ResetClosed (fun _ : ι => (1 : ℂ)) (coordinateComplement K fun _ : ι => ℂ) :=
  resetClosed_coordinateComplement fun _ => one_ne_zero

/-- **The classes of the strand of `I` lie in the part for `I`** of the cohomology ring. -/
theorem modelClass_mem_cohomologyPart {I : Finset ι} (a : modelCocycles R K)
    (h : InStrand I a.1) : modelClass R K a ∈ cohomologyPart R (hReset K) I := by
  obtain ⟨z, hz, hzc, hza⟩ := represents_modelClass a
  -- the restriction of the reset
  let r (i : ι) : Complement K ⟶ Complement K := TopCat.ofHom (resetOn (hReset K) {i})
  have hr (i : ι) : cochMap (r i) z - cochMap (r i ≫ complIncl K) (modelMap R a.1) ∈
      cochVan R (complCover K) := by
    rw [cochMap_comp, ← map_sub]
    refine cochMap_mem_cochVan (U := complCover K) (V := complCover K) (r i) (fun σ => ⟨σ, ?_⟩) hza
    intro x hx j hj
    change ({i} : Finset ι).piecewise (fun _ => (1 : ℂ)) x.1 j ≠ 0
    by_cases hij : j ∈ ({i} : Finset ι)
    · rw [Finset.piecewise_eq_of_mem _ _ _ hij]
      exact one_ne_zero
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hij]
      exact hx j hj
  have hrz (i : ι) : cochD (cochMap (r i) z) = 0 := by rw [← cochMap_cochD, hz, map_zero]
  have hrc (i : ι) : ringPull R (resetOn (hReset K) {i}) (modelClass R K a) =
      cohClass (cochMap (r i) z) := by
    rw [← hzc]
    exact cohomologyRingMap_cohClass (r i) hz
  rw [mem_cohomologyPart]
  constructor
  · intro i hi
    have hri : ∀ x : Complement K, (r i ≫ complIncl K) x i = 1 := fun x => by
      change ({i} : Finset ι).piecewise (fun _ => (1 : ℂ)) x.1 i = 1
      rw [Finset.piecewise_eq_of_mem _ _ _ (mem_singleton_self i)]
    have hw (ρ : Finset ι) : cochMap (r i ≫ complIncl K) (sortedWord R I ρ) = 0 := by
      refine LetterSystem.map_word_eq_zero (letters R ι) ((Finset.mem_sort _).mpr hi) ?_ ?_ ρ
      · exact (cochMap_of _ _ _).trans
          (by rw [cochPull_letterU_of_const R _ i one_ne_zero hri, map_zero])
      · exact (cochMap_of _ _ _).trans
          (by rw [cochPull_letterV R _ i fun x => by rw [hri]; exact one_ne_zero, map_zero])
    have h₀ : cochMap (r i ≫ complIncl K) (modelMap R a.1) = 0 := by
      rw [h.modelMap_eq, map_sum]
      exact Finset.sum_eq_zero fun ρ _ => by rw [map_smul, hw, smul_zero]
    have := hr i
    rw [h₀, sub_zero] at this
    rw [hrc]
    exact cohClass_eq_zero_of_mem (hrz i) this
  · intro i hi
    have hco (j : ι) (hj : j ≠ i) : r i ≫ complIncl K ≫ coordMap j = complIncl K ≫ coordMap j := by
      ext x
      change ({i} : Finset ι).piecewise (fun _ => (1 : ℂ)) x.1 j = x.1 j
      rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hj)]
    have hu (j : ι) (hj : j ≠ i) : cochPull (r i ≫ complIncl K) 1 (letterU R j) =
        cochPull (complIncl K) 1 (letterU R j) := by
      rw [letterU, ← cochPull_comp, ← cochPull_comp, Category.assoc, hco j hj]
    have hw (ρ : Finset ι) : cochMap (r i ≫ complIncl K) (sortedWord R I ρ) =
        cochMap (complIncl K) (sortedWord R I ρ) := by
      refine LetterSystem.map_word_congr (letters R ι) (fun j hj => ?_) (fun j hj => ?_) ρ
      all_goals
        have hne : j ≠ i := fun e => hi (e ▸ (Finset.mem_sort _).mp hj)
        refine (cochMap_of _ _ _).trans (Eq.trans ?_ (cochMap_of _ _ _).symm)
      · rw [hu j hne]
      · rw [letterV, cochPull_cochDeg, cochPull_cochDeg, hu j hne]
    have h₀ : cochMap (r i ≫ complIncl K) (modelMap R a.1) =
        cochMap (complIncl K) (modelMap R a.1) := by
      rw [h.modelMap_eq, map_sum, map_sum]
      exact sum_congr rfl fun ρ _ => by rw [map_smul, map_smul, hw]
    have := hr i
    rw [h₀] at this
    change ringPull R (resetOn (hReset K) {i}) (modelClass R K a) = modelClass R K a
    rw [hrc]
    exact (modelClass_eq a.2 ⟨_, hrz i, rfl, this⟩).symm

end TopComb.MomentAngleTor
