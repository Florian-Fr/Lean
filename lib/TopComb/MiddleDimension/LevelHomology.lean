module

public import TopComb.MiddleDimension.PairDifferences
public import TopComb.MiddleDimension.LevelAlgebra
public import TopComb.MiddleDimension.SphereClasses
public import TopComb.LowestHandles.SingleHandle

@[expose] public section

/-!
# The homology of a level above a handle

Let the class `x ∈ H_k(A; ℤ)` of the level `A` of a function `g` be killed by the only handle
between `A` and a regular level `C`, in the middle dimension. If `x` is primitive, then `H_k(C; ℤ)`
is torsion free of smaller rank than `H_k(A; ℤ)` (`TopComb.MiddleDimension.isTorsionFree_level`),
and the homology of `C` vanishes in the degrees `j < k - 1` and `k + 1` in which the homology of `A`
vanishes.
-/

noncomputable section

open Set Function Topology Module TauCeti CategoryTheory Limits
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.LowestHandles

namespace TopComb.MiddleDimension

section Sequence

variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

/-- The inclusion of a subset. -/
abbrev incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The boundary homomorphism `Hₙ₊₁(X, A) → Hₙ(A)`. -/
def pairBoundary (A : Set X) (n : ℕ) : PairHomology X A (n + 1) ⟶ AbsHomology A n :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ intObj (n + 1) n

theorem homMap_pairBoundary (w : PairHomology X A (n + 1)) :
    homMap (incl A) n (pairBoundary A n w) = 0 :=
  ConcreteCategory.congr_hom
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ_comp intObj (n + 1) n) w

theorem exists_pairBoundary_eq {a : AbsHomology A n} (h : homMap (incl A) n a = 0) :
    ∃ w, pairBoundary A n w = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_subspace intObj (n + 1) n) a h

theorem exists_homMap_incl_eq {x : AbsHomology X n} (h : toPair A n x = 0) :
    ∃ a, homMap (incl A) n a = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_space intObj n) x h

theorem exists_toPair_eq {w : PairHomology X A (n + 1)} (h : pairBoundary A n w = 0) :
    ∃ x, toPair A (n + 1) x = w :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_relative intObj (n + 1) n) w h

theorem homMap_incl_eq_zero (h : Subsingleton (PairHomology X A (n + 1))) {a : AbsHomology A n}
    (ha : homMap (incl A) n a = 0) : a = 0 := by
  obtain ⟨w, rfl⟩ := exists_pairBoundary_eq ha
  rw [Subsingleton.elim w 0, map_zero]

theorem subsingleton_of_pair (h₁ : Subsingleton (AbsHomology A n))
    (h₂ : Subsingleton (PairHomology X A n)) : Subsingleton (AbsHomology X n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := exists_homMap_incl_eq (A := A) (x := x) (Subsingleton.elim _ _)
  rw [Subsingleton.elim a 0, map_zero]

end Sequence

section Subsets

variable {M : Type} [TopologicalSpace M] {A B : Set M} {n : ℕ}

/-- A subset `A` of `B` as a subset of the space `B`. -/
def insideHomeo (h : A ⊆ B) : A ≃ₜ (Subtype.val ⁻¹' A : Set B) where
  toFun a := ⟨⟨a, h a.2⟩, a.2⟩
  invFun b := ⟨b.1.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem homMap_inclusion (h : A ⊆ B) (v : AbsHomology A n) :
    homMap (ContinuousMap.inclusion h) n v =
      homMap (incl (Subtype.val ⁻¹' A : Set B)) n (homMap (insideHomeo h : C(A, _)) n v) :=
  (congrArg (fun f ↦ homMap f n v) (ContinuousMap.ext fun _ ↦ rfl :
    ContinuousMap.inclusion h = (incl (Subtype.val ⁻¹' A : Set B)).comp (insideHomeo h : C(A, _)))
    ).trans (homMap_comp _ _ n v)

theorem bijective_homMap_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) : Bijective (homMap (e : C(X, Y)) n) := by
  refine bijective_iff_has_inverse.2 ⟨homMap (e.symm : C(Y, X)) n, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← homMap_comp]
    exact (congrArg (fun f ↦ homMap f n v) (ContinuousMap.ext e.symm_apply_apply)).trans
      (homMap_id n v)
  · rw [← homMap_comp]
    exact (congrArg (fun f ↦ homMap f n v) (ContinuousMap.ext e.apply_symm_apply)).trans
      (homMap_id n v)

theorem injective_homMap_inclusion (h : A ⊆ B)
    (h' : IsZero (PairHomology B (Subtype.val ⁻¹' A) (n + 1))) :
    Injective (homMap (ContinuousMap.inclusion h) n) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [homMap_inclusion] at hv
  have h1 := homMap_incl_eq_zero (ModuleCat.subsingleton_of_isZero h') hv
  exact (bijective_homMap_homeo (insideHomeo h) n).1 (h1.trans (map_zero _).symm)

theorem surjective_homMap_inclusion (h : A ⊆ B)
    (h' : IsZero (PairHomology B (Subtype.val ⁻¹' A) n)) :
    Surjective (homMap (ContinuousMap.inclusion h) n) := by
  intro x
  have := ModuleCat.subsingleton_of_isZero h'
  obtain ⟨b, rfl⟩ := exists_homMap_incl_eq (A := (Subtype.val ⁻¹' A : Set B)) (x := x)
    (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := (bijective_homMap_homeo (insideHomeo h) n).2 b
  exact ⟨a, homMap_inclusion h a⟩

/-- If `Hₙ₊₁(B, A) ≅ ℤ` and the kernel of `Hₙ(A) → Hₙ(B)` contains an element of infinite order,
then `Hₙ₊₁(A) → Hₙ₊₁(B)` is surjective. -/
theorem subsingleton_of_kernel (h : A ⊆ B) [IsTorsionFree ℤ (AbsHomology A n)]
    (e : PairHomology B (Subtype.val ⁻¹' A) (n + 1) ≃ₗ[ℤ] ℤ) {x : AbsHomology A n} (hx : x ≠ 0)
    (hx' : homMap (ContinuousMap.inclusion h) n x = 0)
    (hA : Subsingleton (AbsHomology A (n + 1))) : Subsingleton (AbsHomology B (n + 1)) := by
  let A' : Set B := Subtype.val ⁻¹' A
  obtain ⟨w₀, hw₀⟩ := exists_pairBoundary_eq ((homMap_inclusion h x).symm.trans hx')
  have hA' : Subsingleton (AbsHomology A' (n + 1)) :=
    (bijective_homMap_homeo (insideHomeo h) (n + 1)).2.subsingleton
  let β : PairHomology B A' (n + 1) →+ AbsHomology A n :=
    (homMap ((insideHomeo h).symm : C(A', A)) n).hom.toAddMonoidHom.comp
      (pairBoundary A' n).hom.toAddMonoidHom
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  have key : toPair A' (n + 1) v = 0 := by
    refine eq_zero_of_boundary e β (w₀ := w₀) (fun h0 ↦ hx ?_) ?_
    · refine (bijective_homMap_homeo (insideHomeo h) n).1 ?_
      refine hw₀.symm.trans (Eq.trans ?_ (map_zero _).symm)
      exact (bijective_homMap_homeo (insideHomeo h).symm n).1 (h0.trans (map_zero _).symm)
    · exact (congrArg _ (ConcreteCategory.congr_hom
        ((TopPair.ofSubset (X := TopCat.of B) A').singularHomologyπ_comp_singularHomologyδ
          intObj (n + 1) n) v)).trans
        (map_zero (homMap ((insideHomeo h).symm : C(A', A)) n).hom)
  obtain ⟨b, rfl⟩ := exists_homMap_incl_eq key
  rw [Subsingleton.elim b 0, map_zero]

end Subsets

section Level

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℝ} {a d : ℝ}
  {A : Set M} {k : ℕ} {x : AbsHomology A k}

theorem level_subset (h : IsHandleLevel I g a d A k k x) : A ⊆ g ⁻¹' Icc a d := by
  rw [← h.preimage_eq]
  exact fun y hy ↦ by rw [mem_preimage, hy]; exact left_mem_Icc.2 h.lt.le

theorem level_subset' (h : IsHandleLevel I g a d A k k x) : g ⁻¹' {d} ⊆ g ⁻¹' Icc a d :=
  fun y hy ↦ by rw [mem_preimage, hy]; exact right_mem_Icc.2 h.lt.le

/-- `Hⱼ(C) → Hⱼ(g⁻¹[a, d])` is injective for `j ≠ k - 1`. -/
theorem injective_level (h : IsHandleLevel I g a d A k k x) {j : ℕ} (hj : j + 1 ≠ k) :
    Injective (homMap (ContinuousMap.inclusion (level_subset' h)) j) :=
  injective_homMap_inclusion _ (h.isZero_top _ hj)

theorem subsingleton_level (h : IsHandleLevel I g a d A k k x) {j : ℕ} (hj : j + 1 < k)
    (hA : Subsingleton (AbsHomology A j)) : Subsingleton (AbsHomology (g ⁻¹' {d}) j) := by
  have h1 : Subsingleton (AbsHomology (g ⁻¹' Icc a d) j) :=
    (surjective_homMap_inclusion (level_subset h) (h.isZero_bottom _ (by omega))).subsingleton
  exact (injective_level h (by omega)).subsingleton

theorem ne_zero_of_primitive (hx : ∀ (m : ℤ) y, x = m • y → IsUnit m) : x ≠ 0 := fun h ↦
  not_isUnit_zero (hx 0 0 (h.trans (zero_zsmul _).symm))

variable [IsTorsionFree ℤ (AbsHomology A k)]

theorem subsingleton_level_succ (h : IsHandleLevel I g a d A k k x)
    (hx : ∀ (m : ℤ) y, x = m • y → IsUnit m) (hA : Subsingleton (AbsHomology A (k + 1))) :
    Subsingleton (AbsHomology (g ⁻¹' {d}) (k + 1)) := by
  have h1 := subsingleton_of_kernel (level_subset h) h.bottom.some (ne_zero_of_primitive hx)
    ((h.kernel (level_subset h) x).2 ⟨1, (one_zsmul x).symm⟩) hA
  exact (injective_level h (by omega)).subsingleton

/-- **The rank decreases.** The middle homology group of the level `C` is torsion free, and its rank
is smaller than the rank of `H_k(A)`. -/
theorem isTorsionFree_level [Module.Finite ℤ (AbsHomology A k)]
    (h : IsHandleLevel I g a d A k k x) (hx : ∀ (m : ℤ) y, x = m • y → IsUnit m) :
    IsTorsionFree ℤ (AbsHomology (g ⁻¹' {d}) k) ∧
      finrank ℤ (AbsHomology (g ⁻¹' {d}) k) < finrank ℤ (AbsHomology A k) :=
  isTorsionFree_and_finrank_lt hx
    (homMap (ContinuousMap.inclusion (level_subset h)) k).hom.toAddMonoidHom
    (surjective_homMap_inclusion (level_subset h) (h.isZero_bottom _ (by omega)))
    (h.kernel (level_subset h))
    (homMap (ContinuousMap.inclusion (level_subset' h)) k).hom.toAddMonoidHom
    (injective_level h (by omega))

end Level

end TopComb.MiddleDimension
