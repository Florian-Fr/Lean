module

public import TopComb.PolyhedralProducts.CohomologySplitting
public import TopComb.PolyhedralProducts.DualPosetHomology

/-!
# The cohomology groups of moment-angle complexes over principal ideal domains

Let `K` be a simplicial complex on a finite set `ι`, and let `R` be a principal ideal domain, for
example `ℤ` or a field. For every `i` there is an isomorphism of `R`-modules

`Hⁱ(Z_K; R) ≅ ⨁_J H̃^{i - |J| - 1}(K_J; R)`

where `J` runs through the subsets of `ι` with at most `i` elements and `K_J` is the full subcomplex
on `J`. The reduced cohomology `H̃^{j - 1}(K_J; R)` is
`CohomologyOfCard R (augFaces (fullSubcomplexOn K J)) j`, the cohomology on the faces with `j`
vertices. The set `J = ∅` contributes `H⁰` of a point.

The proof applies the theorem of M. Goresky and R. MacPherson to the complement of the coordinate
subspaces, which is homotopy equivalent to `Z_K`. The intervals of the intersection poset are the
posets of the faces of the Alexander duals of the complexes `K_J`.

## Main statements

* `TopComb.PolyhedralProducts.nonempty_diskSphereProduct_cohomology_equiv`: the splitting for the
  polyhedral products of balls and spheres of arbitrary dimensions.
* `nonempty_momentAngleComplex_cohomology_equiv`,
  `nonempty_realMomentAngleComplex_cohomology_equiv`: the moment-angle complex and the real one.

## References

* M. Hochster, *Cohen-Macaulay rings, combinatorics, and simplicial complexes*, 1977.
* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial divisions*,
  2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368.
* M. Goresky, R. MacPherson, *Stratified Morse Theory*, 1988.
-/

@[expose] public section

open Set CategoryTheory Module TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex
open scoped Simplicial

namespace TopComb.PolyhedralProducts

/-! ### Products with trivial factors -/

section Products

variable {R X Y : Type*} [Semiring R] {A : X → Type*} {B : Y → Type*}
  [∀ x, AddCommMonoid (A x)] [∀ x, Module R (A x)] [∀ y, AddCommMonoid (B y)] [∀ y, Module R (B y)]

/-- Two products are isomorphic if the factors of the first one correspond to factors of the second
one, and the other factors of the second one are trivial. -/
theorem nonempty_pi_equiv_of_injective {f : X → Y} (hf : Function.Injective f)
    (e : ∀ x, Nonempty (A x ≃ₗ[R] B (f x))) (h : ∀ y, y ∉ range f → Subsingleton (B y)) :
    Nonempty ((∀ x, A x) ≃ₗ[R] ∀ y, B y) := by
  let g : (∀ y, B y) →ₗ[R] ∀ x, A x := LinearMap.pi fun x =>
    (e x).some.symm.toLinearMap ∘ₗ LinearMap.proj (f x)
  have hg : ∀ b x, g b x = (e x).some.symm (b (f x)) := fun _ _ => rfl
  refine ⟨(LinearEquiv.ofBijective g ⟨fun b b' hb => funext fun y => ?_, fun a => ?_⟩).symm⟩
  · by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      exact (e x).some.symm.injective (by rw [← hg, ← hg, hb])
    · have := h y hy
      exact Subsingleton.elim _ _
  · classical
    refine ⟨fun y => if hy : y ∈ range f then
      hy.choose_spec ▸ (e hy.choose).some (a hy.choose) else 0, funext fun x => ?_⟩
    have hx : f x ∈ range f := ⟨x, rfl⟩
    rw [hg, dite_eq_left hx, LinearEquiv.symm_apply_eq]
    have key : ∀ (x' : X) (h' : f x' = f x), h' ▸ (e x').some (a x') = (e x).some (a x) := by
      intro x' h'
      obtain rfl := hf h'
      rfl
    exact key _ hx.choose_spec

/-- The splitting of one factor of a product. -/
theorem nonempty_prod_equiv_pi (y₀ : Y) :
    Nonempty (((∀ y : {y // y ≠ y₀}, B y) × B y₀) ≃ₗ[R] ∀ y, B y) := by
  let g : (∀ y, B y) →ₗ[R] (∀ y : {y // y ≠ y₀}, B y) × B y₀ :=
    (LinearMap.pi fun y => LinearMap.proj y.1).prod (LinearMap.proj y₀)
  refine ⟨(LinearEquiv.ofBijective g ⟨fun b b' hb => funext fun y => ?_, fun a => ?_⟩).symm⟩
  · by_cases hy : y = y₀
    · subst hy
      exact congrArg Prod.snd hb
    · exact congrFun (congrArg Prod.fst hb) ⟨y, hy⟩
  · classical
    refine ⟨fun y => if hy : y = y₀ then hy ▸ a.2 else a.1 ⟨y, hy⟩,
      Prod.ext (funext fun y => ?_) ?_⟩
    · exact dite_eq_right y.2
    · exact dite_eq_left rfl

end Products

variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-! ### The intervals -/

section Interval

variable {ι : Type} [LinearOrder ι] [Finite ι] {K : PreAbstractSimplicialComplex ι}

/-- **The homology of the interval below a nonface.** For a nonempty set `σ` that is not a face, the
reduced homology in degree `|σ| + w - i - 2` of the poset of the nonempty nonfaces properly
contained in `σ` is the reduced cohomology of the full subcomplex on `σ` in degree `i - w - 1`. -/
theorem nonempty_augCellHomology_interval_equiv {a : NonfacePoset K} (ha : a < ⊤) {w i : ℕ}
    (h : w ≤ i) : Nonempty (augCellHomology R R (nerve (Ioo a ⊤)ᵒᵈ)
      (((a.support.card + w : ℕ) : ℤ) - i - 2) ≃ₗ[R]
        CohomologyOfCard R (augFaces (fullSubcomplexOn K a.support)) (i - w)) := by
  have hne : Nonempty a.support := (NonfacePoset.lt_top_iff.mp ha).to_subtype
  have hu := univ_notMem_fullSubcomplexOn a.support_notMem
  have hcard : Fintype.card a.support = a.support.card := Fintype.card_coe _
  obtain ⟨e⟩ := nonempty_interval_orderIso a ha
  by_cases h₁ : a.support.card + w ≤ i
  · have h₂ : Subsingleton (augCellHomology R R (nerve (Ioo a ⊤)ᵒᵈ)
        (((a.support.card + w : ℕ) : ℤ) - i - 2)) :=
      subsingleton_augCellHomology_of_lt R R _ (by push_cast; lia)
    have h₃ : Subsingleton
        (CohomologyOfCard R (augFaces (fullSubcomplexOn K a.support)) (i - w)) := by
      refine subsingleton_cohomologyOfCard_of_faces_eq_empty
        (Set.eq_empty_of_forall_notMem fun s hs => ?_)
      have h₄ : s = Finset.univ := (Finset.card_eq_iff_eq_univ s).mp
        (le_antisymm (Finset.card_le_univ s) (by rw [hs.2]; omega))
      rcases hs.1 with h₅ | h₅
      · exact Finset.univ_nonempty.ne_empty (h₄.symm.trans h₅)
      · exact hu (h₄ ▸ h₅)
    exact ⟨LinearEquiv.ofBijective 0 ⟨Function.injective_of_subsingleton _,
      Function.surjective_to_subsingleton _⟩⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, a.support.card + w = m + i + 1 :=
      ⟨a.support.card + w - i - 1, by omega⟩
    have g := augCellHomologyCongr R R (nerve (Ioo a ⊤)ᵒᵈ)
      (show (((a.support.card + w : ℕ) : ℤ) - i - 2) = (m : ℤ) - 1 by rw [hm]; push_cast; ring)
    obtain ⟨f⟩ := nonempty_augCellHomology_dual_equiv R hu e (m := m) (j := i - w) (by omega)
    exact ⟨g.trans f⟩

/-- For `w > i` the reduced homology of the interval in degree `|σ| + w - i - 2` vanishes. -/
theorem subsingleton_augCellHomology_interval {a : NonfacePoset K} (ha : a < ⊤) {w i : ℕ}
    (h : i < w) : Subsingleton (augCellHomology R R (nerve (Ioo a ⊤)ᵒᵈ)
      (((a.support.card + w : ℕ) : ℤ) - i - 2)) := by
  have hne : Nonempty a.support := (NonfacePoset.lt_top_iff.mp ha).to_subtype
  have hu := univ_notMem_fullSubcomplexOn a.support_notMem
  have hcard : Fintype.card a.support = a.support.card := Fintype.card_coe _
  obtain ⟨e⟩ := nonempty_interval_orderIso a ha
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a.support.card + w = d + i + 2 :=
    ⟨a.support.card + w - i - 2, by have := (NonfacePoset.lt_top_iff.mp ha).card_pos; omega⟩
  have g : augCellHomology R R (nerve (Ioo a ⊤)ᵒᵈ) (((a.support.card + w : ℕ) : ℤ) - i - 2) ≃ₗ[R]
      augCellHomology R R (nerve (Ioo a ⊤)ᵒᵈ) d :=
    augCellHomologyCongr R R _ (by rw [hd]; push_cast; ring)
  obtain ⟨f⟩ := nonempty_augCellHomology_equiv_redHom R
    ((posetNerveRealizationHomeomorph (Ioo a ⊤)ᵒᵈ).trans
      ((Nerve.orderComplexHomeomorphOfOrderIso e).trans
        ((Nerve.orderComplexDualHomeomorph _).symm.trans (Nerve.orderComplexFaceHomeomorph _))))
    (e.toEquiv.trans OrderDual.ofDual) d
  have h₁ : Subsingleton
      (RedHom R (augFaces (fullSubcomplexOn K a.support).alexanderDual) d) := by
    refine subsingleton_redHom_of_faces_eq_empty R (Set.eq_empty_of_forall_notMem fun s hs => ?_)
    have h₂ : s = Finset.univ := (Finset.card_eq_iff_eq_univ s).mp
      (le_antisymm (Finset.card_le_univ s) (by rw [hs.2]; omega))
    have h₃ := (mem_alexanderDual_iff_compl hu).mp hs.1
    rw [h₂, Finset.compl_univ] at h₃
    exact h₃ (.inl rfl)
  exact (g.trans f).toEquiv.subsingleton

end Interval

/-! ### The splitting -/

section Splitting

variable {ι : Type} [LinearOrder ι] [Fintype ι] (K : PreAbstractSimplicialComplex ι)
  (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **The cohomology of the polyhedral products of balls and spheres** (M. Hochster, I. V. Baskakov,
V. M. Buchstaber and T. E. Panov; A. Bahri, M. Bendersky, F. R. Cohen and S. Gitler). Let the space
`E i` have the dimension `k i + 1`. Over a principal ideal domain, the cohomology of the polyhedral
product `(D, S)^K` of the unit balls and the unit spheres in degree `i` is the direct sum over the
sets `J` of vertices of the reduced cohomology of the full subcomplexes `K_J` in degree
`i - 1 - ∑_{j ∈ J} k j`. -/
theorem nonempty_diskSphereProduct_cohomology_equiv {k : ι → ℕ}
    (hE : ∀ i, finrank ℝ (E i) = k i + 1) (i : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (diskSphereProduct K E)) i ≃ₗ[R]
      ∀ J : {J : Finset ι // ∑ j ∈ J, k j ≤ i},
        CohomologyOfCard R (augFaces (fullSubcomplexOn K J.1)) (i - ∑ j ∈ J.1, k j)) := by
  classical
  have : ∀ i, FiniteDimensional ℝ (E i) := fun i => .of_finrank_eq_succ (hE i)
  have : ∀ i, Nontrivial (E i) := fun i => nontrivial_of_finrank_pos (R := ℝ) (by rw [hE i]; simp)
  have := Fintype.ofFinite (NonfacePoset K)
  let A := coordinateFlatSystem K E
  let Y := TopCat.toSSet.obj (TopCat.of A.complement)
  let T := {J : Finset ι // ∑ j ∈ J, k j ≤ i}
  let B : T → Type := fun J =>
    CohomologyOfCard R (augFaces (fullSubcomplexOn K J.1)) (i - ∑ j ∈ J.1, k j)
  let o : T := ⟨∅, by simp⟩
  have hc : ∀ x : NonfacePoset K, A.codim x = x.support.card + ∑ j ∈ x.support, k j := fun x => by
    rw [codim_coordinateFlatSystem, Finset.sum_congr rfl fun i _ => hE i, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one, add_comm]
  let G : Iio (⊤ : NonfacePoset K) → Type := fun x =>
    augCellHomology R R (nerve (Ioo x.1 ⊤)ᵒᵈ) ((A.codim x.1 : ℤ) - i - 2)
  let X := {x : Iio (⊤ : NonfacePoset K) // ∑ j ∈ x.1.support, k j ≤ i}
  -- the theorem of Goresky and MacPherson
  obtain ⟨e₁⟩ : Nonempty (augCellCohomology R R Y i ≃ₗ[R] ∀ x, G x) :=
    A.nonempty_augCellCohomology_complement_equiv (coordinateFlatSystem_space_top K E) R R i
  obtain ⟨e₂⟩ : Nonempty ((∀ x : X, G x.1) ≃ₗ[R] ∀ x, G x) := by
    refine nonempty_pi_equiv_of_injective Subtype.val_injective (fun x => ⟨.refl R _⟩)
      fun x hx => ?_
    have h : ¬ ∑ j ∈ x.1.support, k j ≤ i := fun h => hx ⟨⟨x, h⟩, rfl⟩
    change Subsingleton (augCellHomology R R _ _)
    rw [hc]
    exact subsingleton_augCellHomology_interval R x.2 (not_le.mp h)
  obtain ⟨e₃⟩ : Nonempty ((∀ x : X, G x.1) ≃ₗ[R] ∀ J : {J : T // J ≠ o}, B J.1) := by
    let f : X → {J : T // J ≠ o} := fun x => ⟨⟨x.1.1.support, x.2⟩, fun h =>
      (NonfacePoset.lt_top_iff.mp x.1.2).ne_empty (congrArg Subtype.val h)⟩
    refine nonempty_pi_equiv_of_injective (f := f) (fun x y h => ?_)
      (fun x => ?_) fun J hJ => ?_
    · exact Subtype.ext (Subtype.ext (NonfacePoset.support_injective
        (congrArg (fun z => z.1.1) h)))
    · change Nonempty (augCellHomology R R _ _ ≃ₗ[R] _)
      rw [hc]
      exact nonempty_augCellHomology_interval_equiv R x.1.2 x.2
    · have hne : J.1.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => J.2 (Subtype.ext h)
      have hK : J.1.1 ∈ K := by
        by_contra h
        exact hJ ⟨⟨⟨NonfacePoset.mk J.1.1 h, NonfacePoset.lt_top_iff.mpr hne⟩, J.1.2⟩, rfl⟩
      have : Nonempty J.1.1 := hne.to_subtype
      refine subsingleton_cohomologyOfCard_of_univ_mem augFaces_down (.inr ?_) _
      change Finset.univ.map _ ∈ K
      convert hK
      ext i
      simp
  obtain ⟨e₄⟩ : Nonempty (((∀ J : {J : T // J ≠ o}, B J.1) × B o) ≃ₗ[R] ∀ J, B J) :=
    nonempty_prod_equiv_pi (R := R) (B := B) o
  have e₅ : augCellCohomology R R Y i ≃ₗ[R] ∀ J : {J : T // J ≠ o}, B J.1 :=
    e₁.trans (e₂.symm.trans e₃)
  have hv : ∀ v : (∅ : Finset ι), {v} ∉ augFaces (fullSubcomplexOn K ∅) := fun v =>
    absurd v.2 (Finset.notMem_empty _)
  -- the cohomology and the reduced cohomology
  obtain ⟨e₆⟩ : Nonempty ((cellCochains R R Y ⊥).homology i ≃ₗ[R]
      (∀ J : {J : T // J ≠ o}, B J.1) × B o) := by
    cases i with
    | zero =>
      have : Nonempty (Y _⦋0⦌) := A.nonempty_complementSimplices
      obtain ⟨f⟩ := nonempty_cellCohomology_zero_equiv R R Y
      obtain ⟨g⟩ : Nonempty (B o ≃ₗ[R] R) := by
        change Nonempty (CohomologyOfCard R (augFaces (fullSubcomplexOn K ∅)) 0 ≃ₗ[R] R)
        exact nonempty_cohomologyOfCard_zero_equiv (.inl rfl) hv
      exact ⟨f.trans (e₅.prodCongr g.symm)⟩
    | succ i =>
      have hB : Subsingleton (B o) := by
        change Subsingleton (CohomologyOfCard R (augFaces (fullSubcomplexOn K ∅)) (i + 1))
        refine subsingleton_cohomologyOfCard_of_faces_eq_empty
          (Set.eq_empty_of_forall_notMem fun s hs => ?_)
        have h₁ := hs.2
        rw [Finset.eq_empty_of_isEmpty s] at h₁
        simp at h₁
      have hu : Unique (B o) := uniqueOfSubsingleton 0
      have f := augCellCohomologyEquivOfPos R R Y (d := ((i + 1 : ℕ) : ℤ)) (by push_cast; rfl)
      exact ⟨f.symm.trans (e₅.trans (LinearEquiv.prodUnique (M₂ := B o)).symm)⟩
  have e₇ : CohomologyGroup R (TopCat.of A.complement) i ≃ₗ[R] ∀ J, B J :=
    (cellCochainsHomologyEquiv R R Y i).symm.trans (e₆.trans e₄)
  have e₈ : CohomologyGroup R (TopCat.of (coordinateComplement K E)) i ≃ₗ[R] ∀ J, B J := by
    rw [← complement_coordinateFlatSystem K E]
    exact e₇
  exact ⟨(homotopyPullback (complementHomotopyEquiv K E) (ModuleCat.of R R) i).symm.trans e₈⟩

variable {K E} in
/-- The splitting with the sums of the numbers `k j` given by a function `w`. -/
theorem nonempty_diskSphereProduct_cohomology_equiv_of_sum_eq {k : ι → ℕ} {w : Finset ι → ℕ}
    (hE : ∀ i, finrank ℝ (E i) = k i + 1) (hw : ∀ J, ∑ j ∈ J, k j = w J) (i : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (diskSphereProduct K E)) i ≃ₗ[R]
      ∀ J : {J : Finset ι // w J ≤ i},
        CohomologyOfCard R (augFaces (fullSubcomplexOn K J.1)) (i - w J.1)) := by
  obtain rfl : (fun J => ∑ j ∈ J, k j) = w := funext hw
  exact nonempty_diskSphereProduct_cohomology_equiv R K E hE i

/-- **The cohomology of the moment-angle complex** (V. M. Buchstaber and T. E. Panov, by the theorem
of M. Hochster) over a principal ideal domain, for example `ℤ`:
`Hⁱ(Z_K; R) ≅ ⨁_J H̃^{i - |J| - 1}(K_J; R)`. -/
theorem nonempty_momentAngleComplex_cohomology_equiv (i : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (momentAngleComplex K)) i ≃ₗ[R]
      ∀ J : {J : Finset ι // J.card ≤ i},
        CohomologyOfCard R (augFaces (fullSubcomplexOn K J.1)) (i - J.1.card)) :=
  nonempty_diskSphereProduct_cohomology_equiv_of_sum_eq R (E := fun _ => ℂ)
    (k := fun _ => 1) (w := Finset.card) (fun _ => by simp) (fun _ => by simp) i

/-- **The cohomology of the real moment-angle complex** over a principal ideal domain:
`Hⁱ ≅ ⨁_J H̃^{i - 1}(K_J; R)`, the sum over all sets `J` of vertices. -/
theorem nonempty_realMomentAngleComplex_cohomology_equiv (i : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (realMomentAngleComplex K)) i ≃ₗ[R]
      ∀ J : Finset ι, CohomologyOfCard R (augFaces (fullSubcomplexOn K J)) i) := by
  obtain ⟨e⟩ := nonempty_diskSphereProduct_cohomology_equiv_of_sum_eq R (K := K)
    (E := fun _ => ℝ) (k := fun _ => 0) (w := fun _ => 0) (fun _ => by simp) (fun _ => by simp) i
  exact ⟨e.trans (LinearEquiv.piCongrLeft R
    (fun J : Finset ι => CohomologyOfCard R (augFaces (fullSubcomplexOn K J)) i)
      (Equiv.subtypeUnivEquiv fun _ => Nat.zero_le i))⟩

end Splitting

end TopComb.PolyhedralProducts
