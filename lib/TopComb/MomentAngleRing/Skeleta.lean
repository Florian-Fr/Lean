module

public import TopComb.MomentAngleRing.JoinProducts
public import TopComb.CohenMacaulay.Basic
public import TopComb.Cohomology.OpenComplement
public import TopComb.Nerve.Generalized
public import TauCeti.AlgebraicTopology.Cellular.Dimension

/-!
# Vanishing of products by degree, and skeleta of simplices

If the reduced cohomology groups of all full subcomplexes of `K` on nonempty sets of vertices are
concentrated in one common degree `d - 1` with `d > 0`, then all products of classes of positive
degree in the cohomology ring of the moment-angle complex `Z_K` vanish: the parts for `I` and `J`
lie in the degrees `d + |I|` and `d + |J|`, whereas the part for `I ∪ J` lies in the degree
`d + |I| + |J|`. The skeleta of a simplex satisfy the condition.

## Main statements

* `TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_isConnBelow`,
  `TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_card_le`: vanishing of the reduced
  cohomology below the connectivity and above the dimension.
* `TopComb.MomentAngleRing.mul_eq_zero_of_concentrated`: the vanishing of products by degree.
* `TopComb.MomentAngleRing.mul_eq_zero_skeleton_top`: the vanishing of products for the skeleta of a
  simplex.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopologicalSpace TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

/-! ### Vanishing of reduced cohomology -/

section Vanishing

variable (R : Type) [CommRing R]

/-- The reduced cohomology of an `r`-connected space vanishes up to degree `r`, with coefficients in
any commutative ring. -/
theorem subsingleton_reducedCohomologyGroup_of_isConnBelow {Y : Type} [TopologicalSpace Y] {r : ℕ}
    (hY : IsConnBelow (r + 1) Y) {n : ℕ} (hn : n ≤ r) :
    Subsingleton (ReducedCohomologyGroup R Y n) := by
  obtain ⟨y⟩ := hY.1
  have hA : IsConnBelow r ({y} : Set Y) := .of_contractibleSpace r
  let P := TopPair.ofSubset (X := TopCat.of Y) ({y} : Set Y)
  have hrel : Limits.IsZero (P.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :=
    TopPair.isZero_singularCohomology_of_isZero_singularHomology (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R R) P n fun j hj =>
        OpenComplement.isZero_singularHomology_ofSubset hY hA R (hj.trans hn)
  have hinj (z : CohomologyGroup R (TopCat.of Y) n)
      (hz : degPull R (ContinuousMap.subtypeVal {y}) n z = 0) : z = 0 := by
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (P.singularCohomology_exact_space (ModuleCat.of R R) R (ModuleCat.of R R) n) z hz
    have := ModuleCat.subsingleton_of_isZero hrel
    rw [← hw, Subsingleton.elim w 0]
    exact map_zero _
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have h₀ (z : CohomologyGroup R (TopCat.of Y) n) : z ∈ pointClasses R Y n := by
    refine ⟨degPull R (ContinuousMap.const PUnit.{1} y) n z, ?_⟩
    rw [← sub_eq_zero]
    refine hinj _ ?_
    rw [map_sub, ← degPull_comp, ← degPull_comp, sub_eq_zero]
    refine congrArg (fun f => degPull R f n z) (ContinuousMap.ext fun x => ?_)
    exact x.2.symm
  exact (Submodule.Quotient.eq _).mpr (h₀ _)

variable {ι : Type} (K : PreAbstractSimplicialComplex ι)

theorem subsingleton_augmentedCohomology_zero {σ : Finset ι} (hσ : σ ∈ K) :
    Subsingleton (AugmentedCohomology K R 0) :=
  ⟨fun a b => Subtype.ext ((a.2 ⟨σ, hσ⟩).trans (b.2 ⟨σ, hσ⟩).symm)⟩

/-- If the polyhedron of `K` is `(m - 1)`-connected, then its reduced cohomology vanishes in the
degrees below `m`. -/
theorem subsingleton_augmentedCohomology_of_isConnBelow {m j : ℕ}
    (h : IsConnBelow m (Nerve.Poly K)) (hj : j ≤ m) : Subsingleton (AugmentedCohomology K R j) := by
  cases j with
  | zero =>
    obtain ⟨x⟩ := h.1
    exact subsingleton_augmentedCohomology_zero R K x.2
  | succ n =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hj)
    exact subsingleton_reducedCohomologyGroup_of_isConnBelow R h (Nat.le_of_succ_le_succ hj)

/-- If all faces of `K` have at most `d` elements, then the reduced cohomology of its polyhedron
vanishes in the degrees above `d - 1`. The coefficients are a principal ideal domain. -/
theorem subsingleton_augmentedCohomology_of_card_le [IsDomain R] [IsPrincipalIdealRing R]
    {d j : ℕ} (h : ∀ σ ∈ K, σ.card ≤ d) (hj : d < j) :
    Subsingleton (AugmentedCohomology K R j) := by
  classical
  cases j with
  | zero => exact absurd hj (Nat.not_lt_zero d)
  | succ n =>
    rcases d.eq_zero_or_pos with rfl | hd
    · have : IsEmpty (Nerve.Poly K) := ⟨fun x => absurd (h _ x.2)
        (Finset.card_pos.mpr (K.isRelLowerSet_faces x.2).1).not_ge⟩
      have := subsingleton_cohomologyGroup_of_isEmpty R (X := Nerve.Poly K) n
      exact (Submodule.Quotient.mk_surjective _).subsingleton
    let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    let L := PreCx.toCx K
    let e : L.Realization ≃ₜ Nerve.Poly K :=
      PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
    let _ := AbstractSimplicialComplex.realizationCWComplex L
    have hc (m : ℕ) (hm : d - 1 < m) : IsEmpty (Topology.RelCWComplex.cell
        (Set.univ : Set L.Realization) m) :=
      ⟨fun c => by
        have c' := AbstractSimplicialComplex.realizationCellEquiv L m c
        have h₁ := h _ c'.1.2
        have h₂ := c'.2
        rw [Finset.card_map, h₂] at h₁
        omega⟩
    have h₀ := isZero_singularCohomology_univ_of_isEmpty_cell_gt (X := L.Realization)
      (ModuleCat.of R R) (ModuleCat.of R R) hc (n := n) (by omega)
    have h₁ : Subsingleton (CohomologyGroup R (TopCat.of L.Realization) n) :=
      ModuleCat.subsingleton_of_isZero h₀
    have h₂ : Subsingleton (CohomologyGroup R (TopCat.of (Nerve.Poly K)) n) :=
      (degPullEquiv R e.toHomotopyEquiv n).toEquiv.subsingleton
    exact (Submodule.Quotient.mk_surjective _).subsingleton

end Vanishing

/-! ### Vanishing of products by degree -/

section Products

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  {K : PreAbstractSimplicialComplex ι}

/-- The part for the empty set lies in degree `0`. -/
theorem degreePart_empty_eq_bot (K : PreAbstractSimplicialComplex ι) {n : ℕ} (hn : 0 < n) :
    degreePart R (resetClosed_momentAngleComplex K) ∅ n = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : IsEmpty (Nerve.Poly (fullSubcomplexOn K ∅)) := ⟨fun x => by
    obtain ⟨i, -⟩ := ((fullSubcomplexOn K ∅).isRelLowerSet_faces x.2).1
    exact absurd i.2 (Finset.notMem_empty _)⟩
  have := subsingleton_cohomologyGroup_of_isEmpty R (X := Nerve.Poly (fullSubcomplexOn K ∅)) n
  have : Subsingleton (AugmentedCohomology (fullSubcomplexOn K ∅) R (n + 1)) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact Submodule.subsingleton_iff_eq_bot.mp
    (momentAnglePartEquiv K R ∅ (n + 1)).toEquiv.subsingleton

/-- If the reduced cohomology of `K_J` vanishes in the degree `j - 1`, then the part for `J`
vanishes in the degree `j + |J|`. -/
theorem degreePart_eq_bot_of_subsingleton {J : Finset ι} {n : ℕ}
    (h : ∀ j, n = j + J.card → Subsingleton (AugmentedCohomology (fullSubcomplexOn K J) R j)) :
    degreePart R (resetClosed_momentAngleComplex K) J n = ⊥ := by
  rcases lt_or_ge n J.card with hn | hn
  · exact degreePart_momentAngleComplex_eq_bot K R J hn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h j rfl
    exact Submodule.subsingleton_iff_eq_bot.mp (momentAnglePartEquiv K R J j).toEquiv.subsingleton

/-- **Vanishing of products by degree.** If the reduced cohomology groups of all full subcomplexes
of `K` on nonempty sets of vertices are concentrated in the degree `d - 1` with `d > 0`, then the
products of classes of positive degree in the cohomology ring of the moment-angle complex vanish.
The coefficients are any commutative ring. -/
theorem mul_eq_zero_of_concentrated {d : ℕ} (hd : 0 < d) (h : ∀ J : Finset ι, J.Nonempty →
      ∀ j ≠ d, Subsingleton (AugmentedCohomology (fullSubcomplexOn K J) R j))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (y : CohomologyGroup R (TopCat.of (momentAngleComplex K)) p)
    (z : CohomologyGroup R (TopCat.of (momentAngleComplex K)) q) :
    cohomologyOf p y * cohomologyOf q z = 0 := by
  have hbot {J : Finset ι} {n : ℕ} (hn : 0 < n) (hne : n ≠ d + J.card) :
      degreePart R (resetClosed_momentAngleComplex K) J n = ⊥ := by
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact degreePart_empty_eq_bot K hn
    · refine degreePart_eq_bot_of_subsingleton fun j hj => h J hJ j ?_
      rintro rfl
      exact hne hj
  have htop (n : ℕ) (w : CohomologyGroup R (TopCat.of (momentAngleComplex K)) n) :
      w ∈ ⨆ J, degreePart R (resetClosed_momentAngleComplex K) J n := by
    rw [(isInternal_degreePart R (resetClosed_momentAngleComplex K) n).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction _ (motive := fun y => cohomologyOf p y * cohomologyOf q z = 0)
    (htop p y) (fun I y hy => ?_) (by rw [map_zero, zero_mul])
      fun _ _ h₁ h₂ => by rw [map_add, add_mul, h₁, h₂, add_zero]
  refine Submodule.iSup_induction _ (motive := fun z => cohomologyOf p y * cohomologyOf q z = 0)
    (htop q z) (fun J z hz => ?_) (by rw [map_zero, mul_zero])
      fun _ _ h₁ h₂ => by rw [map_add, mul_add, h₁, h₂, add_zero]
  by_cases hI : p = d + I.card
  swap
  · rw [hbot hp hI, Submodule.mem_bot] at hy
    rw [hy, map_zero, zero_mul]
  by_cases hJ : q = d + J.card
  swap
  · rw [hbot hq hJ, Submodule.mem_bot] at hz
    rw [hz, map_zero, mul_zero]
  have hy' := cohomologyOf_mem_cohomologyPart.mpr hy
  have hz' := cohomologyOf_mem_cohomologyPart.mpr hz
  by_cases hIJ : Disjoint I J
  swap
  · exact mul_eq_zero_of_not_disjoint hIJ hy' hz'
  have hyz := mul_mem_cohomologyPart hy' hz'
  obtain ⟨w, hw⟩ : ∃ w : CohomologyGroup R (TopCat.of (momentAngleComplex K)) (p + q),
      cohomologyOf p y * cohomologyOf q z = cohomologyOf (p + q) w :=
    ⟨_, DirectSum.of_mul_of y z⟩
  rw [hw] at hyz ⊢
  rw [cohomologyOf_mem_cohomologyPart, hbot (by omega) (by
    rw [Finset.card_union_of_disjoint hIJ]; omega), Submodule.mem_bot] at hyz
  rw [hyz, map_zero]

/-! ### Skeleta of the simplex -/

omit [DecidableEq ι] [Fintype ι] in
theorem isConnBelow_fullSubcomplexOn_skeleton (k : ℕ) {J : Finset ι} (hJ : J.Nonempty) :
    IsConnBelow k (Nerve.Poly (fullSubcomplexOn
      ((⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex.skeleton k) J)) := by
  classical
  have h : fullSubcomplexOn
      ((⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex.skeleton k) J =
        (Nerve.simplexOn (univ : Set J)).skeleton k := by
    ext σ
    constructor
    · intro hσ
      obtain ⟨h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσ
      exact PreAbstractSimplicialComplex.mem_skeleton.mpr
        ⟨⟨Finset.map_nonempty.mp h₁, Set.subset_univ _⟩, by rwa [Finset.card_map] at h₂⟩
    · intro hσ
      obtain ⟨h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσ
      exact PreAbstractSimplicialComplex.mem_skeleton.mpr
        ⟨Finset.map_nonempty.mpr h₁.1, by rwa [Finset.card_map]⟩
  rw [h, ← isConnBelow_poly_iff_skeleton]
  have := Nerve.contractibleSpace_poly_simplexOn (V := J) (S := univ)
    ⟨⟨_, hJ.choose_spec⟩, trivial⟩
  exact .of_contractibleSpace k

/-- **Skeleta of a simplex.** For the `k`-skeleton of a simplex all products of classes of positive
degree in the cohomology ring of the moment-angle complex vanish. The coefficients are a principal
ideal domain. -/
theorem mul_eq_zero_skeleton_top [IsDomain R] [IsPrincipalIdealRing R] (k : ℕ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (y : CohomologyGroup R (TopCat.of (momentAngleComplex
      ((⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex.skeleton k))) p)
    (z : CohomologyGroup R (TopCat.of (momentAngleComplex
      ((⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex.skeleton k))) q) :
    cohomologyOf p y * cohomologyOf q z = 0 := by
  refine mul_eq_zero_of_concentrated k.succ_pos (fun J hJ j hj => ?_) hp hq y z
  rcases lt_or_gt_of_ne hj with hj | hj
  · exact subsingleton_augmentedCohomology_of_isConnBelow R _
      (isConnBelow_fullSubcomplexOn_skeleton k hJ) (Nat.le_of_lt_succ hj)
  · exact subsingleton_augmentedCohomology_of_card_le R _ (fun σ hσ => by
      have := (PreAbstractSimplicialComplex.mem_skeleton.mp hσ).2
      rwa [Finset.card_map] at this) hj

end Products

end TopComb.MomentAngleRing
