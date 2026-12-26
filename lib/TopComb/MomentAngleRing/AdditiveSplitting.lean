module

public import TopComb.MomentAngleRing.TopPart
public import TopComb.MomentAngleRing.Vanishing
public import TopComb.PolyhedralProducts.BettiNumbers

/-!
# The splitting of the cohomology of moment-angle complexes over every ring

Let `K` be a simplicial complex on a finite set `ι` and let `R` be a commutative ring. The parts of
the cohomology of the moment-angle complex `Z_K` for the sets `J` of coordinates are computed from
the full subcomplexes `K_J`: the part of `H^{j + |J|}(Z_K; R)` for `J` is the reduced cohomology of
the polyhedron of `K_J` in degree `j - 1`. For the real moment-angle complex the part of `H^j` for
`J` is the reduced cohomology of `K_J` in degree `j - 1`, without the shift by `|J|`.

For principal ideal domains the additive result, without the identification of the summands as
parts of the ring, is `TopComb.PolyhedralProducts.nonempty_momentAngleComplex_cohomology_equiv`.

## Main statements

* `TopComb.MomentAngleRing.momentAnglePartEquiv`,
  `TopComb.MomentAngleRing.degreePart_momentAngleComplex_eq_bot`,
  `TopComb.MomentAngleRing.realMomentAnglePartEquiv`: the parts.
* `TopComb.MomentAngleRing.momentAnglePartEquiv_restrictPart`,
  `TopComb.MomentAngleRing.realMomentAnglePartEquiv_restrictPart`: the isomorphisms are natural for
  subcomplexes.
* `TopComb.MomentAngleRing.nonempty_momentAngleComplex_splitting`,
  `TopComb.MomentAngleRing.nonempty_realMomentAngleComplex_splitting`: the splittings of the
  cohomology in a fixed degree.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *The polyhedral product functor: a method of
  decomposition for moment-angle complexes, arrangements and related spaces*, 2010.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι]

/-! ### Sections and equivalences in a fixed degree -/

section Section

variable {X : ι → Type} [∀ i, TopologicalSpace (X i)] {a : ∀ i, X i} {P : Set (∀ i, X i)}
  (R : Type) [CommRing R]

theorem degPull_resetOn_of_mem {hP : ResetClosed a P} {J T : Finset ι} {n : ℕ}
    {z : CohomologyGroup R (TopCat.of P) n} (hz : z ∈ degreePart R hP J n) (hT : Disjoint T J) :
    degPull R (resetOn hP T) n z = z := by
  have hof : Function.Injective (cohomologyOf (K := R) (X := TopCat.of P) n) :=
    DirectSum.of_injective n
  have := ringPull_resetOn_of_mem (cohomologyOf_mem_cohomologyPart.mpr hz) hT
  rw [ringPull_cohomologyOf] at this
  exact hof this

/-- The part for `J` in degree `n` is the part of the cohomology of the section `P_J` for the set
of all its coordinates. -/
def degreePartEquiv [Fintype ι] (hP : ResetClosed a P) (J : Finset ι) (n : ℕ) :
    degreePart R hP J n ≃ₗ[R]
    degreePart R (resetClosed_coordinateSection hP J) Finset.univ n :=
  LinearEquiv.ofLinearMap
    ((degPull R (sectionInclusion a P J) n).restrict fun z hz => by
      rw [mem_degreePart] at hz
      rw [mem_degreePart_univ]
      intro i
      rw [← degPull_comp, ← resetOn_comp_sectionInclusion (hP := hP), degPull_comp, hz.1 i.1 i.2,
        map_zero])
    ((degPull R (sectionProjection hP J) n).restrict fun z hz => by
      rw [mem_degreePart_univ] at hz
      refine mem_degreePart.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [← degPull_comp, sectionProjection_comp_resetOn ⟨i, hi⟩, degPull_comp, hz ⟨i, hi⟩,
          map_zero]
      · rw [← degPull_comp, sectionProjection_comp_resetOn_of_notMem hi])
    (LinearMap.ext fun z => Subtype.ext ((degPull_comp R _ _ n z.1).symm.trans (by
      rw [sectionProjection_comp_sectionInclusion, degPull_id]; rfl)))
    (LinearMap.ext fun z => Subtype.ext ((degPull_comp R _ _ n z.1).symm.trans (by
      rw [sectionInclusion_comp_sectionProjection]
      exact degPull_resetOn_of_mem R z.2 (Finset.disjoint_left.mpr fun i hi =>
        Finset.mem_compl.mp hi))))

theorem degreePartEquiv_apply [Fintype ι] (hP : ResetClosed a P) (J : Finset ι) (n : ℕ)
    (z : degreePart R hP J n) :
    (degreePartEquiv R hP J n z).1 = degPull R (sectionInclusion a P J) n z.1 := rfl

end Section

/-! ### Sections of moment-angle complexes -/

section DiskSphere

variable {E : Type} [NormedAddCommGroup E] {e : E} (he : ‖e‖ = 1)
  (K : PreAbstractSimplicialComplex ι)

include he

/-- The spaces `(D, S)^K` are closed under replacing coordinates by a unit vector. -/
theorem resetClosed_diskSphereProduct :
    ResetClosed (fun _ => e) (diskSphereProduct K fun _ : ι => E) := by
  intro z hz i
  rw [mem_diskSphereProduct] at hz ⊢
  obtain ⟨h, σ, hσ, h'⟩ := hz
  refine ⟨fun j => ?_, σ, hσ, fun j hj => ?_⟩ <;> rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, he]
  · rw [Function.update_of_ne hne]; exact h j
  · rw [Function.update_self, he]
  · rw [Function.update_of_ne hne]; exact h' j hj

/-- **The sections of `(D, S)^K`** are the corresponding spaces of the full subcomplexes. -/
theorem coordinateSection_diskSphereProduct (J : Finset ι) :
    coordinateSection (fun _ => e) (diskSphereProduct K fun _ : ι => E) J =
      diskSphereProduct (fullSubcomplexOn K J) fun _ : J => E := by
  ext y
  change (fun i => if h : i ∈ J then y ⟨i, h⟩ else e) ∈
    (diskSphereProduct K fun _ : ι => E) ↔ _
  rw [mem_diskSphereProduct, mem_diskSphereProduct]
  constructor
  · rintro ⟨h, σ, hσ, h'⟩
    refine ⟨fun i => ?_, σ.subtype (· ∈ J), ?_, fun i hi => ?_⟩
    · have := h i.1
      rwa [dite_eq_left i.2] at this
    · rcases (σ.subtype (· ∈ J)).eq_empty_or_nonempty with h₀ | h₀
      · exact .inl h₀
      · refine .inr ((mem_augFaces_of_nonempty h₀.map).mp (augFaces_down σ hσ _ ?_))
        rw [Finset.subtype_map]
        exact Finset.filter_subset _ _
    · have := h' i.1 fun h => hi (Finset.mem_subtype.mpr h)
      rwa [dite_eq_left i.2] at this
  · rintro ⟨h, σ, hσ, h'⟩
    refine ⟨fun i => ?_, σ.map (Function.Embedding.subtype _), ?_, fun i hi => ?_⟩
    · by_cases hi : i ∈ J
      · rw [dite_eq_left hi]
        exact h ⟨i, hi⟩
      · rw [dite_eq_right hi, he]
    · rcases hσ with rfl | hσ
      · exact .inl (Finset.map_empty _)
      · exact .inr hσ
    · by_cases hJ : i ∈ J
      · rw [dite_eq_left hJ]
        exact h' ⟨i, hJ⟩ fun h => hi (Finset.mem_map.mpr ⟨_, h, rfl⟩)
      · rw [dite_eq_right hJ, he]

variable (R : Type) [CommRing R]

/-- The top part of `(D, S)^K` is the top part of the complement of the coordinate subspaces. -/
def degreePartComplementEquiv [Fintype ι] [NormedSpace ℝ E] (n : ℕ) :
    degreePart R (resetClosed_coordinateComplement (K := K) (E := fun _ => E) (a := fun _ => e)
      fun _ => norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) Finset.univ n ≃ₗ[R]
        degreePart R (resetClosed_diskSphereProduct he K) Finset.univ n :=
  degreePartCongr R (complementHomotopyEquiv K fun _ => E) (fun _ => rfl) Finset.univ n

omit he in
/-- The inclusion of the space of the full subcomplex on `J` into `(D, S)^K`: the other coordinates
are equal to `e`. -/
theorem extend_mem_diskSphereProduct (he : ‖e‖ = 1) {J : Finset ι} {y : J → E}
    (hy : y ∈ diskSphereProduct (fullSubcomplexOn K J) fun _ : J => E) :
    y ∈ coordinateSection (fun _ => e) (diskSphereProduct K fun _ : ι => E) J :=
  (coordinateSection_diskSphereProduct he K J).symm ▸ hy

/-- The inclusion of the space of the full subcomplex on `J` into `(D, S)^K`. -/
def fullSubcomplexInclusion (J : Finset ι) : C(diskSphereProduct (fullSubcomplexOn K J)
    fun _ : J => E, diskSphereProduct K fun _ : ι => E) :=
  (sectionInclusion (fun _ => e) _ J).comp
    (ContinuousMap.inclusion fun _ hy => extend_mem_diskSphereProduct K he hy)

/-- The part for `J` of `(D, S)^K` is the top part of the space of the full subcomplex on `J`. -/
def degreePartFullSubcomplexEquiv [Fintype ι] (J : Finset ι) (n : ℕ) :
    degreePart R (resetClosed_diskSphereProduct he K) J n ≃ₗ[R]
      degreePart R (resetClosed_diskSphereProduct he (fullSubcomplexOn K J)) Finset.univ n :=
  (degreePartEquiv R (resetClosed_diskSphereProduct he K) J n).trans
    (degreePartCongr R (Homeomorph.setCongr
      (coordinateSection_diskSphereProduct he K J).symm).toHomotopyEquiv
        (fun _ => rfl) Finset.univ n)

theorem degreePartFullSubcomplexEquiv_apply [Fintype ι] (J : Finset ι) (n : ℕ)
    (z : degreePart R (resetClosed_diskSphereProduct he K) J n) :
    (degreePartFullSubcomplexEquiv he K R J n z).1 =
      degPull R (fullSubcomplexInclusion he K J) n z.1 :=
  (degPull_comp R _ _ n z.1).symm

/-- The part for `J` of `(D, S)^K` is the top part of the complement of the coordinate subspaces for
the full subcomplex on `J`. -/
def degreePartDiskSphereEquiv [Fintype ι] [NormedSpace ℝ E] (J : Finset ι) (n : ℕ) :
    degreePart R (resetClosed_diskSphereProduct he K) J n ≃ₗ[R]
      degreePart R (resetClosed_coordinateComplement (K := fullSubcomplexOn K J) (E := fun _ => E)
        (a := fun _ => e) fun _ => norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
          Finset.univ n :=
  (degreePartFullSubcomplexEquiv he K R J n).trans (degreePartComplementEquiv he _ R n).symm

variable {K} {L : PreAbstractSimplicialComplex ι}

omit he [DecidableEq ι] in
/-- The full subcomplex on `J` is monotone in the complex. -/
theorem fullSubcomplexOn_mono (h : K ≤ L) (J : Finset ι) :
    fullSubcomplexOn K J ≤ fullSubcomplexOn L J := fun _ hσ => h hσ

/-- The isomorphisms for the parts are natural for subcomplexes. -/
theorem degreePartDiskSphereEquiv_restrictPart [Fintype ι] [NormedSpace ℝ E] (h : K ≤ L)
    (J : Finset ι) (n : ℕ) (z : degreePart R (resetClosed_diskSphereProduct he L) J n) :
    degreePartDiskSphereEquiv he K R J n (restrictPart R (resetClosed_diskSphereProduct he L)
      (resetClosed_diskSphereProduct he K) (diskSphereProduct_mono h) J n z) =
      restrictPart R
        (resetClosed_coordinateComplement fun _ => norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
        (resetClosed_coordinateComplement fun _ => norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
        (polyhedralProduct_mono (fullSubcomplexOn_mono h J) fun _ => subset_rfl) Finset.univ n
          (degreePartDiskSphereEquiv he L R J n z) := by
  obtain ⟨w, hw⟩ := (degreePartComplementEquiv he (fullSubcomplexOn L J) R n).surjective
    (degreePartFullSubcomplexEquiv he L R J n z)
  have hw' : degreePartDiskSphereEquiv he L R J n z = w :=
    (LinearEquiv.symm_apply_eq _).mpr hw.symm
  rw [hw']
  refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
  have h₁ : degPull R (ContinuousMap.inclusion diskSphereProduct_subset) n w.1 =
      degPull R (fullSubcomplexInclusion he L J) n z.1 :=
    (congrArg Subtype.val hw).trans (degreePartFullSubcomplexEquiv_apply he L R J n z)
  refine (degreePartFullSubcomplexEquiv_apply he K R J n _).trans ?_
  change degPull R (fullSubcomplexInclusion he K J) n (degPull R (ContinuousMap.inclusion _) n z.1)
    = degPull R (ContinuousMap.inclusion diskSphereProduct_subset) n
      (degPull R (ContinuousMap.inclusion _) n w.1)
  have h₂ := congrArg (degPull R (ContinuousMap.inclusion
    (diskSphereProduct_mono (E := fun _ : J => E) (fullSubcomplexOn_mono h J))) n) h₁
  rw [← degPull_comp, ← degPull_comp] at h₂ ⊢
  exact h₂.symm

end DiskSphere

/-! ### The parts for moment-angle complexes -/

variable (K : PreAbstractSimplicialComplex ι) (R : Type) [CommRing R]

/-- The part for the set of all coordinates of the complement of the complex coordinate subspaces,
in the degree `n = j + |ι|`. -/
def complexTopEquivOfEq [Fintype ι] {n j : ℕ} (h : n = j + Fintype.card ι) :
    degreePart R (resetClosed_coordinateComplement (K := K) (E := fun _ => ℂ) (a := fun _ => 1)
      fun _ => one_ne_zero) Finset.univ n ≃ₗ[R] AugmentedCohomology K R j := by
  subst h
  exact complexTopEquiv K R j

/-- **The part of the cohomology of the moment-angle complex for a set `J` of vertices**, over an
arbitrary commutative ring: in degree `j + |J|` it is the reduced cohomology of the polyhedron of
the full subcomplex `K_J` in degree `j - 1`. -/
def momentAnglePartEquiv [Fintype ι] (J : Finset ι) (j : ℕ) :
    degreePart R (resetClosed_momentAngleComplex K) J (j + J.card) ≃ₗ[R]
      AugmentedCohomology (fullSubcomplexOn K J) R j :=
  (degreePartDiskSphereEquiv (E := ℂ) norm_one K R J (j + J.card)).trans
    (complexTopEquivOfEq _ R (by rw [Fintype.card_coe]))

variable {K} in
/-- **The isomorphisms are natural for subcomplexes**: the restriction from `Z_L` to `Z_K` is, on
the part for `J`, the restriction from the polyhedron of `L_J` to the polyhedron of `K_J`. -/
theorem momentAnglePartEquiv_restrictPart [Fintype ι] {L : PreAbstractSimplicialComplex ι}
    (h : K ≤ L) (J : Finset ι) (j : ℕ)
    (z : degreePart R (resetClosed_momentAngleComplex L) J (j + J.card)) :
    momentAnglePartEquiv K R J j (restrictPart R (resetClosed_momentAngleComplex L)
      (resetClosed_momentAngleComplex K) (diskSphereProduct_mono h) J _ z) =
      augmentedMap R (fullSubcomplexOn_mono h J) j (momentAnglePartEquiv L R J j z) := by
  have key {n : ℕ} (hn : n = j + Fintype.card J) (w : degreePart R
      (resetClosed_coordinateComplement (K := fullSubcomplexOn L J) (E := fun _ => ℂ)
        (a := fun _ => 1) fun _ => one_ne_zero) Finset.univ n) :
      augmentedMap R (fullSubcomplexOn_mono h J) j (complexTopEquivOfEq _ R hn w) =
        complexTopEquivOfEq (fullSubcomplexOn K J) R hn (restrictPart R
          (resetClosed_coordinateComplement fun _ => one_ne_zero)
            (resetClosed_coordinateComplement fun _ => one_ne_zero)
              (polyhedralProduct_mono (fullSubcomplexOn_mono h J) fun _ => subset_rfl)
                Finset.univ _ w) := by
    subst hn
    exact augmentedMap_complexTopEquiv R _ j w
  exact (congrArg (complexTopEquivOfEq _ R (by rw [Fintype.card_coe]))
    (degreePartDiskSphereEquiv_restrictPart (E := ℂ) norm_one R h J _ z)).trans (key _ _).symm

/-- The part for `J` vanishes in the degrees below `|J|`. -/
theorem degreePart_momentAngleComplex_eq_bot [Fintype ι] (J : Finset ι) {n : ℕ} (hn : n < J.card) :
    degreePart R (resetClosed_momentAngleComplex K) J n = ⊥ := by
  have f := degreePartDiskSphereEquiv (E := ℂ) norm_one K R J n
  have h := degreePart_complex_eq_bot (K := fullSubcomplexOn K J) R (n := n)
    (by rwa [Fintype.card_coe])
  rw [h] at f
  exact Submodule.subsingleton_iff_eq_bot.mp f.toEquiv.subsingleton

/-- The real moment-angle complex is closed under replacing coordinates by `1`. -/
theorem resetClosed_realMomentAngleComplex :
    ResetClosed (fun _ => 1) (realMomentAngleComplex K) :=
  resetClosed_diskSphereProduct norm_one K

/-- **The part of the cohomology of the real moment-angle complex for a set `J` of vertices**, over
an arbitrary commutative ring: in degree `j` it is the reduced cohomology of the polyhedron of the
full subcomplex `K_J` in degree `j - 1`. -/
def realMomentAnglePartEquiv [Fintype ι] (J : Finset ι) (j : ℕ) :
    degreePart R (resetClosed_realMomentAngleComplex K) J j ≃ₗ[R]
      AugmentedCohomology (fullSubcomplexOn K J) R j :=
  (degreePartDiskSphereEquiv (E := ℝ) norm_one K R J j).trans (realTopEquiv _ R j)

variable {K} in
/-- The isomorphisms for the real moment-angle complexes are natural for subcomplexes. -/
theorem realMomentAnglePartEquiv_restrictPart [Fintype ι] {L : PreAbstractSimplicialComplex ι}
    (h : K ≤ L) (J : Finset ι) (j : ℕ)
    (z : degreePart R (resetClosed_realMomentAngleComplex L) J j) :
    realMomentAnglePartEquiv K R J j (restrictPart R (resetClosed_realMomentAngleComplex L)
      (resetClosed_realMomentAngleComplex K) (diskSphereProduct_mono h) J _ z) =
      augmentedMap R (fullSubcomplexOn_mono h J) j (realMomentAnglePartEquiv L R J j z) :=
  (congrArg (realTopEquiv _ R j)
    (degreePartDiskSphereEquiv_restrictPart (E := ℝ) norm_one R h J _ z)).trans
      (augmentedMap_signTopEquiv (X := fun _ : J => ℝ) (l := fun _ => .id ℝ ℝ) (a := fun _ => 1)
        (fun _ => rfl) R (fullSubcomplexOn_mono h J) j _).symm

/-! ### The splittings -/

variable [Fintype ι]

/-- The decomposition of the cohomology of the moment-angle complex in degree `n` into the parts for
the sets `J` with at most `n` elements. -/
theorem isInternal_degreePart_momentAngleComplex (n : ℕ) :
    DirectSum.IsInternal fun J : {J : Finset ι // J.card ≤ n} =>
      degreePart R (resetClosed_momentAngleComplex K) J.1 n := by
  have h := isInternal_degreePart R (resetClosed_momentAngleComplex K) n
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp Subtype.val_injective, eq_top_iff.mpr (h.2 ▸ iSup_le fun J => ?_)⟩
  rcases le_or_gt J.card n with hJ | hJ
  · exact le_iSup (fun J : {J : Finset ι // J.card ≤ n} =>
      degreePart R (resetClosed_momentAngleComplex K) J.1 n) ⟨J, hJ⟩
  · rw [degreePart_momentAngleComplex_eq_bot K R J hJ]
    exact bot_le

/-- **The additive splitting for the moment-angle complex over every commutative ring**:
`Hⁿ(Z_K; R)` is the direct sum over the sets `J` with `|J| ≤ n` of the reduced cohomology groups of
the polyhedra of the full subcomplexes `K_J` in degree `n - |J| - 1`. -/
theorem nonempty_momentAngleComplex_splitting (n : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (momentAngleComplex K)) n ≃ₗ[R]
      DirectSum {J : Finset ι // J.card ≤ n} fun J =>
        AugmentedCohomology (fullSubcomplexOn K J.1) R (n - J.1.card)) := by
  have h (J : {J : Finset ι // J.card ≤ n}) :
      Nonempty (degreePart R (resetClosed_momentAngleComplex K) J.1 n ≃ₗ[R]
        AugmentedCohomology (fullSubcomplexOn K J.1) R (n - J.1.card)) := by
    have := Nonempty.intro (momentAnglePartEquiv K R J.1 (n - J.1.card))
    rwa [Nat.sub_add_cancel J.2] at this
  exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    (isInternal_degreePart_momentAngleComplex K R n)).symm.trans
    (DFinsupp.mapRange.linearEquiv fun J => (h J).some)⟩

/-- **The additive splitting for the real moment-angle complex over every commutative ring**: `Hⁿ`
is the direct sum over all sets `J` of vertices of the reduced cohomology groups of the polyhedra of
the full subcomplexes `K_J` in degree `n - 1`. -/
theorem nonempty_realMomentAngleComplex_splitting (n : ℕ) :
    Nonempty (CohomologyGroup R (TopCat.of (realMomentAngleComplex K)) n ≃ₗ[R]
      DirectSum (Finset ι) fun J => AugmentedCohomology (fullSubcomplexOn K J) R n) :=
  ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_degreePart R
    (resetClosed_realMomentAngleComplex K) n)).symm.trans (DFinsupp.mapRange.linearEquiv fun J =>
      realMomentAnglePartEquiv K R J n)⟩

end TopComb.MomentAngleRing
