module

public import TopComb.MomentAngleRing.AdditiveSplitting
public import TopComb.MomentAngleRing.CrossProducts
public import TopComb.PolyhedralProducts.CohomologySplitting

/-!
# The multiplication in the cohomology of moment-angle complexes

Let `K` be a simplicial complex on a finite set `ι` and let `I` and `J` be disjoint sets of
vertices. The cohomology ring of the moment-angle complex `Z_K` is the direct sum of its parts for
the sets of vertices, and the parts are the reduced cohomology groups of the polyhedra of the full
subcomplexes. The product of the parts for `I` and `J` lies in the part for `I ∪ J`, and it is
described by the inclusion of `K_{I ∪ J}` into the join `K_I * K_J`: products are restrictions of
classes of the join, and over a field every restriction of a class of the join is a sum of products.
Together with the vanishing of the products for sets `I`, `J` that are not disjoint this determines
which parts have nonzero products.

The join is taken in the form `partialJoin K I J`, the complex on `ι` of all sets that meet `I` and
`J` in faces of `K`. Its full subcomplex on `I ∪ J` is the join of `K_I` and `K_J`
(`TopComb.MomentAngleRing.mem_fullSubcomplexOn_partialJoin_iff`).

## Main definitions and statements

* `TopComb.MomentAngleRing.partialJoin K I J`: the join.
* `TopComb.MomentAngleRing.mul_mem_map_partialJoin`: products are restrictions of classes of the
  moment-angle complex of the join, for coefficients in any commutative ring.
* `TopComb.MomentAngleRing.mul_eq_zero_of_augmentedMap_eq_zero`: the products of the parts vanish
  if the maps from the reduced cohomology of `K_I * K_J` to that of `K_{I ∪ J}` vanish.
* `TopComb.MomentAngleRing.cohomologyPart_mul_eq_map`: over a field the product of the parts is the
  image of the restriction map.
* `TopComb.MomentAngleRing.cohomologyPart_mul_eq_bot_iff`: over a field the products vanish if and
  only if the maps in reduced cohomology vanish.

## References

* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial
  subdivisions*, 2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι]

/-! ### The join -/

/-- **The join of the full subcomplexes on `I` and `J`**, as a complex on `ι`: the nonempty sets
that meet `I` and `J` in faces of `K` or in the empty set. The vertices outside `I ∪ J` are not
restricted. -/
def partialJoin (K : PreAbstractSimplicialComplex ι) (I J : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ σ ∩ I ∈ augFaces K ∧ σ ∩ J ∈ augFaces K}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ,
    augFaces_down _ hσ.2.1 _ (Finset.inter_subset_inter_right hτσ),
    augFaces_down _ hσ.2.2 _ (Finset.inter_subset_inter_right hτσ)⟩⟩

variable {K : PreAbstractSimplicialComplex ι} {I J : Finset ι}

theorem mem_partialJoin {σ : Finset ι} : σ ∈ partialJoin K I J ↔
    σ.Nonempty ∧ σ ∩ I ∈ augFaces K ∧ σ ∩ J ∈ augFaces K := Iff.rfl

theorem mem_augFaces_partialJoin {σ : Finset ι} : σ ∈ augFaces (partialJoin K I J) ↔
    σ ∩ I ∈ augFaces K ∧ σ ∩ J ∈ augFaces K := by
  constructor
  · rintro (rfl | h)
    · rw [Finset.empty_inter, Finset.empty_inter]
      exact ⟨.inl rfl, .inl rfl⟩
    · exact h.2
  · intro h
    rcases σ.eq_empty_or_nonempty with h' | h'
    exacts [.inl h', .inr ⟨h', h⟩]

theorem le_partialJoin (K : PreAbstractSimplicialComplex ι) (I J : Finset ι) :
    K ≤ partialJoin K I J := fun σ hσ =>
  ⟨(K.isRelLowerSet_faces hσ).1, augFaces_down σ (.inr hσ) _ Finset.inter_subset_left,
    augFaces_down σ (.inr hσ) _ Finset.inter_subset_left⟩

/-- The full subcomplex of `partialJoin K I J` on `I ∪ J` is the join of `K_I` and `K_J`: a set is a
face if and only if it is nonempty and its intersections with `I` and `J` are faces or empty. -/
theorem mem_fullSubcomplexOn_partialJoin_iff {σ : Finset ↥(I ∪ J)} :
    σ ∈ fullSubcomplexOn (partialJoin K I J) (I ∪ J) ↔ σ.Nonempty ∧
      (σ.map (Function.Embedding.subtype _) ∩ I ∈ augFaces K ∧
        σ.map (Function.Embedding.subtype _) ∩ J ∈ augFaces K) :=
  Iff.trans Iff.rfl (and_congr_left' Finset.map_nonempty)

/-! ### Sections of the space of the join -/

section DiskSphere

variable [Fintype ι] {E : Type} [NormedAddCommGroup E] {e : E} (he : ‖e‖ = 1)

include he

theorem piecewise_mem_of_partialJoin_left {x : ι → E}
    (hx : x ∈ diskSphereProduct (partialJoin K I J) fun _ : ι => E) :
    Iᶜ.piecewise (fun _ => e) x ∈ diskSphereProduct K fun _ : ι => E := by
  obtain ⟨h, σ, hσ, h'⟩ := mem_diskSphereProduct.mp hx
  refine mem_diskSphereProduct.mpr ⟨fun i => ?_, σ ∩ I, (mem_augFaces_partialJoin.mp hσ).1,
    fun i hi => ?_⟩
  · by_cases hI : i ∈ I
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_compl.mpr hI)]
      exact h i
    · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hI), he]
  · by_cases hI : i ∈ I
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_compl.mpr hI)]
      exact h' i fun h => hi (Finset.mem_inter.mpr ⟨h, hI⟩)
    · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hI), he]

theorem piecewise_mem_of_partialJoin_right {x : ι → E}
    (hx : x ∈ diskSphereProduct (partialJoin K I J) fun _ : ι => E) :
    Jᶜ.piecewise (fun _ => e) x ∈ diskSphereProduct K fun _ : ι => E := by
  refine piecewise_mem_of_partialJoin_left he (K := K) (J := I) ?_
  obtain ⟨h, σ, hσ, h'⟩ := mem_diskSphereProduct.mp hx
  exact mem_diskSphereProduct.mpr ⟨h, σ, mem_augFaces_partialJoin.mpr
    (mem_augFaces_partialJoin.mp hσ).symm, h'⟩

omit he in
/-- Points of the spaces of `K_I` and `K_J` can be glued to points of the space of the join. -/
theorem piecewise_mem_partialJoin (he : ‖e‖ = 1) (hIJ : Disjoint I J) (x : ι → E)
    (hI : Iᶜ.piecewise (fun _ => e) x ∈ diskSphereProduct (partialJoin K I J) fun _ : ι => E)
    (hJ : Jᶜ.piecewise (fun _ => e) x ∈ diskSphereProduct (partialJoin K I J) fun _ : ι => E) :
    (I ∪ J)ᶜ.piecewise (fun _ => e) x ∈ diskSphereProduct (partialJoin K I J) fun _ : ι => E := by
  obtain ⟨h₁, σ, hσ, h₁'⟩ := mem_diskSphereProduct.mp hI
  obtain ⟨h₂, τ, hτ, h₂'⟩ := mem_diskSphereProduct.mp hJ
  have hd (i : ι) (h : i ∈ I) : i ∉ J := Finset.disjoint_left.mp hIJ h
  have e₁ : (σ ∩ I ∪ τ ∩ J) ∩ I = σ ∩ I := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    have := hd i
    tauto
  have e₂ : (σ ∩ I ∪ τ ∩ J) ∩ J = τ ∩ J := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    have := hd i
    tauto
  refine mem_diskSphereProduct.mpr ⟨fun i => ?_, σ ∩ I ∪ τ ∩ J, mem_augFaces_partialJoin.mpr
    ⟨by rw [e₁]; exact (mem_augFaces_partialJoin.mp hσ).1,
      by rw [e₂]; exact (mem_augFaces_partialJoin.mp hτ).2⟩,
      fun i hi => ?_⟩
  · have h₁ := h₁ i
    have h₂ := h₂ i
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;>
      simp only [Finset.piecewise, Finset.mem_compl, Finset.mem_union, hI, hJ, not_true,
        not_false_eq_true, or_true, true_or, or_self, ite_true, ite_false] at h₁ h₂ ⊢ <;> assumption
  · have h₁ := h₁' i
    have h₂ := h₂' i
    simp only [Finset.mem_inter, Finset.mem_union] at hi
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;>
      simp only [Finset.piecewise, Finset.mem_compl, Finset.mem_union, hI, hJ, not_true,
        not_false_eq_true, or_true, or_self, ite_true, ite_false, and_true,
          and_false, or_false, false_or] at h₁ h₂ hi ⊢
    · exact h₁ fun h => hi (.inl h)
    · exact h₁ hi
    · exact h₂ hi
    · exact he

end DiskSphere

/-! ### Products -/

variable [Fintype ι] {R : Type} [CommRing R]

/-- **Products are restrictions of classes of the join**: the product of classes
of the parts for `I` and `J` of the cohomology ring of `Z_K` is the restriction of a class of the
part for `I ∪ J` of the moment-angle complex of the join of `K_I` and `K_J`. The coefficients are
any commutative ring. -/
theorem mul_mem_map_partialJoin
    {y z : CohomologyRing R (TopCat.of (momentAngleComplex K))}
    (hy : y ∈ cohomologyPart R (resetClosed_momentAngleComplex K) I)
    (hz : z ∈ cohomologyPart R (resetClosed_momentAngleComplex K) J) :
    y * z ∈ (cohomologyPart R (resetClosed_momentAngleComplex (partialJoin K I J)) (I ∪ J)).map
      (ringPull R (ContinuousMap.inclusion
        (diskSphereProduct_mono (le_partialJoin K I J)))).toLinearMap :=
  mul_mem_map_cohomologyPart _
    (fun _ hx => piecewise_mem_of_partialJoin_left (E := ℂ) norm_one hx)
      (fun _ hx => piecewise_mem_of_partialJoin_right (E := ℂ) norm_one hx) hy hz

/-- The restriction of the part for `J` to a subcomplex vanishes if and only if the restrictions in
the reduced cohomology of the full subcomplexes on `J` vanish. -/
theorem map_cohomologyPart_eq_bot_iff {L : PreAbstractSimplicialComplex ι} (h : K ≤ L)
    (J : Finset ι) : (cohomologyPart R (resetClosed_momentAngleComplex L) J).map
      (ringPull R (ContinuousMap.inclusion (diskSphereProduct_mono h))).toLinearMap = ⊥ ↔
        ∀ j, augmentedMap R (fullSubcomplexOn_mono h J) j = 0 := by
  have hof (n : ℕ) : Function.Injective
      (cohomologyOf (K := R) (X := TopCat.of (momentAngleComplex K)) n) := DirectSum.of_injective n
  constructor
  · intro h₀ j
    refine LinearMap.ext fun w => ?_
    obtain ⟨z, rfl⟩ := (momentAnglePartEquiv L R J j).surjective w
    rw [← momentAnglePartEquiv_restrictPart R h, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff]
    refine Subtype.ext (hof (j + J.card) ?_)
    have h₁ : ringPull R (ContinuousMap.inclusion (diskSphereProduct_mono h))
        (cohomologyOf (j + J.card) z.1) = 0 := (Submodule.mem_bot R).mp (h₀ ▸
          Submodule.mem_map_of_mem (cohomologyOf_mem_cohomologyPart.mpr z.2))
    rw [ringPull_cohomologyOf] at h₁
    exact h₁.trans (map_zero _).symm
  · intro h₀
    rw [eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    refine (Submodule.mem_bot R).mpr (DFinsupp.ext fun n => ?_)
    refine (cohomologyRingMap_apply (TopCat.ofHom (ContinuousMap.inclusion
      (diskSphereProduct_mono h))) w n).trans ?_
    have hn : w n ∈ degreePart R (resetClosed_momentAngleComplex L) J n :=
      cohomologyOf_mem_cohomologyPart.mp (mem_cohomologyPart_iff_forall_degree.mp hw n)
    rcases lt_or_ge n J.card with hlt | hge
    · rw [degreePart_momentAngleComplex_eq_bot L R J hlt, Submodule.mem_bot] at hn
      rw [hn]
      exact map_zero _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hge
      have h₁ := momentAnglePartEquiv_restrictPart R h J j ⟨w (j + J.card), hn⟩
      rw [h₀ j, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff] at h₁
      exact congrArg Subtype.val h₁

/-- **Vanishing of products.** If the restrictions from the reduced cohomology of the join
`K_I * K_J` to the one of `K_{I ∪ J}` are zero, then the products of classes of the parts for
`I` and `J` are zero. The coefficients are any commutative ring. -/
theorem mul_eq_zero_of_augmentedMap_eq_zero
    (h : ∀ j, augmentedMap R (fullSubcomplexOn_mono (le_partialJoin K I J) (I ∪ J)) j = 0)
    {y z : CohomologyRing R (TopCat.of (momentAngleComplex K))}
    (hy : y ∈ cohomologyPart R (resetClosed_momentAngleComplex K) I)
    (hz : z ∈ cohomologyPart R (resetClosed_momentAngleComplex K) J) : y * z = 0 := by
  have h₁ := mul_mem_map_partialJoin hy hz
  rwa [(map_cohomologyPart_eq_bot_iff (le_partialJoin K I J) _).mpr h, Submodule.mem_bot] at h₁

/-! ### Coefficients in a field -/

section Field

variable (F : Type) [Field F]

omit [Fintype ι] in
theorem finite_cohomologyGroup_coordinateSection (K : PreAbstractSimplicialComplex ι)
    (J : Finset ι) (p : ℕ) : Module.Finite F (CohomologyGroup F (TopCat.of
      (coordinateSection (fun _ => (1 : ℂ)) (momentAngleComplex K) J)) p) := by
  have h := finite_cohomologyGroup_diskSphereProduct (fullSubcomplexOn K J) (fun _ => ℂ) F p
  exact Module.Finite.equiv (degPullEquiv F (Homeomorph.setCongr
    (coordinateSection_diskSphereProduct (E := ℂ) norm_one K J)).toHomotopyEquiv p)

/-- In the cohomology ring of the moment-angle complex of the join, the part for `I ∪ J` is the
product of the parts for `I` and `J`. The coefficients are a field. -/
theorem cohomologyPart_mul_of_partialJoin (K : PreAbstractSimplicialComplex ι)
    (hIJ : Disjoint I J) :
    cohomologyPart F (resetClosed_momentAngleComplex (partialJoin K I J)) I *
      cohomologyPart F (resetClosed_momentAngleComplex (partialJoin K I J)) J =
        cohomologyPart F (resetClosed_momentAngleComplex (partialJoin K I J)) (I ∪ J) :=
  cohomologyPart_mul_cohomologyPart hIJ (piecewise_mem_partialJoin (E := ℂ) norm_one hIJ)
    (finite_cohomologyGroup_coordinateSection F _ J)

/-- **The multiplication for disjoint sets.** Over a field, the product of the parts for `I` and `J`
of the cohomology ring of `Z_K` is the image of the part for `I ∪ J` of the moment-angle complex of
the join of `K_I` and `K_J` under the restriction to `Z_K`. -/
theorem cohomologyPart_mul_eq_map (K : PreAbstractSimplicialComplex ι) (hIJ : Disjoint I J) :
    cohomologyPart F (resetClosed_momentAngleComplex K) I *
      cohomologyPart F (resetClosed_momentAngleComplex K) J =
        (cohomologyPart F (resetClosed_momentAngleComplex (partialJoin K I J)) (I ∪ J)).map
          (ringPull F (ContinuousMap.inclusion
            (diskSphereProduct_mono (le_partialJoin K I J)))).toLinearMap := by
  refine le_antisymm (Submodule.mul_le.mpr fun _ hy _ hz => mul_mem_map_partialJoin hy hz) ?_
  rw [← cohomologyPart_mul_of_partialJoin F K hIJ, Submodule.map_le_iff_le_comap, Submodule.mul_le]
  intro y hy z hz
  refine Submodule.mem_comap.mpr ?_
  refine Eq.mpr (congrArg (· ∈ _) (map_mul (ringPull F _) y z)) (Submodule.mul_mem_mul ?_ ?_)
  · exact ringPull_mem_cohomologyPart _ (fun _ => rfl) hy
  · exact ringPull_mem_cohomologyPart _ (fun _ => rfl) hz

/-- **The criterion for nonzero products.** Over a field, all products of classes of the parts for
the disjoint sets `I` and `J` vanish if and only if the restrictions from the reduced cohomology of
the join `K_I * K_J` to the one of `K_{I ∪ J}` vanish in all degrees. -/
theorem cohomologyPart_mul_eq_bot_iff (K : PreAbstractSimplicialComplex ι) (hIJ : Disjoint I J) :
    cohomologyPart F (resetClosed_momentAngleComplex K) I *
      cohomologyPart F (resetClosed_momentAngleComplex K) J = ⊥ ↔
        ∀ j, augmentedMap F (fullSubcomplexOn_mono (le_partialJoin K I J) (I ∪ J)) j = 0 := by
  rw [cohomologyPart_mul_eq_map F K hIJ, map_cohomologyPart_eq_bot_iff (le_partialJoin K I J)]

variable {F} in
/-- If `K` contains the join of `K_I` and `K_J`, then the products of nonzero classes of the parts
for the disjoint sets `I` and `J` are nonzero. The coefficients are a field. -/
theorem mul_ne_zero_of_join (hIJ : Disjoint I J)
    (hK : ∀ σ ⊆ I, ∀ τ ⊆ J, σ ∈ augFaces K → τ ∈ augFaces K → σ ∪ τ ∈ augFaces K)
    {y z : CohomologyRing F (TopCat.of (momentAngleComplex K))}
    (hy : y ∈ cohomologyPart F (resetClosed_momentAngleComplex K) I)
    (hz : z ∈ cohomologyPart F (resetClosed_momentAngleComplex K) J) (hy₀ : y ≠ 0) (hz₀ : z ≠ 0) :
    y * z ≠ 0 := by
  refine mul_ne_zero_of_mem_cohomologyPart hIJ (fun x h₁ h₂ => ?_)
    (finite_cohomologyGroup_coordinateSection F K J) hy hz hy₀ hz₀
  have h := piecewise_mem_partialJoin (E := ℂ) norm_one hIJ x
    (diskSphereProduct_mono (le_partialJoin K I J) h₁)
      (diskSphereProduct_mono (le_partialJoin K I J) h₂)
  obtain ⟨h, σ, hσ, h'⟩ := mem_diskSphereProduct.mp h
  have hσ := mem_augFaces_partialJoin.mp hσ
  refine mem_diskSphereProduct.mpr ⟨h, σ ∩ I ∪ σ ∩ J, hK _ Finset.inter_subset_right _
    Finset.inter_subset_right hσ.1 hσ.2, fun i hi => ?_⟩
  by_cases hi' : i ∈ I ∪ J
  · refine h' i fun hiσ => hi ?_
    rw [← Finset.inter_union_distrib_left]
    exact Finset.mem_inter.mpr ⟨hiσ, hi'⟩
  · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hi')]
    exact norm_one

end Field

end TopComb.MomentAngleRing
