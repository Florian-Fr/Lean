module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.Examples.SubspaceArrangement

/-!
# The matroid of a hyperplane arrangement

Let `H i`, `i ∈ ι`, be finitely many linear hyperplanes of a vector space `V`. A set of indices is
independent if the linear forms that define the hyperplanes are linearly independent.

* `TopComb.linearMatroid`: the matroid of a finite family of vectors.
* `TopComb.hyperplaneMatroid`: **the matroid of a hyperplane arrangement.** The closure of `I`
  consists of the indices of the hyperplanes that contain `⋂ i ∈ I, H i`
  (`TopComb.mem_closure_hyperplaneMatroid_iff`), so it does not depend on the choice of the linear
  forms.
* `TopComb.flatsOrderIsoIntersectionLattice`: the closed sets of this matroid correspond to the
  elements of the intersection lattice.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 9.4, p. 148.
-/

@[expose] public section

open Set Module

namespace TopComb

section Linear

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Finite ι] (f : ι → W)

/-- **The matroid of a finite family of vectors**: a set of indices is independent if the family of
the vectors with these indices is linearly independent. -/
noncomputable def linearMatroid : Matroid ι :=
  (IndepMatroid.ofFinite finite_univ (fun I => LinearIndepOn k f I) (linearIndepOn_empty k f)
    (fun _ _ h h' => h.mono h') (fun I J hI hJ hIJ => by
      by_contra! hcon
      have hJs : ∀ j ∈ J, f j ∈ Submodule.span k (f '' I) := fun j hj => by
        by_contra hn
        have hjI : j ∉ I := fun h => hn (Submodule.subset_span (mem_image_of_mem f h))
        exact hcon j hj hjI (hI.insert hn)
      have hIf := toFinite I
      have := Fintype.ofFinite I
      have := Fintype.ofFinite J
      have : Module.Finite k (Submodule.span k (f '' I)) :=
        FiniteDimensional.span_of_finite k (hIf.image f)
      have h₁ : Submodule.span k (f '' J) ≤ Submodule.span k (f '' I) :=
        Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hJs j hj)
      have h₂ := Submodule.finrank_mono h₁
      rw [image_eq_range, image_eq_range, finrank_span_eq_card (b := fun x : I => f x) hI,
        finrank_span_eq_card (b := fun x : J => f x) hJ, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card] at h₂
      exact absurd hIJ (not_lt.2 h₂)) fun _ _ => subset_univ _).matroid

variable {f}

/-- The ground set of the matroid of a family of vectors is the set of all indices. -/
@[simp] theorem linearMatroid_ground : (linearMatroid (k := k) f).E = univ := rfl

/-- The independent sets of the matroid of a family of vectors are the sets of indices of linearly
independent subfamilies. -/
@[simp] theorem linearMatroid_indep_iff {I : Set ι} :
    (linearMatroid (k := k) f).Indep I ↔ LinearIndepOn k f I := Iff.rfl

/-- The closure of a set in the matroid of a family of vectors is given by the linear span. -/
theorem mem_closure_linearMatroid_iff {X : Set ι} {j : ι} :
    j ∈ (linearMatroid (k := k) f).closure X ↔ f j ∈ Submodule.span k (f '' X) := by
  have key : ∀ {I : Set ι}, LinearIndepOn k f I →
      ∀ j, (j ∈ (linearMatroid (k := k) f).closure I ↔ f j ∈ Submodule.span k (f '' I)) := by
    intro I hI j
    rw [Matroid.Indep.mem_closure_iff' (M := linearMatroid (k := k) f) hI]
    by_cases hj : j ∈ I
    · simpa [hj] using Submodule.subset_span (mem_image_of_mem f hj)
    · simp [linearIndepOn_insert hj, hI, hj]
  obtain ⟨I, hI⟩ := (linearMatroid (k := k) f).exists_isBasis X
  rw [← hI.closure_eq_closure, key hI.indep]
  have : Submodule.span k (f '' I) = Submodule.span k (f '' X) := by
    refine le_antisymm (Submodule.span_mono (image_mono hI.subset)) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (key hI.indep x).1 (hI.subset_closure hx)
  rw [this]

end Linear

section Hyperplanes

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] {H : ι → Submodule k V}

/-- Every linear hyperplane is the kernel of a linear form. -/
theorem exists_ker_eq_of_isCoatom {K : Submodule k V} (hK : IsCoatom K) :
    ∃ f : V →ₗ[k] k, LinearMap.ker f = K := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra! h
    exact hK.1 (eq_top_iff.2 fun x _ => h x)
  obtain ⟨f, hf, hfx⟩ := Submodule.exists_le_ker_of_notMem hx
  refine ⟨f, ((hK.le_iff.1 hfx).resolve_left fun h => ?_)⟩
  exact hf (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top))

variable (hH : ∀ i, IsCoatom (H i))

/-- A linear form that defines a hyperplane of the family. -/
noncomputable def hyperplaneForm (i : ι) : V →ₗ[k] k := (exists_ker_eq_of_isCoatom (hH i)).choose

/-- The kernel of the chosen linear form is the hyperplane. -/
@[simp] theorem ker_hyperplaneForm (i : ι) : LinearMap.ker (hyperplaneForm hH i) = H i :=
  (exists_ker_eq_of_isCoatom (hH i)).choose_spec

variable [Finite ι]

/-- **The matroid of a hyperplane arrangement**: a set of hyperplanes is independent if the linear
forms that define them are linearly independent. -/
noncomputable def hyperplaneMatroid : Matroid ι := linearMatroid (k := k) (hyperplaneForm hH)

/-- The closure of a set of hyperplanes consists of the hyperplanes that contain its
intersection. -/
theorem mem_closure_hyperplaneMatroid_iff {I : Set ι} {j : ι} :
    j ∈ (hyperplaneMatroid hH).closure I ↔ ⨅ i ∈ I, H i ≤ H j := by
  rw [hyperplaneMatroid, mem_closure_linearMatroid_iff]
  constructor
  · intro h x hx
    rw [← ker_hyperplaneForm hH j, LinearMap.mem_ker]
    generalize hyperplaneForm hH j = g at h
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, hi, rfl⟩ := hf
      have : x ∈ H i := iInf₂_le (f := fun i _ => H i) i hi hx
      rwa [← ker_hyperplaneForm hH i, LinearMap.mem_ker] at this
    | zero => rfl
    | add f g _ _ hf hg => rw [LinearMap.add_apply, hf, hg, add_zero]
    | smul c f _ hf => rw [LinearMap.smul_apply, hf, smul_zero]
  · intro h
    rw [image_eq_range]
    refine mem_span_of_iInf_ker_le_ker (le_trans (fun x hx => ?_) (h.trans_eq
      (ker_hyperplaneForm hH j).symm))
    simp only [Submodule.mem_iInf, ker_hyperplaneForm] at hx ⊢
    exact fun i hi => hx ⟨i, hi⟩

/-- **The closed sets of the matroid of a hyperplane arrangement correspond to the elements of the
intersection lattice.** A closed set of hyperplanes corresponds to its intersection. -/
noncomputable def flatsOrderIsoIntersectionLattice :
    {F : Set ι // (hyperplaneMatroid hH).IsFlat F} ≃o IntersectionLattice H :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun F => IntersectionLattice.mk (⨅ i ∈ F.1, H i) ⟨F.1, rfl⟩)
      fun F G => by
        refine ⟨fun h j hj => ?_, fun h => IntersectionLattice.le_iff.2
          (le_iInf₂ fun i hi => iInf₂_le (f := fun i _ => H i) i (h hi))⟩
        rw [← G.2.closure, mem_closure_hyperplaneMatroid_iff]
        exact (IntersectionLattice.le_iff.1 h).trans (iInf₂_le j hj))
    fun x => by
      obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
      refine ⟨⟨(hyperplaneMatroid hH).closure I, (hyperplaneMatroid hH).isFlat_closure I⟩,
        IntersectionLattice.toSubmodule_injective (le_antisymm ?_ ?_)⟩
      · refine le_trans ?_ hI.le
        exact le_iInf₂ fun i hi => iInf₂_le i
          ((hyperplaneMatroid hH).subset_closure I (subset_univ _) hi)
      · exact hI.ge.trans (le_iInf₂ fun j hj => (mem_closure_hyperplaneMatroid_iff hH).1 hj)

/-- A flat corresponds to the intersection of its hyperplanes. -/
@[simp] theorem toSubmodule_flatsOrderIsoIntersectionLattice
    (F : {F : Set ι // (hyperplaneMatroid hH).IsFlat F}) :
    (flatsOrderIsoIntersectionLattice hH F).toSubmodule = ⨅ i ∈ F.1, H i := rfl

end Hyperplanes

end TopComb
