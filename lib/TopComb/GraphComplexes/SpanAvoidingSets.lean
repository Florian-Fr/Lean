module

public import TopComb.GraphComplexes.CriticalSets
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Families of vectors whose span does not contain a given vector

Let `v` be a finite family of vectors in a vector space and `a` another vector. The sets `S` of
indices such that `a` does not belong to the span of the vectors `v i`, `i ∈ S`, form a simplicial
complex `TopComb.spanAvoidingComplex K v a`.

* `TopComb.nonempty_homotopyEquiv_spanAvoidingComplex`: if `a ≠ 0` and `a` and the vectors `v i`
  span a space of dimension `d + 2`, then this complex is homotopy equivalent to a wedge of spheres
  of dimension `d`. The number of the spheres is the absolute value of `∑ (-1) ^ #S`, where `S` runs
  through the empty set and the faces.

The flats that are spanned by the sets `S` with `a ∉ span S` form a geometric semilattice, so this
is the homotopy type of geometric semilattices (M. L. Wachs and J. W. Walker) for matroids that are
given by vectors. The proof here is an acyclic matching. For an index `e` one considers the sets
without `e` and, with `K v_e` as a part of the span, the sets that contain `e`. In this way the
number of critical sets satisfies the recursion of deletion and contraction of Crapo's beta
invariant.

## References

* M. L. Wachs and J. W. Walker, *On geometric semilattices*, Order 2 (1986), 367–385.
* H. H. Crapo, *A higher invariant for matroids*, J. Combin. Theory 2 (1967), 406–417.
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math. 217
  (2000), 101–113.
-/

@[expose] public section

open PreAbstractSimplicialComplex Module Submodule
open scoped ContinuousMap Finset

namespace TopComb

universe u

variable {ι : Type u} (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The complex of the sets of vectors whose span does not contain `a`.** -/
def spanAvoidingComplex (v : ι → W) (a : W) : PreAbstractSimplicialComplex ι where
  faces := {S | S.Nonempty ∧ a ∉ span K (v '' S)}
  isRelLowerSet_faces := fun _ hS =>
    ⟨hS.1, fun _ hTS hT => ⟨hT, fun h => hS.2 (span_mono (Set.image_mono hTS) h)⟩⟩

variable {K}

theorem mem_spanAvoidingComplex {v : ι → W} {a : W} {S : Finset ι} :
    S ∈ spanAvoidingComplex K v a ↔ S.Nonempty ∧ a ∉ span K (v '' S) := Iff.rfl

/-- Subsets of `A` whose span together with a subspace `U` does not contain `a`. -/
def spanAvoidingSets (v : ι → W) (a : W) (A : Finset ι) (U : Submodule K W) : Set (Finset ι) :=
  {S | S ⊆ A ∧ a ∉ U ⊔ span K (v '' S)}

section

variable [DecidableEq ι] [FiniteDimensional K W] {v : ι → W} {a : W} {A : Finset ι} {e : ι}
  {U : Submodule K W}

omit [FiniteDimensional K W] in
theorem sup_span_image_insert (S : Finset ι) :
    U ⊔ span K (v '' (insert e S : Finset ι)) = (U ⊔ span K {v e}) ⊔ span K (v '' S) := by
  rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_assoc]

omit [FiniteDimensional K W] in
/-- If `v e` belongs to `U`, or to no space that is spanned by `U`, `a` and the other vectors, then
`e` can be added and removed. -/
theorem hasCriticalSets_spanAvoidingSets_of_toggle
    (h : v e ∈ U ∨ v e ∉ U ⊔ span K {a} ⊔ span K (v '' A)) :
    HasCriticalSets (spanAvoidingSets v a (insert e A) U) ∅ := by
  refine .of_toggle e fun S hS => ⟨⟨Finset.insert_subset (Finset.mem_insert_self _ _) hS.1, ?_⟩,
    (Finset.erase_subset _ _).trans hS.1, fun h' => hS.2 ?_⟩
  swap
  · have hle : (S.erase e : Set ι) ⊆ S := Finset.coe_subset.2 (Finset.erase_subset _ _)
    exact sup_le_sup (le_refl U) (span_mono (R := K) (Set.image_mono hle)) h'
  by_cases heS : e ∈ S
  · rw [Finset.insert_eq_of_mem heS]
    exact hS.2
  intro ha
  have hSA : S ⊆ A := fun x hx => (Finset.mem_insert.1 (hS.1 hx)).resolve_left
    fun h => heS (h ▸ hx)
  rw [sup_span_image_insert, sup_right_comm, Submodule.mem_sup] at ha
  obtain ⟨y, hy, z, hz, hyz⟩ := ha
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
  rcases h with h | h
  · refine hS.2 (hyz ▸ add_mem hy (smul_mem _ c (mem_sup_left h)))
  · by_cases hc : c = 0
    · rw [hc, zero_smul, add_zero] at hyz
      exact hS.2 (hyz ▸ hy)
    · refine h ?_
      have h1 : v e = c⁻¹ • (a - y) := by
        rw [← hyz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h1]
      refine smul_mem _ _ (sub_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self a))) ?_)
      have hle : (S : Set ι) ⊆ A := Finset.coe_subset.2 hSA
      exact sup_le_sup (le_sup_left (a := U)) (span_mono (R := K) (Set.image_mono hle)) hy

/-- **The acyclic matching.** All critical sets have the same number of elements. -/
theorem exists_hasCriticalSets_spanAvoidingSets (v : ι → W) (a : W) (A : Finset ι)
    (U : Submodule K W) :
    ∃ C : Finset (Finset ι), HasCriticalSets (spanAvoidingSets v a A U) (C : Set (Finset ι)) ∧
      ∀ σ ∈ C, σ ∈ spanAvoidingSets v a A U ∧
        finrank K U + #σ + 1 = finrank K ↥(U ⊔ span K {a} ⊔ span K (v '' A)) := by
  induction A using Finset.induction_on generalizing U with
  | empty =>
    by_cases ha : a ∈ U
    · refine ⟨∅, .of_subset fun S hS => (hS.2 (mem_sup_left ha)).elim, by simp⟩
    · refine ⟨{∅}, .of_subset fun S hS => by simpa using Finset.subset_empty.1 hS.1, ?_⟩
      intro σ hσ
      rw [Finset.mem_singleton.1 hσ]
      refine ⟨⟨subset_rfl, by simpa using ha⟩, ?_⟩
      rw [Finset.coe_empty, Set.image_empty, span_empty, sup_bot_eq, Finset.card_empty, add_zero]
      exact (finrank_sup_span_singleton ha).symm
  | insert e A heA ih =>
    by_cases h : v e ∈ U ∨ v e ∉ U ⊔ span K {a} ⊔ span K (v '' A)
    · exact ⟨∅, by simpa using hasCriticalSets_spanAvoidingSets_of_toggle h, by simp⟩
    push Not at h
    obtain ⟨C₁, h₁, hC₁⟩ := ih U
    obtain ⟨C₂, h₂, hC₂⟩ := ih (U ⊔ span K {v e})
    have hC₁e : ∀ σ ∈ C₁, e ∉ σ := fun σ hσ he => heA ((hC₁ σ hσ).1.1 he)
    have hrank : U ⊔ span K {a} ⊔ span K (v '' (insert e A : Finset ι)) =
        U ⊔ span K {a} ⊔ span K (v '' A) := by
      rw [sup_span_image_insert, sup_right_comm]
      exact sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 h.2)
    refine ⟨C₁ ∪ C₂.image (insert e), ?_, fun σ hσ => ?_⟩
    · have hC₂e : ∀ σ ∈ C₂, e ∉ σ := fun σ hσ he => heA ((hC₂ σ hσ).1.1 he)
      refine (h₁.union_insert h₂ (fun σ hσ he => heA (hσ.1 he))
        fun σ hσ he => heA (hσ.1 he)).congr (fun σ => ?_) fun σ _ => ?_
      · by_cases he : e ∈ σ
        · obtain ⟨τ, hτ, rfl⟩ : ∃ τ, e ∉ τ ∧ insert e τ = σ :=
            ⟨σ.erase e, Finset.notMem_erase _ _, Finset.insert_erase he⟩
          simp only [spanAvoidingSets, Set.mem_ofPred_eq, he, not_true, false_and, true_and,
            false_or, Finset.erase_insert hτ, sup_span_image_insert]
          exact and_congr_left' (Finset.insert_subset_insert_iff hτ)
        · simp only [spanAvoidingSets, Set.mem_ofPred_eq, he, not_false_eq_true, false_and,
            true_and, or_false]
          exact and_congr_left' (Finset.subset_insert_iff_of_notMem he)
      · rw [Finset.coe_union, Finset.coe_image]
        by_cases he : e ∈ σ
        · simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, he, not_true,
            false_and, true_and, false_or]
          constructor
          · rintro (h' | ⟨τ, hτ, rfl⟩)
            · exact (hC₁e σ h' he).elim
            · rwa [Finset.erase_insert (hC₂e τ hτ)]
          · exact fun h' => .inr ⟨_, h', Finset.insert_erase he⟩
        · simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, he,
            not_false_eq_true, false_and, true_and, or_false]
          refine ⟨fun h' => h'.resolve_right ?_, .inl⟩
          rintro ⟨τ, -, rfl⟩
          exact he (Finset.mem_insert_self _ _)
    · rw [hrank]
      rcases Finset.mem_union.1 hσ with hσ | hσ
      · obtain ⟨⟨h₃, h₄⟩, h₅⟩ := hC₁ σ hσ
        exact ⟨⟨h₃.trans (Finset.subset_insert _ _), h₄⟩, h₅⟩
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
        obtain ⟨⟨h₃, h₄⟩, h₅⟩ := hC₂ τ hτ
        refine ⟨⟨Finset.insert_subset_insert _ h₃, by rwa [sup_span_image_insert]⟩, ?_⟩
        rw [finrank_sup_span_singleton h.1, sup_right_comm U (span K {v e}),
          sup_right_comm (U ⊔ span K {a}) (span K {v e}),
          sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 h.2)] at h₅
        rw [Finset.card_insert_of_notMem fun he => heA (h₃ he)]
        omega

end

/-- **The homotopy type of the complex of the sets whose span does not contain `a`.** If
`a ≠ 0` and the vectors `v i` together with `a` span a space of dimension `d + 2`, the complex is
homotopy equivalent to a wedge of spheres of dimension `d`, whose number is the absolute value of
the alternating sum over the empty set and the faces. If `a` is not in the span of the vectors
`v i`, the complex is a full simplex and the number is `0`. -/
theorem nonempty_homotopyEquiv_spanAvoidingComplex {ι : Type} [Fintype ι] {W : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {v : ι → W} {a : W}
    [DecidablePred fun S : Finset ι => a ∉ span K (v '' S)] {d : ℕ}
    (ha : a ≠ 0) (hd : finrank K (span K (insert a (Set.range v))) = d + 2) :
    Nonempty (Nerve.Poly (spanAvoidingComplex K v a) ≃ₕ TopCat.sphereBouquet
      (∑ S ∈ Finset.univ.filter fun S : Finset ι => a ∉ span K (v '' S),
        (-1 : ℤ) ^ #S).natAbs d) := by
  classical
  obtain ⟨C, h, hC⟩ := exists_hasCriticalSets_spanAvoidingSets v a Finset.univ (⊥ : Submodule K W)
  have hcard : ∀ σ ∈ C, #σ = d + 1 := fun σ hσ => by
    have h₁ := (hC σ hσ).2
    rw [finrank_bot, bot_sup_eq, Finset.coe_univ, Set.image_univ, ← span_insert, hd] at h₁
    omega
  have hmem : ∀ σ : Finset ι, σ ∈ spanAvoidingSets v a Finset.univ (⊥ : Submodule K W) ↔
      a ∉ span K (v '' σ) := fun σ => by
    rw [spanAvoidingSets, Set.mem_ofPred_eq, bot_sup_eq]
    exact and_iff_right (Finset.subset_univ _)
  have hsum : (∑ S ∈ Finset.univ.filter fun S : Finset ι => a ∉ span K (v '' S),
      (-1 : ℤ) ^ #S).natAbs = #C := by
    rw [Finset.sum_congr (Finset.filter_congr fun σ _ => (hmem σ).symm) fun _ _ => rfl,
      h.sum_neg_one_pow fun σ hσ => (hC σ hσ).1,
      Finset.sum_congr rfl fun σ hσ => by rw [hcard σ hσ], Finset.sum_const, nsmul_eq_mul,
      Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    simp
  rw [hsum]
  have h' : HasCriticalSets {σ | σ = ∅ ∨ σ ∈ spanAvoidingComplex K v a} (C : Set (Finset ι)) := by
    refine h.congr (fun σ => ?_) fun _ _ => Iff.rfl
    rw [hmem]
    constructor
    · rintro (rfl | h')
      · rw [Finset.coe_empty, Set.image_empty, span_empty, mem_bot]
        exact ha
      · exact h'.2
    · exact fun h' => σ.eq_empty_or_nonempty.imp id fun hσ => ⟨hσ, h'⟩
  exact (h'.hasSphereMatching (fun σ hσ => ⟨⟨Finset.card_pos.1 (by rw [hcard σ hσ]; omega),
    (hmem σ).1 (hC σ hσ).1⟩, hcard σ hσ⟩) rfl).nonempty_homotopyEquiv_sphereBouquet
      (Set.toFinite _)

end TopComb
