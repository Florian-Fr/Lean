module

public import TopComb.FaceRing.Hochster
public import TopComb.PolyhedralProducts.MomentAngle
public import TopComb.PolyhedralProducts.PosetHomology

/-!
# The Betti numbers of moment-angle complexes

Let `K` be a complex on a finite set `ι` and let `E i` be real normed spaces of the dimensions
`k i + 1`. For `J ⊆ ι` let `K_J` be the full subcomplex of the faces contained in `J`. For every
field `F` the Betti numbers of the polyhedral product `(D, S)^K` of the unit balls and spheres of
the `E i` are

`b_i((D, S)^K; F) = ∑_{J ⊆ ι} dim H̃_{i - 1 - ∑_{j ∈ J} k j}(K_J; F)`

(`TopComb.PolyhedralProducts.bettiNumber_diskSphereProduct`). In particular

* `bettiNumber_momentAngleComplex`: `b_i(Z_K; F) = ∑_J dim H̃_{i - |J| - 1}(K_J; F)`;
* `bettiNumber_realMomentAngleComplex`: the real moment-angle complex has the Betti numbers
  `∑_J dim H̃_{i - 1}(K_J; F)`;
* `sum_bettiNumber_momentAngleComplex`: the sum of all Betti numbers of `Z_K` is the dimension of
  the homology of the Koszul complex of the face ring `F[K]`, by Hochster's formula.

The homology `H̃_{j - 1}` is `FaceRing.homologyOfCard` on the chains with `j` vertices; the empty
set `J` contributes the one-dimensional homology in degree `0`.

## Proof

The space `(D, S)^K` is homotopy equivalent to the complement of the coordinate subspaces
`W_σ = {z | z i = 0 for i ∈ σ}` for the nonempty sets `σ` that are not faces of `K`. By the formula
of Goresky and MacPherson its cohomology is the sum of the reduced homology groups of the partially
ordered sets of the nonempty nonfaces properly contained in `σ`. These posets are, by taking
complements, the face posets of the Alexander duals of the complexes `K_σ`.

## References

* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, in: Ring Theory II,
  Dekker, 1977, 171–223.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 4.5.
* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *The polyhedral product functor: a method of
  decomposition for moment-angle complexes, arrangements and related spaces*, arXiv:0711.4689.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Module TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex
open TauCeti (bettiNumber bettiNumber_def)
open TauCeti.SetLike (Face)
open scoped Simplicial

namespace TopComb.PolyhedralProducts

/-! ### The partially ordered set of the nonfaces -/

section Nonfaces

variable {ι : Type} (K : PreAbstractSimplicialComplex ι)

/-- The empty set and the sets that are not faces of `K`, ordered by reversed inclusion. -/
abbrev NonfacePoset : Type := {σ : Finset ι // σ ∉ K}ᵒᵈ

variable {K}

theorem empty_notMem_complex : (∅ : Finset ι) ∉ K := fun h =>
  Finset.not_nonempty_empty (K.isRelLowerSet_faces h).1

instance : OrderTop (NonfacePoset K) where
  top := OrderDual.toDual ⟨∅, empty_notMem_complex⟩
  le_top a := (Finset.empty_subset (OrderDual.ofDual a).1 : (∅ : Finset ι) ⊆ _)

instance [Finite ι] : Finite (NonfacePoset K) :=
  inferInstanceAs (Finite {σ : Finset ι // σ ∉ K})

/-- The set of vertices that belongs to an element of `NonfacePoset K`. -/
def NonfacePoset.support (a : NonfacePoset K) : Finset ι := (OrderDual.ofDual a).1

theorem NonfacePoset.support_notMem (a : NonfacePoset K) : a.support ∉ K := (OrderDual.ofDual a).2

theorem NonfacePoset.le_iff {a b : NonfacePoset K} : a ≤ b ↔ b.support ⊆ a.support := Iff.rfl

theorem NonfacePoset.lt_iff {a b : NonfacePoset K} : a < b ↔ b.support ⊂ a.support := Iff.rfl

@[simp]
theorem NonfacePoset.support_top : (⊤ : NonfacePoset K).support = ∅ := rfl

theorem NonfacePoset.lt_top_iff {a : NonfacePoset K} : a < ⊤ ↔ a.support.Nonempty := by
  rw [NonfacePoset.lt_iff, NonfacePoset.support_top, Finset.empty_ssubset]

theorem NonfacePoset.support_injective :
    Function.Injective (NonfacePoset.support : NonfacePoset K → Finset ι) := fun _ _ h =>
  Subtype.ext h

/-- The element of `NonfacePoset K` given by a set that is not a face. -/
def NonfacePoset.mk (σ : Finset ι) (h : σ ∉ K) : NonfacePoset K := OrderDual.toDual ⟨σ, h⟩

@[simp]
theorem NonfacePoset.support_mk {σ : Finset ι} (h : σ ∉ K) :
    (NonfacePoset.mk σ h).support = σ := rfl

/-- The complex of the faces of `K` contained in `σ`, on the vertex set `σ`. -/
abbrev fullSubcomplexOn (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex σ :=
  Nerve.comap (Function.Embedding.subtype (· ∈ σ)) K

theorem mem_restrictFaces_iff_exists (σ : Finset ι) [DecidableEq ι] (t : Finset ι) :
    t ∈ restrictFaces K σ ↔ ∃ s ∈ augFaces (fullSubcomplexOn K σ), s.image Subtype.val = t := by
  constructor
  · rintro ⟨rfl | ht, hσ⟩
    · exact ⟨∅, .inl rfl, Finset.image_empty _⟩
    · have h : (t.subtype (· ∈ σ)).map (Function.Embedding.subtype (· ∈ σ)) = t :=
        Finset.subtype_map_of_mem hσ
      refine ⟨t.subtype (· ∈ σ), .inr ?_, ?_⟩
      · change _ ∈ K
        rw [h]
        exact ht
      · rw [← Function.Embedding.coe_subtype, ← Finset.map_eq_image, h]
  · rintro ⟨s, hs, rfl⟩
    rw [← Function.Embedding.coe_subtype, ← Finset.map_eq_image]
    refine ⟨?_, fun i hi => ?_⟩
    · rcases hs with rfl | hs
      · exact .inl (Finset.map_empty _)
      · exact .inr hs
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact j.2

theorem univ_notMem_fullSubcomplexOn {σ : Finset ι} (hσ : σ ∉ K) :
    Finset.univ ∉ fullSubcomplexOn K σ := by
  change ¬ (Finset.univ.map _ ∈ K)
  have : (Finset.univ : Finset σ).map (Function.Embedding.subtype (· ∈ σ)) = σ := by
    ext i
    simp
  rwa [this]

/-- **The interval below a nonface is the dual of a face poset.** The nonempty nonfaces of `K` that
are properly contained in `σ` correspond, by the complement in `σ`, to the faces of the Alexander
dual of the full subcomplex on `σ`; the correspondence reverses the inclusions. -/
theorem nonempty_interval_orderIso (a : NonfacePoset K) (ha : a < ⊤) :
    Nonempty ((Ioo a ⊤)ᵒᵈ ≃o (Face (fullSubcomplexOn K a.support).alexanderDual)ᵒᵈ) := by
  classical
  set σ := a.support with hσ
  have hne : Nonempty σ := (NonfacePoset.lt_top_iff.mp ha).to_subtype
  have hu := univ_notMem_fullSubcomplexOn a.support_notMem
  have hD : ∀ t : Finset σ, t.Nonempty →
      (t ∈ (fullSubcomplexOn K σ).alexanderDual ↔ tᶜ ∉ augFaces (fullSubcomplexOn K σ)) :=
    fun t ht => by rw [← mem_augFaces_of_nonempty ht, mem_alexanderDual_iff_compl hu]
  let sub : (Ioo a ⊤)ᵒᵈ → Finset ι := fun x => (OrderDual.ofDual x).1.support
  have hsub : ∀ x, sub x ⊂ σ := fun x => NonfacePoset.lt_iff.mp (OrderDual.ofDual x).2.1
  have hsubne : ∀ x, (sub x).Nonempty := fun x =>
    NonfacePoset.lt_top_iff.mp (OrderDual.ofDual x).2.2
  have hmap : ∀ x, ((sub x).subtype (· ∈ σ)).map (Function.Embedding.subtype (· ∈ σ)) = sub x :=
    fun x => Finset.subtype_map_of_mem fun i hi => (hsub x).1 hi
  let f : (Ioo a ⊤)ᵒᵈ → (Face (fullSubcomplexOn K σ).alexanderDual)ᵒᵈ := fun x =>
    OrderDual.toDual ⟨((sub x).subtype (· ∈ σ))ᶜ, by
      refine (hD _ ?_).mpr ?_
      · obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (hsub x)
        exact ⟨⟨i, hi⟩, by simpa using hi'⟩
      · rw [compl_compl]
        rintro (h | h)
        · have := hmap x
          rw [h, Finset.map_empty] at this
          exact (hsubne x).ne_empty this.symm
        · have h' : ((sub x).subtype (· ∈ σ)).map (Function.Embedding.subtype (· ∈ σ)) ∈ K := h
          rw [hmap] at h'
          exact (OrderDual.ofDual x).1.support_notMem h'⟩
  have hle : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    change ((sub y).subtype (· ∈ σ))ᶜ ⊆ ((sub x).subtype (· ∈ σ))ᶜ ↔ sub x ⊆ sub y
    rw [Finset.compl_subset_compl,
      ← Finset.map_subset_map (f := Function.Embedding.subtype (· ∈ σ)),
      hmap, hmap]
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) fun t => ?_⟩
  obtain ⟨t, ht⟩ : ∃ s, OrderDual.toDual s = t := ⟨OrderDual.ofDual t, rfl⟩
  subst ht
  have htne : t.1.Nonempty := (PreAbstractSimplicialComplex.isRelLowerSet_faces _ t.2).1
  have ht := (hD _ htne).mp t.2
  have hτ : t.1ᶜ.map (Function.Embedding.subtype (· ∈ σ)) ∉ K := fun h => ht (.inr h)
  have hτσ : t.1ᶜ.map (Function.Embedding.subtype (· ∈ σ)) ⊂ σ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun h => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact j.2
    · obtain ⟨i, hi⟩ := htne
      have : i.1 ∈ t.1ᶜ.map (Function.Embedding.subtype (· ∈ σ)) := by
        rw [h]
        exact i.2
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp this
      obtain rfl : j = i := Subtype.ext hji
      exact (Finset.mem_compl.mp hj) hi
  have hτne : (t.1ᶜ.map (Function.Embedding.subtype (· ∈ σ))).Nonempty := by
    rw [Finset.map_nonempty, Finset.nonempty_iff_ne_empty]
    exact fun h => ht (.inl h)
  refine ⟨OrderDual.toDual ⟨NonfacePoset.mk _ hτ, NonfacePoset.lt_iff.mpr hτσ,
    NonfacePoset.lt_top_iff.mpr hτne⟩, ?_⟩
  refine congrArg OrderDual.toDual (Subtype.ext ?_)
  change ((t.1ᶜ.map (Function.Embedding.subtype (· ∈ σ))).subtype (· ∈ σ))ᶜ = t.1
  rw [compl_eq_comm]
  ext i
  simp

end Nonfaces

/-! ### The coordinate subspaces -/

section Subspaces

variable {ι : Type} [Fintype ι] (K : PreAbstractSimplicialComplex ι) (E : ι → Type)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- The coordinate subspace `{z | z i = 0 for i ∈ σ}`. -/
def coordinateSubspace (σ : Finset ι) : Submodule ℝ (∀ i, E i) :=
  Submodule.pi (σ : Set ι) fun _ => ⊥

variable {E} in
omit [Fintype ι] in
theorem mem_coordinateSubspace {σ : Finset ι} {z : ∀ i, E i} :
    z ∈ coordinateSubspace E σ ↔ ∀ i ∈ σ, z i = 0 := by
  simp [coordinateSubspace, Submodule.mem_pi]

/-- The dimensions of a coordinate subspace and of the product of the omitted factors add up. -/
theorem finrank_coordinateSubspace_add [∀ i, FiniteDimensional ℝ (E i)] (σ : Finset ι) :
    ∑ i ∈ σ, finrank ℝ (E i) + finrank ℝ (coordinateSubspace E σ) = finrank ℝ (∀ i, E i) := by
  classical
  let f : (∀ i, E i) →ₗ[ℝ] ∀ i : σ, E i := LinearMap.pi fun i => LinearMap.proj i.1
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun w =>
    ⟨fun i => if h : i ∈ σ then w ⟨i, h⟩ else 0, funext fun i => dite_eq_left i.2⟩
  have hk : LinearMap.ker f = coordinateSubspace E σ := by
    ext z
    rw [LinearMap.mem_ker, mem_coordinateSubspace]
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  have := f.finrank_range_add_finrank_ker
  rwa [hf, hk, finrank_top, finrank_pi_fintype, Finset.sum_coe_sort σ fun i => finrank ℝ (E i)]
    at this

open Classical in
/-- **The system of the coordinate subspaces** of the nonfaces of `K`. -/
def coordinateFlatSystem [∀ i, Nontrivial (E i)] : FlatSystem (NonfacePoset K) (∀ i, E i) where
  space a := coordinateSubspace E a.support
  mono _ _ h _ hz := mem_coordinateSubspace.mpr fun i hi => mem_coordinateSubspace.mp hz i (h hi)
  exists_mem_inf {a b z} ha hb := by
    refine ⟨NonfacePoset.mk (a.support ∪ b.support) fun h => ?_, Finset.subset_union_left,
      Finset.subset_union_right, mem_coordinateSubspace.mpr fun i hi => ?_⟩
    · rcases a.support.eq_empty_or_nonempty with ha' | ha'
      · rw [ha', Finset.empty_union] at h
        exact b.support_notMem h
      · exact a.support_notMem ((K.isRelLowerSet_faces h).2 Finset.subset_union_left ha')
    · exact (Finset.mem_union.mp hi).elim (mem_coordinateSubspace.mp ha i)
        (mem_coordinateSubspace.mp hb i)
  vector a i := if i ∈ a.support then 0 else (exists_ne (0 : E i)).choose
  vector_mem a := mem_coordinateSubspace.mpr fun _ hi => ite_eq_left hi
  vector_notMem {a b} h := fun h' => by
    obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (NonfacePoset.lt_iff.mp h)
    have := mem_coordinateSubspace.mp h' i hi
    rw [ite_eq_right hi'] at this
    exact (exists_ne (0 : E i)).choose_spec this

variable [∀ i, Nontrivial (E i)]

omit [Fintype ι] in
theorem coordinateFlatSystem_space_top :
    (coordinateFlatSystem K E).space ⊤ = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_coordinateSubspace.mpr fun i hi => absurd hi (Finset.notMem_empty i)

theorem complement_coordinateFlatSystem :
    (coordinateFlatSystem K E).complement = coordinateComplement K E := by
  rw [coordinateComplement_eq]
  ext z
  simp only [FlatSystem.mem_complement, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop,
    not_exists, not_and]
  constructor
  · intro h σ hσ hz
    exact h (NonfacePoset.mk σ hσ.2) (NonfacePoset.lt_top_iff.mpr hσ.1)
      (mem_coordinateSubspace.mpr hz)
  · intro h a ha hz
    exact h a.support ⟨NonfacePoset.lt_top_iff.mp ha, a.support_notMem⟩
      (mem_coordinateSubspace.mp hz)

theorem codim_coordinateFlatSystem [∀ i, FiniteDimensional ℝ (E i)]
    (a : NonfacePoset K) :
    (coordinateFlatSystem K E).codim a = ∑ i ∈ a.support, finrank ℝ (E i) := by
  have h := finrank_coordinateSubspace_add E a.support
  rw [FlatSystem.codim]
  change finrank ℝ (∀ i, E i) - finrank ℝ (coordinateSubspace E a.support) = _
  omega

end Subspaces

/-! ### The homology of the intervals -/

section Interval

variable {ι : Type} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} (F : Type) [Field F]

/-- **The homology of the interval below a nonface.** For a nonempty set `σ` that is not a face, the
reduced homology in degree `|σ| + w - i - 2` of the poset of the nonempty nonfaces properly
contained in `σ` has the dimension of the reduced homology of the full subcomplex on `σ` in degree
`i - w - 1`. -/
theorem finrank_augCellHomology_interval [Finite ι] {a : NonfacePoset K} (ha : a < ⊤) (w i : ℕ) :
    finrank F (augCellHomology F F (nerve (Ioo a ⊤)ᵒᵈ) (((a.support.card + w : ℕ) : ℤ) - i - 2)) =
      if w ≤ i then finrank F (homologyOfCard F (restrictFaces K a.support) (i - w)) else 0 := by
  classical
  have hne : Nonempty a.support := (NonfacePoset.lt_top_iff.mp ha).to_subtype
  have hu := univ_notMem_fullSubcomplexOn a.support_notMem
  have hu' : Finset.univ ∉ augFaces (fullSubcomplexOn K a.support) := by
    rintro (h | h)
    · exact Finset.univ_nonempty.ne_empty h
    · exact hu h
  have hcard : Fintype.card a.support = a.support.card := Fintype.card_coe _
  obtain ⟨e⟩ := nonempty_interval_orderIso a ha
  by_cases h₁ : a.support.card + w ≤ i
  · -- the degree is less than `-1`
    have : Subsingleton (augCellHomology F F (nerve (Ioo a ⊤)ᵒᵈ)
        (((a.support.card + w : ℕ) : ℤ) - i - 2)) :=
      subsingleton_augCellHomology_of_lt F F _ (by push_cast; lia)
    rw [finrank_zero_of_subsingleton, ite_eq_left (by omega),
      finrank_homologyOfCard_of_faces_eq_empty]
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    have h₂ : s = a.support := Finset.eq_of_subset_of_card_le hs.1.2 (by rw [hs.2]; omega)
    rcases hs.1.1 with h₃ | h₃
    · exact (NonfacePoset.lt_top_iff.mp ha).ne_empty (h₂.symm.trans h₃)
    · exact a.support_notMem (h₂ ▸ h₃)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, a.support.card + w = m + i + 1 :=
      ⟨a.support.card + w - i - 1, by omega⟩
    have hdeg : (((a.support.card + w : ℕ) : ℤ) - i - 2) = (m : ℤ) - 1 := by
      rw [hm]
      push_cast
      ring
    rw [(augCellHomologyCongr F F _ hdeg).finrank_eq, finrank_augCellHomology_nerve_dual F e m,
      ← dualFaces_augFaces hu]
    split_ifs with h₂
    · rw [finrank_homologyOfCard_dualFaces (a := i - w) augFaces_down (.inl rfl) hu' (by omega)]
      exact (finrank_homologyOfCard_of_image Subtype.val_injective augFaces_down (.inl rfl)
        (mem_restrictFaces_iff_exists _) _).symm
    · refine finrank_homologyOfCard_of_faces_eq_empty (Set.eq_empty_of_forall_notMem fun s hs => ?_)
      have h₃ : s = Finset.univ := (Finset.card_eq_iff_eq_univ s).mp
        (le_antisymm (Finset.card_le_univ s) (by rw [hs.2]; omega))
      refine hs.1 (.inl ?_)
      rw [h₃]
      exact Finset.ext fun x => by simp [Finset.mem_compl]

/-- The full subcomplex on a nonempty face is a simplex and has no reduced homology. -/
theorem finrank_homologyOfCard_restrictFaces_of_mem {σ : Finset ι} (hσ : σ ∈ K) (j : ℕ) :
    finrank F (homologyOfCard F (restrictFaces K σ) j) = 0 := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hS : ∀ t ⊆ σ, t ∈ restrictFaces K σ := fun t ht =>
    ⟨augFaces_down σ (.inr hσ) t ht, ht⟩
  refine finrank_homologyOfCard_of_acyc fun z hz hbz => ⟨cone F v z, ?_, ?_⟩
  · refine (supp_iff F).mpr fun s hs => ?_
    obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero F hs
    obtain ⟨ht₁, ht₂⟩ := (supp_iff F).mp hz t ht
    exact ⟨hS _ (Finset.insert_subset hv ht₁.2), by rw [Finset.card_insert_of_notMem hvt, ht₂]⟩
  · rw [bd_cone_eq, hbz, map_zero, sub_zero]

/-- The full subcomplex on the empty set has the reduced homology of the empty space. -/
theorem finrank_homologyOfCard_restrictFaces_empty (j : ℕ) :
    finrank F (homologyOfCard F (restrictFaces K ∅) j) = if j = 0 then 1 else 0 := by
  have h₀ : ∅ ∈ restrictFaces K ∅ := ⟨.inl rfl, subset_rfl⟩
  cases j with
  | zero =>
    classical
    rw [finrank_homologyOfCard_zero restrictFaces_down h₀, ite_eq_right, ite_eq_left rfl]
    rintro ⟨v, hv⟩
    exact Finset.singleton_ne_empty v (Finset.subset_empty.mp hv.2)
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    refine finrank_homologyOfCard_of_faces_eq_empty (Set.eq_empty_of_forall_notMem fun s hs => ?_)
    have := hs.2
    rw [Finset.subset_empty.mp hs.1.2] at this
    simp at this

end Interval

/-! ### The Betti numbers -/

section Betti

variable {ι : Type} [LinearOrder ι] [Fintype ι] (K : PreAbstractSimplicialComplex ι)
  (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (F : Type) [Field F]

/-- **The Betti numbers of the complement of an arrangement of coordinate subspaces.** Let the space
`E i` have the dimension `k i + 1`. The Betti number `b_i` of the complement of the subspaces
`{z | z i = 0 for i ∈ σ}`, where `σ` runs through the nonempty sets that are not faces of `K`, is
the sum over all sets `J` of vertices of the dimensions of the reduced homology of the full
subcomplexes `K_J` in degree `i - 1 - ∑_{j ∈ J} k j`. -/
theorem bettiNumber_coordinateComplement {k : ι → ℕ} (hE : ∀ i, finrank ℝ (E i) = k i + 1)
    (i : ℕ) : bettiNumber F (coordinateComplement K E) i =
      ∑ J : Finset ι with ∑ j ∈ J, k j ≤ i,
        finrank F (homologyOfCard F (restrictFaces K J) (i - ∑ j ∈ J, k j)) := by
  classical
  have : ∀ i, FiniteDimensional ℝ (E i) := fun i => .of_finrank_eq_succ (hE i)
  have : ∀ i, Nontrivial (E i) := fun i => nontrivial_of_finrank_pos (R := ℝ) (by rw [hE i]; simp)
  have := Fintype.ofFinite (NonfacePoset K)
  let A := coordinateFlatSystem K E
  let g : Finset ι → ℕ := fun J => if ∑ j ∈ J, k j ≤ i then
    finrank F (homologyOfCard F (restrictFaces K J) (i - ∑ j ∈ J, k j)) else 0
  have hint : ∀ x : Iio (⊤ : NonfacePoset K),
      finrank F (augCellHomology F F (nerve (Ioo x.1 ⊤)ᵒᵈ) ((A.codim x.1 : ℤ) - i - 2)) =
        g x.1.support := fun x => by
    have hc : A.codim x.1 = x.1.support.card + ∑ j ∈ x.1.support, k j := by
      rw [codim_coordinateFlatSystem, Finset.sum_congr rfl fun i _ => hE i, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_one, add_comm]
    rw [hc]
    exact finrank_augCellHomology_interval F x.2 _ i
  let Y := TopCat.toSSet.obj (TopCat.of A.complement)
  obtain ⟨e⟩ := A.nonempty_augCellCohomology_complement_equiv
    (coordinateFlatSystem_space_top K E) F F i
  have hfin : ∀ x : Iio (⊤ : NonfacePoset K), Module.Finite F
      (augCellHomology F F (nerve (Ioo x.1 ⊤)ᵒᵈ) ((A.codim x.1 : ℤ) - i - 2)) :=
    fun x => finite_augCellHomology F _ _
  have h₂ : finrank F (augCellCohomology F F Y i) =
      ∑ x : Iio (⊤ : NonfacePoset K), g x.1.support := by
    refine e.finrank_eq.trans
      ((finrank_pi_fintype F).trans (Finset.sum_congr rfl fun x _ => hint x))
  have h₃ : Module.Finite F (augCellCohomology F F Y i) := Module.Finite.equiv e.symm
  have h₁ : bettiNumber F A.complement i = finrank F ((cellCochains F F Y ⊥).homology i) := by
    rw [bettiNumber_def]
    exact (finrank_cellCochains_homology F Y i).symm
  have h₄ : bettiNumber F A.complement i =
      (if i = 0 then 1 else 0) + ∑ x : Iio (⊤ : NonfacePoset K), g x.1.support := by
    rw [h₁, ← h₂]
    cases i with
    | zero =>
      have : Nonempty (Y _⦋0⦌) := A.nonempty_complementSimplices
      obtain ⟨f⟩ := nonempty_cellCohomology_zero_equiv F F Y
      have h₄ : Module.Finite F (augCellCohomology F F Y 0) := h₃
      rw [ite_eq_left rfl, f.finrank_eq, finrank_prod_of_isDomain, finrank_self, add_comm]
      rfl
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero i), zero_add]
      exact (augCellCohomologyEquivOfPos F F Y (d := ((i + 1 : ℕ) : ℤ))
        (by push_cast; rfl)).finrank_eq.symm
  have hempty : g ∅ = if i = 0 then 1 else 0 := by
    simp only [g, Finset.sum_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact finrank_homologyOfCard_restrictFaces_empty F i
  -- the faces contribute nothing
  have hsum : ∑ x : Iio (⊤ : NonfacePoset K), g x.1.support =
      ∑ J ∈ (Finset.univ : Finset (Finset ι)).erase ∅, g J := by
    have himg : ∑ x : Iio (⊤ : NonfacePoset K), g x.1.support =
        ∑ J ∈ Finset.univ.image (fun x : Iio (⊤ : NonfacePoset K) => x.1.support), g J :=
      (Finset.sum_image fun x _ y _ h =>
        Subtype.ext (NonfacePoset.support_injective h)).symm
    rw [himg]
    refine Finset.sum_subset (fun J hJ => ?_) fun J hJ hJ' => ?_
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_erase.mpr ⟨(NonfacePoset.lt_top_iff.mp x.2).ne_empty, Finset.mem_univ _⟩
    · have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
      have hK : J ∈ K := by
        by_contra h
        exact hJ' (Finset.mem_image.mpr ⟨⟨NonfacePoset.mk J h, NonfacePoset.lt_top_iff.mpr hne⟩,
          Finset.mem_univ _, rfl⟩)
      simp only [g, finrank_homologyOfCard_restrictFaces_of_mem F hK, ite_self]
  rw [← complement_coordinateFlatSystem K E, h₄, hsum, ← hempty,
    Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.sum_filter]

/-- **The Betti numbers of the polyhedral products of balls and spheres** (M. Hochster;
V. M. Buchstaber and T. E. Panov; A. Bahri, M. Bendersky, F. R. Cohen and S. Gitler). Let the space
`E i` have the dimension `k i + 1`. The Betti number `b_i` of the polyhedral product `(D, S)^K` of
the unit balls and the unit spheres of the `E i` is the sum over all sets `J` of vertices of the
dimensions of the reduced homology of the full subcomplexes `K_J` in degree
`i - 1 - ∑_{j ∈ J} k j`. -/
theorem bettiNumber_diskSphereProduct {k : ι → ℕ} (hE : ∀ i, finrank ℝ (E i) = k i + 1)
    (i : ℕ) : bettiNumber F (diskSphereProduct K E) i =
      ∑ J : Finset ι with ∑ j ∈ J, k j ≤ i,
        finrank F (homologyOfCard F (restrictFaces K J) (i - ∑ j ∈ J, k j)) := by
  rw [← bettiNumber_coordinateComplement K E F hE]
  exact ContinuousMap.HomotopyEquiv.bettiNumber_eq (complementHomotopyEquiv K E) F i

/-- **The Betti numbers of the moment-angle complex**:
`b_i(Z_K; F) = ∑_J dim H̃_{i - |J| - 1}(K_J; F)`. -/
theorem bettiNumber_momentAngleComplex (i : ℕ) : bettiNumber F (momentAngleComplex K) i =
    ∑ J : Finset ι with J.card ≤ i,
      finrank F (homologyOfCard F (restrictFaces K J) (i - J.card)) := by
  have := bettiNumber_diskSphereProduct K (fun _ => ℂ) F (k := fun _ => 1) (fun _ => by simp) i
  have h : ∀ J : Finset ι, ∑ _j ∈ J, 1 = J.card := fun J => by simp
  rw [this]
  exact Finset.sum_congr (Finset.filter_congr fun J _ => by rw [h]) fun J _ =>
    congrArg (fun n => finrank F (homologyOfCard F (restrictFaces K J) (i - n))) (h J)

/-- **The Betti numbers of the real moment-angle complex**: `b_i = ∑_J dim H̃_{i - 1}(K_J; F)`. -/
theorem bettiNumber_realMomentAngleComplex (i : ℕ) :
    bettiNumber F (realMomentAngleComplex K) i =
      ∑ J : Finset ι, finrank F (homologyOfCard F (restrictFaces K J) i) := by
  have := bettiNumber_diskSphereProduct K (fun _ => ℝ) F (k := fun _ => 0) (fun _ => by simp) i
  rw [this]
  exact Finset.sum_congr (Finset.filter_true_of_mem fun J _ => by simp) fun J _ =>
    congrArg (fun n => finrank F (homologyOfCard F (restrictFaces K J) n)) (by simp)

/-! ### The comparison with the Koszul homology of the face ring -/

omit [Fintype ι] in
/-- The homology of a full subcomplex vanishes on the chains with more vertices than the
subcomplex. -/
theorem finrank_homologyOfCard_restrictFaces_of_lt {J : Finset ι} {j : ℕ} (h : J.card < j) :
    finrank F (homologyOfCard F (restrictFaces K J) j) = 0 :=
  finrank_homologyOfCard_of_faces_eq_empty (Set.eq_empty_of_forall_notMem fun s hs => by
    have := Finset.card_le_card hs.1.2
    rw [hs.2] at this
    omega)

/-- **The Betti numbers of `Z_K` and the face ring** (V. M. Buchstaber and T. E. Panov). Let `K`
have the vertex set `ι` with `n` elements. The sum of all Betti numbers of the moment-angle complex
`Z_K` is the dimension of the homology of the Koszul complex of the face ring `F[K]` for the
variables, that is, the dimension of the direct sum of the `Tor_p(F[K], F)` over the polynomial
ring. The Betti numbers of `Z_K` in the degrees greater than `2 n` vanish
(`bettiNumber_momentAngleComplex_of_lt`). -/
theorem sum_bettiNumber_momentAngleComplex :
    ∑ i ∈ Finset.range (2 * Fintype.card ι + 1), bettiNumber F (momentAngleComplex K) i =
      ∑ p ∈ Finset.range (Fintype.card ι + 1), finrank F
        (koszulHomology (MvPolynomial.X : ι → MvPolynomial ι F) (K.StanleyReisnerRing F) p) := by
  simp only [bettiNumber_momentAngleComplex, finrank_koszulHomology, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (Fintype.card ι + 1))]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : J.card ≤ Fintype.card ι := Finset.card_le_univ J
  let h : ℕ → ℕ := fun j => finrank F (homologyOfCard F (restrictFaces K J) j)
  trans ∑ j ∈ Finset.range (J.card + 1), h j
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_of_injOn (fun j => j + J.card) (fun _ _ _ _ h => Nat.add_right_cancel h)
      (fun j hj => ?_) (fun i hi hi' => ?_) fun j _ =>
        congrArg h (Nat.add_sub_cancel j J.card).symm
    · have := Finset.mem_range.mp hj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (show j + J.card < _ by omega), Nat.le_add_left _ _⟩)
    · have h₁ := Finset.mem_filter.mp hi
      refine finrank_homologyOfCard_restrictFaces_of_lt K F ?_
      by_contra h₂
      exact hi' ⟨i - J.card, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
        Nat.sub_add_cancel h₁.2⟩
  · rw [← Finset.sum_filter, ← Finset.sum_range_reflect]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · exact congrArg h (by have := (Finset.mem_filter.mp hp).2; omega)

/-- The Betti numbers of `Z_K` vanish in the degrees greater than twice the number of vertices. -/
theorem bettiNumber_momentAngleComplex_of_lt {i : ℕ} (hi : 2 * Fintype.card ι < i) :
    bettiNumber F (momentAngleComplex K) i = 0 := by
  rw [bettiNumber_momentAngleComplex]
  refine Finset.sum_eq_zero fun J _ => finrank_homologyOfCard_restrictFaces_of_lt K F ?_
  have := Finset.card_le_univ J
  omega

end Betti

end TopComb.PolyhedralProducts
