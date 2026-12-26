module

public import TopComb.MatroidGeometry.BergmanComplex

/-!
# Nested set fans refine the Bergman fan

Let `M` be a matroid without loops on a finite set `E` and `G` a building set of the lattice of
flats of `M` that contains `E`. The cones that are spanned by the indicator vectors of the flats of
a nested set and by the constant vectors form the **nested set fan** of `G`.

* `TopComb.MatroidGeometry.IsJoinDecomposition.iUnion_flats_eq`,
  `TopComb.MatroidGeometry.IsLatticeBuildingSet.flatVec_eq_sum`: a flat is the disjoint union of its
  factors, so that its indicator vector is the sum of the indicator vectors of the factors.
* `TopComb.MatroidGeometry.isFanComplex_nestedSetComplex`: **the theorem of Feichtner and
  Sturmfels**: the support of the nested set fan is the Bergman fan: every vector of the Bergman fan
  is in exactly one way the sum of a constant vector and of a nonnegative combination of the
  indicator vectors of the flats of a nested set.
* `TopComb.MatroidGeometry.exists_homeomorph_nestedSetComplex_bergmanComplex`: the Bergman complex
  is homeomorphic to every nested set complex.
* `TopComb.MatroidGeometry.IsLatticeBuildingSet.sum_eRk_factors`: the rank of a flat is the sum of
  the ranks of its factors.
* `TopComb.MatroidGeometry.isMaxWeightBase_linearCombination_iff`: for a positive combination `w` of
  the indicator vectors of the flats of a nested set, a base `B` has maximal weight if and only if
  `B ∩ F` is a basis of `F` for each of these flats. So the initial matroid of `w` depends only on
  the cone of the nested set fan that has `w` in its relative interior: **the nested set fan refines
  the Bergman fan with its coarse structure**.

## References

* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α} {G : Set (Flats M)} {F : Flats M}

section Factors

variable [M.Loopless] [DecidableEq (Flats M)] {D : Finset (Flats M)}

/-- A flat with a decomposition is the union of the members of the decomposition. -/
theorem IsJoinDecomposition.iUnion_flats_eq (h : IsJoinDecomposition D F) :
    ⋃ A ∈ D, (A : Set α) = F := by
  refine Subset.antisymm (iUnion₂_subset fun A hA => h.le A hA) fun e he => ?_
  have hne : M.IsNonloop e := isNonloop_of_loopless (F.2.subset_ground he)
  have hle : (⟨M.closure {e}, M.isFlat_closure _⟩ : Flats M) ≤ F :=
    closure_subset_of_subset_flat F.2 (singleton_subset_iff.2 he)
  have heC : e ∈ M.closure {e} := M.mem_closure_self e hne.mem_ground
  obtain ⟨A, hA, hA'⟩ : ∃ A ∈ D, (⟨M.closure {e}, M.isFlat_closure _⟩ : Flats M) ⊓ A ≠ ⊥ := by
    by_contra! hcon
    refine (isAtom_closure_singleton hne).1 (le_bot_iff.1 ((h.le_sup_inf _ hle).trans ?_))
    exact Finset.sup_le fun A hA => (hcon A hA).le
  refine mem_iUnion₂.2 ⟨A, hA, ?_⟩
  have h1 := ((isAtom_closure_singleton hne).le_iff.1 inf_le_left).resolve_left hA'
  exact (inf_eq_left.1 h1) heC

theorem IsJoinDecomposition.disjoint_flats (h : IsJoinDecomposition D F) {A B : Flats M}
    (hA : A ∈ D)
    (hB : B ∈ D) (hne : A ≠ B) : Disjoint (A : Set α) B := by
  rw [disjoint_iff_inter_eq_empty]
  have := congrArg (Subtype.val : Flats M → Set α) (h.disjoint hA hB hne)
  rwa [coe_inf_flats, coe_bot_flats_of_loopless] at this

theorem IsJoinDecomposition.flatVec_eq_sum (h : IsJoinDecomposition D F) :
    flatVec M F = ∑ A ∈ D, flatVec M A := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : e ∈ (F : Set α)
  · rw [flatVec_of_mem he]
    rw [← h.iUnion_flats_eq] at he
    obtain ⟨A, hA, heA⟩ := mem_iUnion₂.1 he
    rw [Finset.sum_eq_single A, flatVec_of_mem heA]
    · exact fun B hB hne => flatVec_of_notMem fun heB =>
        (disjoint_left.1 (h.disjoint_flats hB hA hne)) heB heA
    · exact fun h' => absurd hA h'
  · rw [flatVec_of_notMem he, Finset.sum_eq_zero]
    exact fun A hA => flatVec_of_notMem fun heA => he (h.le A hA heA)

/-- **The rank is additive** on the members of a decomposition of a flat. -/
theorem IsJoinDecomposition.sum_eRk (h : IsJoinDecomposition D F) :
    M.eRk F = ∑ A ∈ D, M.eRk A := by
  classical
  choose I hI using fun A : Flats M => M.exists_isBasis (A : Set α) A.2.subset_ground
  have hdisj : (D : Set (Flats M)).PairwiseDisjoint I := fun A hA B hB hne =>
    (h.disjoint_flats hA hB hne).mono (hI A).subset (hI B).subset
  have hind : M.Indep (⋃ A ∈ D, I A) := by
    refine indep_iff_forall_notMem_closure_sdiff'.2
      ⟨iUnion₂_subset fun A _ => (hI A).indep.subset_ground, fun e he heC => ?_⟩
    obtain ⟨A, hA, heA⟩ := mem_iUnion₂.1 he
    refine (hI A).indep.notMem_closure_sdiff_of_mem heA ?_
    have hAg : I A \ {e} ⊆ M.E := sdiff_subset.trans (hI A).indep.subset_ground
    let C : Flats M := ⟨M.closure (I A \ {e}), M.isFlat_closure _⟩
    have hC : C ≤ A := closure_subset_of_subset_flat A.2 (sdiff_subset.trans (hI A).subset)
    refine h.sup_inf_le A hA C hC ⟨?_, (hI A).subset heA⟩
    refine closure_subset_of_subset_flat (C ⊔ (D.erase A).sup id).2 (fun x hx => ?_) heC
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx.1
    by_cases hBA : B = A
    · subst hBA
      exact (le_sup_left : C ≤ C ⊔ (D.erase B).sup id) (M.subset_closure _ hAg ⟨hxB, hx.2⟩)
    · exact ((Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hBA, hB⟩)).trans
        (le_sup_right : _ ≤ C ⊔ (D.erase A).sup id)) ((hI B).subset hxB)
  have hbasis : M.IsBasis (⋃ A ∈ D, I A) F := by
    refine hind.isBasis_of_subset_of_subset_closure
      (iUnion₂_subset fun A hA => (hI A).subset.trans (h.le A hA)) fun e he => ?_
    rw [← h.iUnion_flats_eq] at he
    obtain ⟨A, hA, heA⟩ := mem_iUnion₂.1 he
    exact M.closure_subset_closure (subset_biUnion_of_mem (u := I) (Finset.mem_coe.2 hA))
      ((hI A).subset_closure heA)
  rw [← hbasis.encard_eq_eRk]
  have : ∀ D' ⊆ D, (⋃ A ∈ D', I A).encard = ∑ A ∈ D', (I A).encard := fun D' => by
    induction D' using Finset.induction_on with
    | empty => simp
    | insert A D' hA ih =>
      intro hD'
      rw [Finset.set_biUnion_insert, Finset.sum_insert hA, encard_union_eq,
        ih ((Finset.subset_insert A D').trans hD')]
      refine disjoint_iUnion₂_right.2 fun B hB => hdisj (hD' (Finset.mem_insert_self A D'))
        (hD' (Finset.mem_insert_of_mem hB)) ?_
      rintro rfl
      exact hA hB
  rw [this D Finset.Subset.rfl]
  exact Finset.sum_congr rfl fun A _ => (hI A).encard_eq_eRk

end Factors

variable [Finite α] [M.Loopless] [DecidableEq (Flats M)]

/-- The indicator vector of a flat is the sum of the indicator vectors of its factors. -/
theorem IsLatticeBuildingSet.flatVec_eq_sum (hG : IsLatticeBuildingSet G) (F : Flats M) :
    flatVec M F = ∑ A ∈ factors G F, flatVec M A :=
  (hG.isJoinDecomposition F).flatVec_eq_sum

/-- The rank of a flat is the sum of the ranks of its factors. -/
theorem IsLatticeBuildingSet.sum_eRk_factors (hG : IsLatticeBuildingSet G) (F : Flats M) :
    M.eRk F = ∑ A ∈ factors G F, M.eRk A :=
  (hG.isJoinDecomposition F).sum_eRk

/-- **The theorem of Feichtner and Sturmfels**: for a building set `G` of the lattice of flats that
contains the ground set, every vector of the Bergman fan is in exactly one way the sum of a constant
vector and of a nonnegative combination of the indicator vectors of the flats of a nested set
without the ground set, and all these sums are in the Bergman fan. -/
theorem isFanComplex_nestedSetComplex (hE : M.E = univ) (hG : IsLatticeBuildingSet G)
    (htop : ⊤ ∈ G) :
    IsFanComplex (nestedSetComplex G) (flatVec M) (bergmanFan M) := by
  have h0 : IsFanComplex (nestedSetComplex {F : Flats M | F ≠ ⊥}) (flatVec M) (bergmanFan M) := by
    rw [nestedSetComplex_ne_bot]
    exact isFanComplex_chainComplex hE
  revert h0
  refine hG.induction_on_subset (P := fun H =>
    IsFanComplex (nestedSetComplex H) (flatVec M) (bergmanFan M) →
      IsFanComplex (nestedSetComplex G) (flatVec M) (bergmanFan M)) id
    (fun H F hH hsub hF hH' ih h => ih ?_) isLatticeBuildingSet_ne_bot hG.subset_ne_bot
  have hF' : F ≠ ⊤ := by
    rintro rfl
    exact (hsub htop).2 rfl
  have hFb : F ≠ ⊥ := fun h => hH.bot_notMem (h ▸ hF)
  rw [nestedSetComplex_eq_stellarSubdivision hH hH' hF hF'] at h
  exact h.of_stellarSubdivision (factors_mem_nestedSetComplex hH' hFb hF').1
    (fun h' => ((singleton_mem_nestedSetComplex hH'.bot_notMem).1 h').1.2 rfl)
    (fun h' => (mem_of_mem_factors h').2 rfl) (hH'.flatVec_eq_sum F)

/-- **The Bergman complex is homeomorphic to every nested set complex of the lattice of flats.** The
homeomorphism maps the point with barycentric coordinates `x F` to the normal form of the vector
`∑ x F • 1_F`. -/
theorem exists_homeomorph_nestedSetComplex_bergmanComplex {α : Type*} [Fintype α] [Nonempty α]
    {M : Matroid α} [M.Loopless] [DecidableEq (Flats M)] {G : Set (Flats M)} (hE : M.E = univ)
    (hG : IsLatticeBuildingSet G) (htop : ⊤ ∈ G) :
    ∃ e : Nerve.Poly (nestedSetComplex G) ≃ₜ bergmanComplex M,
      ∀ x : Nerve.Poly (nestedSetComplex G),
      ∃ s > (0 : ℝ), ∃ c : ℝ, ∀ a, (e x : α → ℝ) a =
        s * Finsupp.linearCombination ℝ (flatVec M) x.1.1 a + c :=
  (isFanComplex_nestedSetComplex hE hG htop).exists_homeomorph

/-! ### The coarse structure of the Bergman fan -/

section Coarse

variable {B : Set α} {x : Flats M →₀ ℝ}

omit [M.Loopless] [DecidableEq (Flats M)] [Finite α] in
/-- The weight of a set for a combination of indicator vectors of flats. -/
theorem setWeight_linearCombination [Fintype α] (x : Flats M →₀ ℝ) (B : Set α) :
    setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
      Finsupp.linearCombination ℝ (fun F : Flats M => ((B ∩ F).ncard : ℝ)) x := by
  classical
  have := Fintype.ofFinite (Flats M)
  have h1 : ∀ e, B.indicator (Finsupp.linearCombination ℝ (flatVec M) x) e =
      ∑ F, x F * (B ∩ (F : Set α)).indicator 1 e := fun e => by
    by_cases he : e ∈ B
    · rw [indicator_of_mem he, linearCombination_flatVec]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases heF : e ∈ (F : Set α)
      · rw [flatVec_of_mem heF, indicator_of_mem (show e ∈ B ∩ (F : Set α) from ⟨he, heF⟩),
          Pi.one_apply]
      · rw [flatVec_of_notMem heF, indicator_of_notMem fun h : e ∈ B ∩ (F : Set α) => heF h.2]
    · rw [indicator_of_notMem he, Finset.sum_eq_zero]
      exact fun F _ => by rw [indicator_of_notMem fun h : e ∈ B ∩ (F : Set α) => he h.1, mul_zero]
  simp only [setWeight, h1]
  rw [Finset.sum_comm, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.mul_sum, smul_eq_mul, sum_indicator_one]

omit [M.Loopless] [DecidableEq (Flats M)] in
/-- The weight of a base is at most the combination of the ranks. -/
theorem setWeight_le_linearCombination_eRk [Fintype α] (hx : ∀ F, 0 ≤ x F) (hB : M.IsBase B) :
    setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B ≤
      Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x := by
  rw [setWeight_linearCombination, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finset.sum_le_sum fun (F : Flats M) _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (ncard_inter_le_toNat_eRk hB.indep F)) (hx F)

omit [DecidableEq (Flats M)] in
private theorem exists_isBase_chain [Fintype α]
    (hx : IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x) :
    ∃ B, M.IsBase B ∧ setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
      Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x := by
  obtain ⟨B, hB⟩ := exists_isMaxWeightBase M (Finsupp.linearCombination ℝ (flatVec M) x)
  refine ⟨B, hB.isBase, ?_⟩
  rw [setWeight_linearCombination, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hF0 := Finsupp.mem_support_iff.1 hF
  have hFb : F ≠ ⊥ := by
    rcases hx.2 with rfl | h
    · simp at hF
    · exact (h.2.2 hF).1
  have hne : (F : Set α).Nonempty := nonempty_iff_ne_empty.2 fun h' =>
    hFb (Subtype.ext (h'.trans coe_bot_flats_of_loopless.symm))
  obtain ⟨a, ha, hmin⟩ := (toFinite (F : Set α)).exists_minimalFor
    (Finsupp.linearCombination ℝ (flatVec M) x) _ hne
  have hsup : superlevel M (Finsupp.linearCombination ℝ (flatVec M) x)
      (Finsupp.linearCombination ℝ (flatVec M) x a) = F := by
    ext e
    refine ⟨fun h => ?_, fun h => ⟨F.2.subset_ground h, (le_total _ _).elim id fun h' => hmin h h'⟩⟩
    by_contra heF
    have h1 := linearCombination_flatVec_add_le hx hF0 ha heF
    have h2 : 0 < x F := lt_of_le_of_ne (hx.1 F) hF0.symm
    linarith [h.2]
  have h1 := hB.isBasis_superlevel (Finsupp.linearCombination ℝ (flatVec M) x a)
  rw [hsup] at h1
  change x F * ((B ∩ (F : Set α)).ncard : ℝ) = x F * ((M.eRk F).toNat : ℝ)
  rw [← h1.encard_eq_eRk]
  rfl

/-- For a nonnegative combination of the indicator vectors of the flats of a nested set, there is a
base whose weight is the combination of the ranks. -/
theorem exists_isBase_setWeight_eq [Fintype α] (hG : IsLatticeBuildingSet G)
    (htop : ⊤ ∈ G) (hx : IsConePoint (nestedSetComplex G) x) :
    ∃ B, M.IsBase B ∧ setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
      Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x := by
  revert x
  refine hG.induction_on_subset (P := fun H => (∀ {x : Flats M →₀ ℝ},
      IsConePoint (nestedSetComplex H) x → ∃ B, M.IsBase B ∧
        setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
          Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x) →
      ∀ {x : Flats M →₀ ℝ}, IsConePoint (nestedSetComplex G) x → ∃ B, M.IsBase B ∧
        setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
          Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x) id
    (fun H F hH hsub hF hH' ih h => ih fun {x} hx => ?_)
    isLatticeBuildingSet_ne_bot hG.subset_ne_bot
    (fun {x} hx => exists_isBase_chain (nestedSetComplex_ne_bot (L := Flats M) ▸ hx))
  have hF' : F ≠ ⊤ := by
    rintro rfl
    exact (hsub htop).2 rfl
  have hFb : F ≠ ⊥ := fun h => hH.bot_notMem (h ▸ hF)
  obtain ⟨y, hy, rfl⟩ := hx.exists_stellar (σ := factors (H \ {F}) F) (v := F)
    (factors_mem_nestedSetComplex hH' hFb hF').1
    (fun h' => ((singleton_mem_nestedSetComplex hH'.bot_notMem).1 h').1.2 rfl)
    (fun h' => (mem_of_mem_factors h').2 rfl)
  rw [← nestedSetComplex_eq_stellarSubdivision hH hH' hF hF'] at hy
  have h1 : Finsupp.linearCombination ℝ (flatVec M) (starVector (factors (H \ {F}) F) F) = 0 :=
    map_starVector _ (by simp [Finsupp.linearCombination_single, hH'.flatVec_eq_sum F])
  have h2 : Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ))
      (starVector (factors (H \ {F}) F) F) = 0 := by
    refine map_starVector _ ?_
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [hH'.sum_eRk_factors F, ENat.toNat_sum fun A _ => M.eRk_ne_top_iff.2 (M.isRkFinite_set _),
      Nat.cast_sum]
  rw [map_add, map_smul, h1, smul_zero, add_zero, map_add, map_smul, h2, smul_zero, add_zero]
  exact h hy

/-- **The bases of maximal weight for a vector of a nested set cone.** Let `w` be a nonnegative
combination of the indicator vectors of the flats of a nested set. A base `B` has maximal weight
with respect to `w` if and only if `B ∩ F` is a basis of `F` for every flat `F` with positive
coefficient. -/
theorem isMaxWeightBase_linearCombination_iff [Fintype α]
    (hG : IsLatticeBuildingSet G) (htop : ⊤ ∈ G) (hx : IsConePoint (nestedSetComplex G) x) :
    IsMaxWeightBase M (Finsupp.linearCombination ℝ (flatVec M) x) B ↔
      M.IsBase B ∧ ∀ F ∈ x.support, M.IsBasis (B ∩ F) F := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_isBase_setWeight_eq hG htop hx
  constructor
  · intro hB
    refine ⟨hB.isBase, fun F hF => ?_⟩
    have h1 : setWeight (Finsupp.linearCombination ℝ (flatVec M) x) B =
        Finsupp.linearCombination ℝ (fun F : Flats M => ((M.eRk F).toNat : ℝ)) x :=
      le_antisymm (setWeight_le_linearCombination_eRk hx.1 hB.isBase) (hw ▸ hB.le B₀ hB₀)
    rw [setWeight_linearCombination, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply] at h1
    have h2 := (Finset.sum_eq_sum_iff_of_le fun (F : Flats M) _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ).2 (ncard_inter_le_toNat_eRk hB.isBase.indep F)) (hx.1 F)).1 h1 F hF
    have h3 : (B ∩ (F : Set α)).ncard = (M.eRk F).toNat := by
      exact_mod_cast mul_left_cancel₀ (Finsupp.mem_support_iff.1 hF) h2
    refine (hB.isBase.indep.subset inter_subset_left).isBasis_of_eRk_ge (toFinite _)
      inter_subset_right ?_ F.2.subset_ground
    rw [(hB.isBase.indep.subset inter_subset_left).eRk_eq_encard, ← ENat.natCast_toNat
      (M.eRk_ne_top_iff.2 (M.isRkFinite_set _)), ← h3, ncard, ENat.natCast_toNat]
    exact encard_ne_top_iff.2 (toFinite _)
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun B' hB' => (setWeight_le_linearCombination_eRk hx.1 hB').trans (le_of_eq ?_)⟩
    rw [setWeight_linearCombination, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun F hF => ?_
    change x F * ((M.eRk F).toNat : ℝ) = x F * ((B ∩ (F : Set α)).ncard : ℝ)
    rw [← (h F hF).encard_eq_eRk]
    rfl

/-- **The nested set fan refines the Bergman fan with its coarse structure** (Feichtner and
Sturmfels): all vectors in the relative interior of a cone of the nested set fan have the same bases
of maximal weight, that is, the same initial matroid. -/
theorem isMaxWeightBase_iff_of_support_eq [Fintype α] (hG : IsLatticeBuildingSet G)
    (htop : ⊤ ∈ G) {y : Flats M →₀ ℝ} (hx : IsConePoint (nestedSetComplex G) x)
    (hy : IsConePoint (nestedSetComplex G) y) (hxy : x.support = y.support) :
    IsMaxWeightBase M (Finsupp.linearCombination ℝ (flatVec M) x) B ↔
      IsMaxWeightBase M (Finsupp.linearCombination ℝ (flatVec M) y) B := by
  rw [isMaxWeightBase_linearCombination_iff hG htop hx,
    isMaxWeightBase_linearCombination_iff hG htop hy, hxy]

end Coarse

end TopComb.MatroidGeometry
