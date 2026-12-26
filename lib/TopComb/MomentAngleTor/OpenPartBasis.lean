module

public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TopComb.MomentAngleTor.Letters

/-!
# The cohomology of the open parts of `ℂ^ι`

For a finite linearly ordered set `ι` and `σ ⊆ ι`, the cohomology of the set of the points `x` of
`ℂ^ι` with `x i ≠ 0` for all `i ∉ σ` is free, over every commutative ring `R`, with a basis that
consists of the classes of the words `∏ u i`, `i ∈ α`, for the subsets `α` of the complement of `σ`.

## Main definitions and statements

* `TopComb.MomentAngleTor.wordClass`: the classes.
* `TopComb.MomentAngleTor.exists_eq_sum_wordClass`,
  `TopComb.MomentAngleTor.eq_zero_of_sum_wordClass_eq_zero`: they are a basis.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Finset DirectSum

namespace TopComb.MomentAngleTor

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The restriction of cochains of `ℂ^ι` to `openPart σ`. -/
abbrev openRes (σ : Finset ι) : CochRing R (Affine ι) →ₐ[R]
    CochRing R (TopCat.of (openPart σ)) := cochMap (subIncl (X := Affine ι) (openPart σ))

/-- The sorted word with the letters `v i` for `i ∈ ρ` and `u i` for `i ∈ J ∖ ρ`. -/
def sortedWord (J ρ : Finset ι) : CochRing R (Affine ι) := (letters R ι).word (J.sort (· ≤ ·)) ρ

omit [Fintype ι] in
theorem cochD_sortedWord (J ρ : Finset ι) :
    cochD (sortedWord R J ρ) = famDiff R J (sortedWord R J) ρ := by
  have h := (letters R ι).d_word (J.sort_nodup (· ≤ ·)) ρ
  rwa [Finset.sort_toFinset] at h

omit [Fintype ι] [LinearOrder ι] in
/-- A cochain that is killed by the restriction to `x i ≠ 0` vanishes on the open sets `openPart σ`
for `i ∉ σ`. -/
theorem openRes_eq_zero {σ : Finset ι} {i : ι} (hi : i ∉ σ) {a : CochRing R (Affine ι)}
    (ha : (letters R ι).π i a = 0) : openRes R σ a = 0 := by
  have h : subIncl (X := Affine ι) (openPart σ) =
      TopCat.ofHom (ContinuousMap.inclusion (s := openPart σ) (t := coordNe i)
        fun _ hx => hx i hi) ≫
        subIncl (X := Affine ι) (coordNe i) := rfl
  have ha' : cochMap (subIncl (X := Affine ι) (coordNe i)) a = 0 := ha
  rw [openRes, h, cochMap_comp, ha', map_zero]

omit [Fintype ι] in
theorem openRes_sortedWord {σ J ρ : Finset ι} (hJ : ρ ⊆ J) (h : ¬ ρ ⊆ σ) :
    openRes R σ (sortedWord R J ρ) = 0 := by
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
  exact openRes_eq_zero R hi' ((letters R ι).π_word ((Finset.mem_sort _).mpr (hJ hi)) hi)

omit [Fintype ι] in
theorem cochD_openRes_sortedWord {σ α : Finset ι} (h : Disjoint α σ) :
    cochD (openRes R σ (sortedWord R α ∅)) = 0 := by
  rw [← cochMap_cochD, cochD_sortedWord, famDiff, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [sdiff_empty] at hi
  rw [map_smul, openRes_sortedWord, smul_zero]
  · simpa using hi
  · simpa using Finset.disjoint_left.mp h hi

/-- The class of the word of a set `α` that is disjoint from `σ`. -/
def wordClass (σ α : Finset ι) : CohomologyRing R (TopCat.of (openPart σ)) :=
  cohClass (openRes R σ (sortedWord R α ∅))

omit [Fintype ι] in
theorem cohomologyRingMap_wordClass {σ τ α : Finset ι} (h : σ ⊆ τ) (hα : Disjoint α τ) :
    cohomologyRingMap (openPartIncl h) (wordClass R τ α) = wordClass R σ α := by
  rw [wordClass, cohomologyRingMap_cohClass _ (cochD_openRes_sortedWord R hα), ← cochMap_comp]
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem cohClass_letterU {σ : Finset ι} {i : ι} (hi : i ∉ σ) :
    cochD (openRes R σ (cochOf 1 (letterU R i))) = 0 ∧
    cohClass (openRes R σ (cochOf 1 (letterU R i))) = cohomologyOf 1 (coordClass R hi) := by
  have e : openRes R σ (cochOf 1 (letterU R i)) =
      cochOf 1 (cochPull (openCoord hi) 1 (puncturedCocycle R)) := by
    rw [openRes, cochMap_of, cochPull_letterU R _ i (openCoord hi) fun _ => rfl]
  have hd : cochDeg 1 (cochPull (openCoord hi) 1 (puncturedCocycle R)) = 0 := by
    rw [← cochPull_cochDeg, cochDeg_puncturedCocycle, map_zero]
  rw [e]
  refine ⟨cochD_of_eq_zero hd, (cohClass_of _ hd).trans (congrArg _ ?_)⟩
  rw [coordClass, ← cochClass_puncturedCocycle, cohomologyMap_cochClass]

omit [Fintype ι] in
theorem wordClass_insert {σ α : Finset ι} {i : ι} (hi : i ∉ σ) (hα : Disjoint α σ)
    (h : ∀ j ∈ α, i < j) : wordClass R σ (insert i α) =
      cohomologyOf 1 (coordClass R hi) * wordClass R σ α := by
  have e : sortedWord R (insert i α) ∅ = cochOf 1 (letterU R i) * sortedWord R α ∅ := by
    have hi' : i ∉ α := fun h' => lt_irrefl i (h i h')
    rw [sortedWord, Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le) hi',
      LetterSystem.word_cons, consFam_of_notMem _ _ _ (notMem_empty i), sdiff_empty,
      Finset.sort_toFinset]
    have hl : low R i α = 1 := by
      rw [low, filter_eq_empty_iff.mpr fun j hj => (h j hj).not_gt, card_empty, pow_zero]
    rw [hl, one_smul]
    rfl
  obtain ⟨h₁, h₂⟩ := cohClass_letterU R hi
  rw [wordClass, e, map_mul, cohClass_mul h₁ (cochD_openRes_sortedWord R hα), h₂]
  rfl

/-! ### Products with a class of degree one -/

variable {R} in
theorem cohomologyOf_one_mul_apply {X : TopCat.{0}} (a : CohomologyGroup R X 1)
    (y : CohomologyRing R X) (q : ℕ) :
    (cohomologyOf 1 a * y) (1 + q) = cohomologyCup rfl a (y q) := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of p b =>
    change (cohomologyOf 1 a * cohomologyOf p b) (1 + q) = cohomologyCup rfl a (cohomologyOf p b q)
    rw [cohomologyOf_mul rfl]
    by_cases h : p = q
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      exact (map_zero _).symm.trans
        (congrArg _ (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).symm)
  | add y y' h h' =>
    rw [mul_add, DirectSum.add_apply, h, h', DirectSum.add_apply, map_add]

variable {R} in
theorem cohomologyOf_one_mul_apply_zero {X : TopCat.{0}} (a : CohomologyGroup R X 1)
    (y : CohomologyRing R X) : (cohomologyOf 1 a * y) 0 = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply]
  | of p b =>
    change (cohomologyOf 1 a * cohomologyOf p b) 0 = 0
    rw [cohomologyOf_mul rfl]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add y y' h h' => rw [mul_add, DirectSum.add_apply, h, h', add_zero]

section Step

variable {σ : Finset ι} {i : ι} (hi : i ∉ σ)

omit [Fintype ι] in
theorem exists_eq_add_mul (z : CohomologyRing R (TopCat.of (openPart σ))) : ∃ b c, z =
    cohomologyRingMap (openPartIncl (Finset.subset_insert i σ)) b +
      cohomologyOf 1 (coordClass R hi) *
        cohomologyRingMap (openPartIncl (Finset.subset_insert i σ)) c := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, mul_zero, add_zero]⟩
  | of n z =>
    cases n with
    | zero =>
      obtain ⟨b, rfl⟩ := (bijective_cohomologyMap_openPartIncl_zero R
        (Finset.subset_insert i σ)).2 z
      exact ⟨cohomologyOf 0 b, 0, by rw [map_zero, mul_zero, add_zero, cohomologyRingMap_of]; rfl⟩
    | succ q =>
      obtain ⟨b, c, rfl⟩ := exists_eq_add_cup_coordClass R hi (add_comm 1 q) z
      refine ⟨cohomologyOf (q + 1) b, cohomologyOf q c, ?_⟩
      rw [cohomologyRingMap_of, cohomologyRingMap_of, cohomologyOf_mul (add_comm 1 q), ← map_add]
      rfl
  | add y z hy hz =>
    obtain ⟨b, c, rfl⟩ := hy
    obtain ⟨b', c', rfl⟩ := hz
    refine ⟨b + b', c + c', ?_⟩
    rw [map_add, map_add, mul_add]
    abel

omit [Fintype ι] in
theorem eq_zero_of_add_mul_eq_zero {b c : CohomologyRing R (TopCat.of (openPart (insert i σ)))}
    (h : cohomologyRingMap (openPartIncl (Finset.subset_insert i σ)) b +
      cohomologyOf 1 (coordClass R hi) *
        cohomologyRingMap (openPartIncl (Finset.subset_insert i σ)) c = 0) : b = 0 ∧ c = 0 := by
  have key (q : ℕ) : b (1 + q) = 0 ∧ c q = 0 := by
    refine eq_zero_of_add_cup_coordClass_eq_zero R hi rfl ?_
    have := congrArg (fun z : CohomologyRing R (TopCat.of (openPart σ)) => z (1 + q)) h
    simp only [DirectSum.add_apply, DirectSum.zero_apply] at this
    rwa [cohomologyOf_one_mul_apply, cohomologyRingMap_apply, cohomologyRingMap_apply] at this
  refine ⟨DFinsupp.ext fun n => ?_, DFinsupp.ext fun q => (key q).2⟩
  cases n with
  | zero =>
    apply (bijective_cohomologyMap_openPartIncl_zero R (Finset.subset_insert i σ)).1
    have := congrArg (fun z : CohomologyRing R (TopCat.of (openPart σ)) => z 0) h
    simp only [DirectSum.add_apply, DirectSum.zero_apply] at this
    rw [cohomologyOf_one_mul_apply_zero, add_zero, cohomologyRingMap_apply] at this
    exact this.trans (map_zero _).symm
  | succ n =>
    have := (key n).1
    rwa [add_comm] at this

end Step

/-! ### The basis -/

omit [LinearOrder ι] in
theorem openPart_univ : openPart (univ : Finset ι) = Set.univ :=
  Set.eq_univ_of_forall fun _ i hi => absurd (mem_univ i) hi

/-- **The classes of the words are a basis of the cohomology of `openPart σ`.** -/
theorem basis_wordClass (σ : Finset ι) :
    (∀ z, ∃ r : Finset ι → R, z = ∑ α ∈ σᶜ.powerset, r α • wordClass R σ α) ∧
    ∀ r : Finset ι → R, ∑ α ∈ σᶜ.powerset, r α • wordClass R σ α = 0 →
      ∀ α ∈ σᶜ.powerset, r α = 0 := by
  induction h : #σᶜ generalizing σ with
  | zero =>
    have hσ : σ = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at h
    subst hσ
    have hc : ContractibleSpace (openPart (univ : Finset ι)) := by
      rw [openPart_univ]
      exact (Homeomorph.Set.univ (ι → ℂ)).contractibleSpace_iff.mpr inferInstance
    have h₁ : wordClass R (univ : Finset ι) ∅ = 1 := by
      rw [wordClass, sortedWord, Finset.sort_empty, LetterSystem.word_nil, map_one, cohClass_one]
    have x : openPart (univ : Finset ι) := PathConnectedSpace.nonempty.some
    simp only [compl_univ, powerset_empty, sum_singleton, h₁, mem_singleton, forall_eq]
    constructor
    · intro z
      refine ⟨fun _ => singularCohomologyZeroEval
        (X := TopCat.of (openPart (univ : Finset ι))) x (z 0), DFinsupp.ext fun n => ?_⟩
      cases n with
      | zero =>
        refine (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
          (X := TopCat.of (openPart (univ : Finset ι))) x (z 0)).trans ?_
        exact (congrArg _ (DirectSum.of_eq_same (β := CohomologyGroup R
          (TopCat.of (openPart (univ : Finset ι)))) 0 cohomologyOne).symm)
      | succ n =>
        have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
          (ModuleCat.of R R) R (ModuleCat.of R R) (TopCat.of (openPart (univ : Finset ι)))
            (Nat.succ_ne_zero n))
        exact Subsingleton.elim _ _
    · intro r hr
      have h₀ := congrArg (fun z : CohomologyRing R (TopCat.of (openPart (univ : Finset ι))) =>
        singularCohomologyZeroEval (X := TopCat.of (openPart (univ : Finset ι))) x (z 0)) hr
      have h₂ : (r ∅ • (1 : CohomologyRing R (TopCat.of (openPart (univ : Finset ι))))) 0 =
          r ∅ • TopCat.singularCohomologyZeroOne _ :=
        congrArg (r ∅ • ·) (DirectSum.of_eq_same (β := CohomologyGroup R
          (TopCat.of (openPart (univ : Finset ι)))) 0 cohomologyOne)
      dsimp only at h₀
      rw [h₂, map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne, DirectSum.zero_apply,
        map_zero, smul_eq_mul, mul_one] at h₀
      exact h₀
  | succ n ih =>
    have hne : σᶜ.Nonempty := card_pos.mp (by omega)
    set i := σᶜ.min' hne with hidef
    have hi : i ∉ σ := mem_compl.mp (min'_mem _ hne)
    have hc : σᶜ = insert i (insert i σ)ᶜ := by
      ext j
      simp only [mem_compl, mem_insert, not_or]
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj]
    have hi' : i ∉ (insert i σ)ᶜ := by simp
    have hcard : #(insert i σ)ᶜ = n := by
      rw [hc, card_insert_of_notMem hi'] at h
      omega
    obtain ⟨ih₁, ih₂⟩ := ih (insert i σ) hcard
    have hdis {α : Finset ι} (hα : α ∈ (insert i σ)ᶜ.powerset) : Disjoint α (insert i σ) :=
      disjoint_compl_left.mono_left (mem_powerset.mp hα)
    have hdis' {α : Finset ι} (hα : α ∈ (insert i σ)ᶜ.powerset) : Disjoint α σ :=
      (hdis hα).mono_right (subset_insert i σ)
    have hlt {α : Finset ι} (hα : α ∈ (insert i σ)ᶜ.powerset) (j : ι) (hj : j ∈ α) : i < j := by
      have hj' := mem_powerset.mp hα hj
      refine lt_of_le_of_ne (min'_le _ _ ?_) fun e => hi' (e ▸ hj')
      rw [hc]
      exact mem_insert_of_mem hj'
    -- the sums over the subsets with and without `i`
    have key (r : Finset ι → R) : ∑ α ∈ σᶜ.powerset, r α • wordClass R σ α =
        cohomologyRingMap (openPartIncl (Finset.subset_insert i σ))
          (∑ α ∈ (insert i σ)ᶜ.powerset, r α • wordClass R (insert i σ) α) +
        cohomologyOf 1 (coordClass R hi) *
          cohomologyRingMap (openPartIncl (Finset.subset_insert i σ))
            (∑ α ∈ (insert i σ)ᶜ.powerset, r (insert i α) • wordClass R (insert i σ) α) := by
      rw [hc, sum_powerset_insert hi', map_sum, map_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun α hα => ?_) (sum_congr rfl fun α hα => ?_)
      · rw [map_smul, cohomologyRingMap_wordClass R _ (hdis hα)]
      · rw [map_smul, cohomologyRingMap_wordClass R _ (hdis hα), mul_smul_comm,
          wordClass_insert R hi (hdis' hα) (hlt hα)]
    constructor
    · intro z
      obtain ⟨b, c, rfl⟩ := exists_eq_add_mul R hi z
      obtain ⟨r, rfl⟩ := ih₁ b
      obtain ⟨s, rfl⟩ := ih₁ c
      refine ⟨fun α => if i ∈ α then s (α.erase i) else r α, ?_⟩
      rw [key]
      have hn {α : Finset ι} (hα : α ∈ (insert i σ)ᶜ.powerset) : i ∉ α :=
        fun h => hi' (mem_powerset.mp hα h)
      congr 2
      · exact sum_congr rfl fun α hα => by rw [ite_eq_right (hn hα)]
      · congr 1
        exact sum_congr rfl fun α hα => by
          rw [ite_eq_left (mem_insert_self i α), erase_insert (hn hα)]
    · intro r hr α hα
      rw [key] at hr
      obtain ⟨h₁, h₂⟩ := eq_zero_of_add_mul_eq_zero R hi hr
      have h₁' := ih₂ _ h₁
      have h₂' := ih₂ (fun α => r (insert i α)) h₂
      rw [hc] at hα
      by_cases hiα : i ∈ α
      · have := h₂' (α.erase i) (mem_powerset.mpr fun j hj =>
          (mem_insert.mp (mem_powerset.mp hα (mem_of_mem_erase hj))).resolve_left
            (ne_of_mem_erase hj))
        rwa [insert_erase hiα] at this
      · exact h₁' α (mem_powerset.mpr fun j hj =>
          (mem_insert.mp (mem_powerset.mp hα hj)).resolve_left fun e => hiα (e ▸ hj))

end TopComb.MomentAngleTor
