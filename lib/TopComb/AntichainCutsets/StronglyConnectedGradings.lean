module

public import TopComb.AntichainCutsets.Gradings

/-!
# Discrete strongly connected posets are graded

* `IsStronglyConnected.ncard_sdiff_eq`: for two maximal chains `m`, `n` of a strongly connected
  poset, `m \ n` and `n \ m` have the same finite number of elements.
* `isGraded_Icc_of_isStronglyConnected`: the intervals of a discrete poset that is strongly
  connected, locally strongly connected or pairwise-locally strongly connected are graded and have
  finite height.
* `IsStronglyConnected.exists_isGrading`, `IsPairwiseLocallyStronglyConnected.exists_isGrading`:
  the poset has a grading with values in a set of integers, in the first and in the third case.
* `IsStronglyConnected.exists_isGrading_forall_iff`,
  `IsPairwiseLocallyStronglyConnected.exists_isGrading_forall_iff`: **the antichain cutsets of a
  discrete strongly connected poset are exactly the level sets** (S. Foldes and R. Woodroofe).
* `IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff_of_covBy`: the level sets in terms of a
  function that increases by one in covering relations.

For strongly connected posets without common bounds the value of the grading at `y` is the relative
number of elements of `{z ∈ D | z < y}` and `{z ∈ C | z < x₀}`, where `C` is a fixed maximal chain
with an element `x₀`, and `D` is any maximal chain that contains `y`.

## References

* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {P : Type*} [PartialOrder P] {a b x y z : P} {A c d C D D' S : Set P}

/-- **Differences of maximal chains.** If `m` and `n` are maximal chains in a strongly connected
poset, then `m \ n` and `n \ m` have the same finite cardinality. Lemma 7 of arXiv:1109.5705. -/
theorem IsStronglyConnected.ncard_sdiff_eq (h : IsStronglyConnected P) {m n : Set P}
    (hm : IsMaxChain (· ≤ ·) m) (hn : IsMaxChain (· ≤ ·) n) :
    (m \ n).Finite ∧ (n \ m).Finite ∧ (m \ n).ncard = (n \ m).ncard :=
  (isStronglyConnected_iff.1 h).ncard_diff_eq (isAntichain_maxChainsIn univ)
    (mem_maxChainsIn_univ.2 hm) (mem_maxChainsIn_univ.2 hn)

/-- Let every interval lie in a set whose maximal chains have finite differences of the same size.
Then one finite maximal chain of an interval determines the size of all of them. -/
theorem hasUniformChains_of_sdiff (hd : IsDiscretePoset P)
    (h : ∀ a b : P, a ≤ b → ∃ S, Icc a b ⊆ S ∧ ∀ c ∈ maxChainsIn S, ∀ d ∈ maxChainsIn S,
      (c \ d).Finite ∧ (c \ d).ncard = (d \ c).ncard) : HasUniformChains P := by
  intro a b hab
  obtain ⟨S, h, hS⟩ := h a b hab
  obtain ⟨d, hd, hfin⟩ := hd.exists_finite hab
  obtain ⟨E, hE, ha, hb⟩ := exists_maxChainsIn_pair hab (h (left_mem_Icc.2 hab))
    (h (right_mem_Icc.2 hab))
  refine ⟨d.ncard, fun c hc => ?_⟩
  have := hS _ (replaceIcc_mem_maxChainsIn hE ha hb hab h hc) _
    (replaceIcc_mem_maxChainsIn hE ha hb hab h hd)
  rw [replaceIcc_sdiff hab hc hd, replaceIcc_sdiff hab hd hc] at this
  have hcfin : c.Finite := (this.1.union hfin).subset fun x hx =>
    (em (x ∈ d)).elim .inr fun h => .inl ⟨hx, h⟩
  exact ⟨hcfin, (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hcfin hfin).2 this.2⟩

theorem hasUniformChains_of_isExchangeConnected (hd : IsDiscretePoset P)
    (h : ∀ a b : P, a ≤ b → ∃ S, Icc a b ⊆ S ∧ IsExchangeConnected (maxChainsIn S)) :
    HasUniformChains P :=
  hasUniformChains_of_sdiff hd fun a b hab => (h a b hab).imp fun S hS => ⟨hS.1, fun _ hc _ hd =>
    (hS.2.ncard_diff_eq (isAntichain_maxChainsIn S) hc hd).imp_right And.right⟩

theorem IsStronglyConnected.hasUniformChains (h : IsStronglyConnected P) (hd : IsDiscretePoset P) :
    HasUniformChains P :=
  hasUniformChains_of_isExchangeConnected hd fun _ _ _ =>
    ⟨univ, subset_univ _, isStronglyConnected_iff.1 h⟩

theorem IsPairwiseLocallyStronglyConnected.hasUniformChains
    (h : IsPairwiseLocallyStronglyConnected P) (hd : IsDiscretePoset P) : HasUniformChains P := by
  refine hasUniformChains_of_isExchangeConnected hd fun a b _ => ?_
  obtain ⟨u, v, ha, hb, h'⟩ := h a b
  exact ⟨Icc u v, Icc_subset_Icc ha.1 hb.2, isStronglyConnected_coe_iff.1 h'⟩

/-- **Intervals of discrete strongly connected posets.** If a discrete poset is strongly connected,
locally strongly connected or pairwise-locally strongly connected, then every interval is graded
and has finite height. Corollary 8 of arXiv:1109.5705. -/
theorem isGraded_Icc_of_isStronglyConnected (hd : IsDiscretePoset P)
    (h : IsStronglyConnected P ∨ IsLocallyStronglyConnected P ∨
      IsPairwiseLocallyStronglyConnected P) (hab : a ≤ b) :
    IsGraded (Icc a b) ∧ HasFiniteHeight (Icc a b) := by
  have hU : HasUniformChains P := by
    rcases h with h | h | h
    · exact h.hasUniformChains hd
    · exact hasUniformChains_of_isExchangeConnected hd fun a b hab =>
        ⟨_, Subset.rfl, isStronglyConnected_coe_iff.1 (h a b hab)⟩
    · exact h.hasUniformChains hd
  exact ⟨hU.isGraded_Icc hab, hU.hasFiniteHeight_Icc hab⟩

/-! ### Gradings -/

theorem IsPairwiseLocallyStronglyConnected.exists_le (h : IsPairwiseLocallyStronglyConnected P)
    (x y : P) : ∃ a, a ≤ x ∧ a ≤ y := by
  obtain ⟨a, b, hx, hy, -⟩ := h x y
  exact ⟨a, hx.1, hy.1⟩

theorem IsPairwiseLocallyStronglyConnected.exists_ge (h : IsPairwiseLocallyStronglyConnected P)
    (x y : P) : ∃ b, x ≤ b ∧ y ≤ b := by
  obtain ⟨a, b, hx, hy, -⟩ := h x y
  exact ⟨b, hx.2, hy.2⟩

/-- A discrete pairwise-locally strongly connected poset has an `R`-grading for a set `R` of
integers. The second case of Corollary 10 of arXiv:1109.5705. -/
theorem IsPairwiseLocallyStronglyConnected.exists_isGrading
    (h : IsPairwiseLocallyStronglyConnected P) (hd : IsDiscretePoset P) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ :=
  exists_isGrading_of_hasUniformChains (h.hasUniformChains hd) h.exists_le h.exists_ge

section Index

variable (h : IsStronglyConnected P) (hU : HasUniformChains P)

include hU in
theorem finite_inter_Icc (hD : D ∈ maxChainsIn univ) (x y : P) : (D ∩ Icc x y).Finite := by
  by_cases hxy : x ≤ y
  · obtain ⟨c, hc, hDc⟩ := exists_subset_maxChainsIn (hD.2.1.mono inter_subset_left)
      (inter_subset_right (s := D) (t := Icc x y))
    exact ((hU x y hxy).choose_spec c hc).1.subset hDc
  · rw [Icc_eq_empty hxy, inter_empty]
    exact finite_empty

include h hU in
/-- The parts of two maximal chains below two of their elements have a finite symmetric
difference. -/
theorem finite_symmDiff_inter_Iio (hC : C ∈ maxChainsIn univ) (hD : D ∈ maxChainsIn univ)
    (hx : x ∈ C) (hy : y ∈ D) : (symmDiff (C ∩ Iio x) (D ∩ Iio y)).Finite := by
  have hfin := ((isStronglyConnected_iff.1 h).relCard_eq_zero (isAntichain_maxChainsIn univ)
    hC hD).1
  refine (hfin.union ((finite_inter_Icc hU hD y x).union (finite_inter_Icc hU hC x y))).subset ?_
  rintro z (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
  · by_cases hz : z ∈ D
    · refine .inr (.inl ⟨hz, ?_, le_of_lt h₂⟩)
      exact (hD.2.1.total hz hy).elim (fun h => (eq_of_le_of_not_lt h fun h' => h₃ ⟨hz, h'⟩).ge) id
    · exact .inl (.inl ⟨h₁, hz⟩)
  · by_cases hz : z ∈ C
    · refine .inr (.inr ⟨hz, ?_, le_of_lt h₂⟩)
      exact (hC.2.1.total hz hx).elim (fun h => (eq_of_le_of_not_lt h fun h' => h₃ ⟨hz, h'⟩).ge) id
    · exact .inl (.inr ⟨h₁, hz⟩)

include h in
/-- The part below `y` has the same relative size in all maximal chains that contain `y`. -/
theorem relCard_inter_Iio_eq_zero (hD : D ∈ maxChainsIn univ) (hD' : D' ∈ maxChainsIn univ)
    (hy : y ∈ D) (hy' : y ∈ D') : relCard (D ∩ Iio y) (D' ∩ Iio y) = 0 := by
  rw [← ((isStronglyConnected_iff.1 h).relCard_eq_zero (isAntichain_maxChainsIn univ)
    (glue_mem_maxChainsIn hD hD' hy hy') hD').2]
  apply relCard_eq_of_diff_eq
  · ext z
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨.inl ⟨h₁, le_of_lt h₂⟩, fun h => h₃ ⟨h, h₂⟩⟩
    · rintro ⟨⟨h₁, h₂⟩ | h₁, h₃⟩
      · exact ⟨⟨h₁, lt_of_le_of_ne h₂ (by rintro rfl; exact h₃ hy')⟩, fun h => h₃ h.1⟩
      · exact absurd h₁.1 h₃
  · ext z
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨h₁, ?_⟩
      rintro (h | h)
      · exact h₃ ⟨h.1, h₂⟩
      · exact absurd h₂ (not_lt_of_ge h.2)
    · rintro ⟨h₁, h₂⟩
      have h₃ : ¬ y ≤ z := fun h => h₂ (.inr ⟨h₁, h⟩)
      have h₄ := (hD'.2.1.total h₁ hy').resolve_right h₃
      exact ⟨⟨h₁, lt_of_le_not_ge h₄ h₃⟩, fun h => h₂ (.inl ⟨h.1, h₄⟩)⟩

include h hU in
/-- For a maximal element `d` of a maximal chain, no other element has a larger relative number of
elements below it. -/
theorem relCard_inter_Iio_nonpos (hC : C ∈ maxChainsIn univ) (hD : D ∈ maxChainsIn univ)
    (hx : x ∈ C) (hy : y ∈ D) (hmax : IsMax y) : relCard (C ∩ Iio x) (D ∩ Iio y) ≤ 0 := by
  have hD' : D \ (D ∩ Iio y) = {y} := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · have h₁ : z ≤ y := (hD.2.1.total hz.1 hy).elim id fun h => hmax h
      exact eq_of_le_of_not_lt h₁ fun h' => hz.2 ⟨hz.1, h'⟩
    · rintro rfl
      exact ⟨hy, fun h => lt_irrefl z h.2⟩
  obtain ⟨h₁, h₂⟩ := (isStronglyConnected_iff.1 h).relCard_eq_zero (isAntichain_maxChainsIn univ)
    hC hD
  have h₃ : (symmDiff D (D ∩ Iio y)).Finite := by
    rw [symmDiff_of_ge inter_subset_left, hD']
    exact finite_singleton y
  have h₄ : (symmDiff (C ∩ Iio x) C).Finite :=
    finite_symmDiff_trans (finite_symmDiff_inter_Iio h hU hC hD hx hy)
      (finite_symmDiff_trans (symmDiff_comm D _ ▸ h₃) (symmDiff_comm C D ▸ h₁))
  rw [← relCard_add (finite_symmDiff_trans h₄ h₁) h₃, ← relCard_add h₄ h₁, h₂,
    relCard_of_subset inter_subset_left, hD', ncard_singleton, ← relCard_neg,
    relCard_of_subset inter_subset_left]
  have : 0 < (C \ (C ∩ Iio x)).ncard := by
    refine (ncard_pos ?_).2 ⟨x, hx, fun h => lt_irrefl x h.2⟩
    rwa [symmDiff_of_le inter_subset_left] at h₄
  omega

end Index

/-- **Discrete strongly connected posets are graded.** Such a poset has an `R`-grading for a set `R`
of integers. The first case of Corollary 10 of arXiv:1109.5705. -/
theorem IsStronglyConnected.exists_isGrading (h : IsStronglyConnected P) (hd : IsDiscretePoset P) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ := by
  have hU := h.hasUniformChains hd
  rcases isEmpty_or_nonempty P with hP | ⟨⟨x₀⟩⟩
  · exact exists_isGrading_of_hasUniformChains hU hP.elim hP.elim
  have hex (y : P) : ∃ D ∈ maxChainsIn (univ : Set P), y ∈ D := by
    obtain ⟨D, hD, hy, -⟩ := exists_maxChainsIn_pair (le_refl y) (mem_univ y) (mem_univ y)
    exact ⟨D, hD, hy⟩
  choose D hD hyD using hex
  let ρ (y : P) : ℤ := relCard (D y ∩ Iio y) (D x₀ ∩ Iio x₀)
  have hρ {E E' : Set P} {x y : P} (hE : E ∈ maxChainsIn univ) (hx : x ∈ E)
      (hE' : E' ∈ maxChainsIn univ) (hy : y ∈ E') :
      ρ y - ρ x = relCard (E' ∩ Iio y) (E ∩ Iio x) := by
    have hf {A B : Set P} {u v : P} (hA : A ∈ maxChainsIn univ) (hB : B ∈ maxChainsIn univ)
      (hu : u ∈ A) (hv : v ∈ B) := finite_symmDiff_inter_Iio h hU hA hB hu hv
    have e₁ := relCard_add (hf hE' (hD y) hy (hyD y)) (hf (hD y) (hD x₀) (hyD y) (hyD x₀))
    have e₂ := relCard_add (hf hE (hD x) hx (hyD x)) (hf (hD x) (hD x₀) (hyD x) (hyD x₀))
    have e₃ := relCard_add (hf hE' hE hy hx) (hf hE (hD x₀) hx (hyD x₀))
    rw [relCard_inter_Iio_eq_zero h hE' (hD y) hy (hyD y)] at e₁
    rw [relCard_inter_Iio_eq_zero h hE (hD x) hx (hyD x)] at e₂
    change relCard (D y ∩ Iio y) (D x₀ ∩ Iio x₀) - relCard (D x ∩ Iio x) (D x₀ ∩ Iio x₀) = _
    omega
  refine ⟨range ρ, rangeFactorization ρ, isGrading_rangeFactorization hd (fun x y hxy => ?_)
    (fun x y hx => ?_) fun x y hx => ?_⟩
  · obtain ⟨E, hE, hx, hy⟩ := exists_maxChainsIn_pair hxy.le (mem_univ x) (mem_univ y)
    have e : (E ∩ Iio y) \ (E ∩ Iio x) = {x} := by
      ext z
      refine ⟨fun hz => ?_, ?_⟩
      · have h₁ : x ≤ z := (hE.2.1.total hz.1.1 hx).elim
          (fun h => (eq_of_le_of_not_lt h fun h' => hz.2 ⟨hz.1.1, h'⟩).ge) id
        exact (h₁.eq_or_lt.resolve_right fun h' => hxy.2 h' hz.1.2).symm
      · rintro rfl
        exact ⟨⟨hx, hxy.lt⟩, fun h => lt_irrefl z h.2⟩
    have := hρ hE hx hE hy
    rw [relCard_of_subset (inter_subset_inter_right E (Iio_subset_Iio hxy.le)), e,
      ncard_singleton] at this
    omega
  · have := relCard_inter_Iio_nonpos h hU (hD y) (hD x) (hyD y) (hyD x) hx
    rw [← hρ (hD x) (hyD x) (hD y) (hyD y)] at this
    omega
  · have e : D x ∩ Iio x = ∅ := by
      ext z
      exact ⟨fun hz => hx.not_lt hz.2, False.elim⟩
    have := hρ (hD x) (hyD x) (hD y) (hyD y)
    rw [e, relCard_of_subset (empty_subset _)] at this
    omega

/-! ### Antichain cutsets and level sets -/

/-- **Antichain cutsets of discrete strongly connected posets.** A discrete strongly connected poset
has a grading with values in a set of integers, and its antichain cutsets are exactly the level
sets. Theorem 2 of arXiv:1109.5705. For all other gradings with values in a total order see
`IsStronglyConnected.isAntichainCutset_iff`. -/
theorem IsStronglyConnected.exists_isGrading_forall_iff (h : IsStronglyConnected P)
    (hd : IsDiscretePoset P) : ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ ∧
      ∀ A : Set P, IsAntichainCutset A ↔ IsLevelSet ρ A := by
  obtain ⟨R, ρ, hρ⟩ := h.exists_isGrading hd
  exact ⟨R, ρ, hρ, fun A => h.isAntichainCutset_iff hρ⟩

/-- A discrete pairwise-locally strongly connected poset has a grading with values in a set of
integers, and its antichain cutsets are exactly the level sets. -/
theorem IsPairwiseLocallyStronglyConnected.exists_isGrading_forall_iff
    (h : IsPairwiseLocallyStronglyConnected P) (hd : IsDiscretePoset P) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ ∧
      ∀ A : Set P, IsAntichainCutset A ↔ IsLevelSet ρ A := by
  obtain ⟨R, ρ, hρ⟩ := h.exists_isGrading hd
  exact ⟨R, ρ, hρ, fun A => h.isAntichainCutset_iff hρ⟩

/-- Let `ρ` be a strictly monotone function on a pairwise-locally strongly connected poset with
`ρ y = ρ x + 1` if `y` covers `x`. Then the antichain cutsets are exactly the nonempty fibres of
`ρ`. -/
theorem IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff_of_covBy
    (h : IsPairwiseLocallyStronglyConnected P) {ρ : P → ℕ} (hm : StrictMono ρ)
    (hρ : ∀ x y, x ⋖ y → ρ y = ρ x + 1) : IsAntichainCutset A ↔ ∃ x, A = {y | ρ y = ρ x} := by
  have hd := isDiscretePoset_of_hasFiniteHeight fun a b _ =>
    hasFiniteHeight_Icc_of_strictMono hm a b
  have hρ' (x y : P) (hxy : x ⋖ y) : (ρ y : ℤ) = ρ x + 1 := by rw [hρ x y hxy]; rfl
  have hmono : Monotone fun x => (ρ x : ℤ) := fun _ _ h => Int.ofNat_le.2 (hm.monotone h)
  have hgr := isGrading_rangeFactorization (ρ := fun x => (ρ x : ℤ)) hd hρ' (fun x y hx => by
    obtain ⟨b, h₁, h₂⟩ := h.exists_ge x y
    exact hmono (h₂.trans (hx h₁))) fun x y hx => by
    obtain ⟨b, h₁, h₂⟩ := h.exists_le x y
    exact hmono ((hx h₁).trans h₂)
  have key (x y : P) : rangeFactorization (fun x => (ρ x : ℤ)) y = ⟨ρ x, x, rfl⟩ ↔ ρ y = ρ x :=
    Subtype.ext_iff.trans Nat.cast_inj
  rw [h.isAntichainCutset_iff hgr]
  refine ⟨fun ⟨_, ⟨_, x, rfl⟩, hA⟩ => ⟨x, hA.trans (Set.ext (key x))⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact ⟨⟨x, rfl⟩, ⟨_, x, rfl⟩, Set.ext fun y => (key x y).symm⟩

end TopComb.AntichainCutsets
