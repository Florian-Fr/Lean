module

public import Mathlib.Data.Fin.Tuple.Sort
public import TopComb.CohenMacaulay.Shellable
public import TopComb.PosetHomology.RankSelection
public import TopComb.Shelling.BooleanLattice

/-!
# Rank-selected subposets of the Boolean lattice and descent sets

A permutation `σ` of `{0, …, n - 1}`, written as the word `σ(0), …, σ(n - 1)`, has a descent at the
position `i` with `0 < i < n` if `σ(i - 1) > σ(i)`.

* `TopComb.descentSet σ`: the set of the positions of the descents.
* `TopComb.ncard_rankChains_card`: the chains of subsets of `Fin n` with the set `T` of
  cardinalities correspond to the permutations with descent set contained in `T`.
* `TopComb.sum_neg_one_pow_ncard_rankChains_card`: the alternating sum of these numbers for the
  subsets `T` of `S` is the number `β(S)` of the permutations with descent set `S`.
* `TopComb.finrank_booleanRankSelected`: **the homology of the rank-selected Boolean lattice.** Let
  `S ⊆ {0, …, n}` have `d + 1` elements. The dimension of the reduced homology in degree `d` of the
  poset of the subsets of `Fin n` with cardinality in `S` is `β(S)`.
* `TopComb.character_booleanRankSelected`: the character of the symmetric group on this homology.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1: the sections on descents and on
  rank-selected subposets.
* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.SetChain TopComb.Nerve

namespace TopComb

variable {n : ℕ}

/-! ### Descent sets -/

/-- The descent set of the permutation `σ`: the positions `i` with `0 < i < n` and
`σ(i - 1) > σ(i)`. -/
def descentSet (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (range (n + 1)).filter fun i => ∃ (h : i < n) (_ : 0 < i), σ ⟨i, h⟩ < σ ⟨i - 1, by omega⟩

theorem mem_descentSet {σ : Equiv.Perm (Fin n)} {i : ℕ} :
    i ∈ descentSet σ ↔ ∃ (h : i < n) (_ : 0 < i), σ ⟨i, h⟩ < σ ⟨i - 1, by omega⟩ := by
  rw [descentSet, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, -⟩
  omega

/-- If no descent is in the interval between `i` and `j`, then `σ` increases from `i` to `j`. -/
theorem lt_of_forall_notMem_descentSet {σ : Equiv.Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (h : ∀ t : ℕ, (i : ℕ) < t → t ≤ j → t ∉ descentSet σ) : σ i < σ j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hstep : σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩ := by
      have h' := h (j + 1) hij le_rfl
      rw [mem_descentSet] at h'
      push Not at h'
      refine (h' hj (Nat.succ_pos j)).lt_of_ne fun h'' => ?_
      have := congrArg Fin.val (σ.injective h'')
      simp at this
    rcases (Nat.lt_succ_iff.1 (show i < j + 1 from hij)).eq_or_lt with rfl | hlt
    · exact hstep
    · exact (ih (by omega) hlt fun t ht ht' => h t ht (Nat.le_succ_of_le ht')).trans hstep

/-- The set of the first `t` letters of the word `σ`. -/
def firstLetters (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun x => (σ.symm x : ℕ) < t

theorem mem_firstLetters {σ : Equiv.Perm (Fin n)} {t : ℕ} {x : Fin n} :
    x ∈ firstLetters σ t ↔ (σ.symm x : ℕ) < t := by simp [firstLetters]

theorem firstLetters_mono (σ : Equiv.Perm (Fin n)) {t u : ℕ} (h : t ≤ u) :
    firstLetters σ t ⊆ firstLetters σ u := fun _ hx =>
  mem_firstLetters.2 ((mem_firstLetters.1 hx).trans_le h)

theorem card_firstLetters (σ : Equiv.Perm (Fin n)) {t : ℕ} (h : t ≤ n) :
    (firstLetters σ t).card = t := by
  have : firstLetters σ t = (univ.filter fun i : Fin n => (i : ℕ) < t).image σ := by
    ext x
    rw [mem_firstLetters, mem_image]
    exact ⟨fun h => ⟨σ.symm x, by simpa using h, σ.apply_symm_apply x⟩, by
      rintro ⟨i, hi, rfl⟩
      simpa using hi⟩
  rw [this, card_image_of_injective _ σ.injective, Fin.card_filter_val_lt, min_eq_right h]

/-- The chain of the sets of the first `t` letters of the word `σ`, for `t ∈ T`. -/
def letterChain (T : Finset ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  T.image (firstLetters σ)

theorem letterChain_isChain (T : Finset ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ a ∈ letterChain T σ, ∀ b ∈ letterChain T σ, a ≤ b ∨ b ≤ a := by
  intro a ha b hb
  obtain ⟨t, -, rfl⟩ := mem_image.1 ha
  obtain ⟨u, -, rfl⟩ := mem_image.1 hb
  exact (le_total t u).imp (firstLetters_mono σ) (firstLetters_mono σ)

theorem letterChain_mem {T : Finset ℕ} (hT : T ⊆ range (n + 1)) (σ : Equiv.Perm (Fin n)) :
    letterChain T σ ∈ rankChains (P := Finset (Fin n)) Finset.card T := by
  refine ⟨letterChain_isChain T σ, ?_⟩
  rw [letterChain, image_image]
  exact (image_congr fun t ht => card_firstLetters σ
    (Nat.lt_succ_iff.1 (mem_range.1 (hT ht)))).trans image_id

/-- The number of the sets in the chain `c` that do not contain `x`. -/
def chainLevel (c : Finset (Finset (Fin n))) (x : Fin n) : ℕ := (c.filter fun A => x ∉ A).card

/-- A chain and an element `x` of a set `A` of the chain: the elements outside `A` have a larger
level. -/
theorem chainLevel_lt {c : Finset (Finset (Fin n))} (hc : ∀ a ∈ c, ∀ b ∈ c, a ≤ b ∨ b ≤ a)
    {A : Finset (Fin n)} (hA : A ∈ c) {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) :
    chainLevel c x < chainLevel c y := by
  refine card_lt_card (ssubset_iff_of_subset (fun B hB => ?_) |>.2 ⟨A, ?_, ?_⟩)
  · rw [mem_filter] at hB ⊢
    refine ⟨hB.1, fun h => ?_⟩
    rcases hc A hA B hB.1 with hAB | hAB
    exacts [hB.2 (hAB hx), hy (hAB h)]
  · exact mem_filter.2 ⟨hA, hy⟩
  · exact fun h => (mem_filter.1 h).2 hx

/-- If the level of `x` is smaller than that of `y`, some set of the chain contains `x` and not
`y`. -/
theorem exists_mem_of_chainLevel_lt {c : Finset (Finset (Fin n))} {x y : Fin n}
    (h : chainLevel c x < chainLevel c y) : ∃ A ∈ c, x ∈ A ∧ y ∉ A := by
  by_contra! h'
  refine h.not_ge (card_le_card fun A hA => ?_)
  rw [mem_filter] at hA ⊢
  exact ⟨hA.1, fun hx => hA.2 (h' A hA.1 hx)⟩

/-- A permutation whose descents are in `T` sorts the letters by their level in its chain. -/
theorem eq_sort_chainLevel {T : Finset ℕ} {σ : Equiv.Perm (Fin n)} (hσ : descentSet σ ⊆ T) :
    σ = Tuple.sort (chainLevel (letterChain T σ)) := by
  refine Tuple.eq_sort_iff.2 ⟨fun i j hij => ?_, fun i j hij hlev => ?_⟩
  · refine card_le_card fun A hA => ?_
    rw [mem_filter] at hA ⊢
    refine ⟨hA.1, fun h => hA.2 ?_⟩
    obtain ⟨t, -, rfl⟩ := mem_image.1 hA.1
    rw [mem_firstLetters, Equiv.symm_apply_apply] at h ⊢
    exact lt_of_le_of_lt hij h
  · rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    refine (lt_of_forall_notMem_descentSet hij fun t hit htj ht => hlev.not_lt ?_).le
    refine chainLevel_lt (letterChain_isChain T σ) (mem_image_of_mem _ (hσ ht)) ?_ ?_
    · rw [mem_firstLetters, Equiv.symm_apply_apply]
      exact hit
    · rw [mem_firstLetters, Equiv.symm_apply_apply]
      exact htj.not_gt

/-- The sorting permutation of the levels of a chain has its descents at the cardinalities of the
sets of the chain, which are the sets of its first letters. -/
theorem descentSet_sort_chainLevel {T : Finset ℕ} {c : Finset (Finset (Fin n))}
    (hc : c ∈ rankChains (P := Finset (Fin n)) Finset.card T) :
    descentSet (Tuple.sort (chainLevel c)) ⊆ T ∧
      letterChain T (Tuple.sort (chainLevel c)) = c := by
  set σ := Tuple.sort (chainLevel c) with hσ
  have hmono : Monotone (chainLevel c ∘ σ) := Tuple.monotone_sort _
  -- the sets of the chain are the sets of the first letters
  have key : ∀ A ∈ c, firstLetters σ A.card = A := by
    intro A hA
    have hlow : ∀ i j : Fin n, i ≤ j → σ j ∈ A → σ i ∈ A := by
      intro i j hij hj
      by_contra hi
      exact (hmono hij).not_gt (chainLevel_lt hc.1 hA hj hi)
    have hn : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
    have hB : (firstLetters σ A.card).card = A.card := card_firstLetters σ hn
    rcases (show firstLetters σ A.card ⊆ A ∨ A ⊆ firstLetters σ A.card by
      by_contra! h
      obtain ⟨x, hx, hxA⟩ := not_subset.1 h.1
      obtain ⟨y, hy, hyB⟩ := not_subset.1 h.2
      rw [mem_firstLetters] at hx hyB
      refine hxA ?_
      have := hlow (σ.symm x) (σ.symm y) (Fin.le_def.2 (by omega)) (by simpa using hy)
      simpa using this) with h | h
    · exact eq_of_subset_of_card_le h hB.ge
    · exact (eq_of_subset_of_card_le h hB.le).symm
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨htn, ht₀, hlt⟩ := mem_descentSet.1 ht
    have hle : (⟨t - 1, by omega⟩ : Fin n) ≤ ⟨t, htn⟩ := Fin.le_def.2 (Nat.sub_le t 1)
    have hlev : chainLevel c (σ ⟨t - 1, by omega⟩) < chainLevel c (σ ⟨t, htn⟩) :=
      (hmono hle).lt_of_ne fun h => hlt.not_ge (Tuple.isStable_sort (chainLevel c) hle h)
    obtain ⟨A, hA, hx, hy⟩ := exists_mem_of_chainLevel_lt hlev
    rw [← key A hA, mem_firstLetters, Equiv.symm_apply_apply] at hx hy
    have hcard : A.card = t := by
      simp only at hx hy
      omega
    rw [← hc.2, ← hcard]
    exact mem_image_of_mem _ hA
  · rw [letterChain, ← hc.2, image_image]
    exact (image_congr fun A hA => key A hA).trans image_id

/-- **Chains of subsets and descents.** For `T ⊆ {0, …, n}`, the number of the chains of subsets of
`Fin n` whose cardinalities are the elements of `T` is the number of the permutations whose descent
set is contained in `T`. -/
theorem ncard_rankChains_card {T : Finset ℕ} (hT : T ⊆ range (n + 1)) :
    (rankChains (P := Finset (Fin n)) Finset.card T).ncard =
      (univ.filter fun σ : Equiv.Perm (Fin n) => descentSet σ ⊆ T).card := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun σ _ => letterChain T σ) (fun σ _ => letterChain_mem hT σ)
    (fun σ τ hσ hτ h => ?_) fun c hc => ?_).symm
  · rw [eq_sort_chainLevel (mem_filter.1 (mem_coe.1 hσ)).2,
      eq_sort_chainLevel (mem_filter.1 (mem_coe.1 hτ)).2, h]
  · obtain ⟨h₁, h₂⟩ := descentSet_sort_chainLevel hc
    exact ⟨_, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h₁⟩), h₂⟩

/-- **The alternating sum for the Boolean lattice.** For `S ⊆ {0, …, n}`, the alternating sum of the
numbers of the chains of subsets of `Fin n` with the set `T ⊆ S` of cardinalities is the number of
the permutations with descent set `S`. -/
theorem sum_neg_one_pow_ncard_rankChains_card {S : Finset ℕ} (hS : S ⊆ range (n + 1)) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
      (rankChains (P := Finset (Fin n)) Finset.card T).ncard =
        (univ.filter fun σ : Equiv.Perm (Fin n) => descentSet σ = S).card := by
  have h₁ : ∀ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
      (rankChains (P := Finset (Fin n)) Finset.card T).ncard =
      ∑ σ : Equiv.Perm (Fin n), if descentSet σ ⊆ T then (-1 : ℤ) ^ (S.card - T.card) else 0 := by
    intro T hT
    rw [ncard_rankChains_card ((mem_powerset.1 hT).trans hS), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl h₁, sum_comm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_filter]
  by_cases hσ : descentSet σ ⊆ S
  · have h₂ : (S.powerset.filter fun T => descentSet σ ⊆ T) =
        (S \ descentSet σ).powerset.image fun U => S \ U := by
      ext T
      rw [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨S \ T, mem_powerset.2 (sdiff_subset_sdiff subset_rfl h'),
          Finset.sdiff_sdiff_eq_self h⟩
      · rintro ⟨U, hU, rfl⟩
        refine ⟨sdiff_subset, fun x hx => mem_sdiff.2 ⟨hσ hx, fun h => ?_⟩⟩
        exact (mem_sdiff.1 (mem_powerset.1 hU h)).2 hx
    rw [h₂, sum_image]
    · have h₃ : ∀ U ∈ (S \ descentSet σ).powerset, (-1 : ℤ) ^ (S.card - (S \ U).card) =
          (-1) ^ U.card := by
        intro U hU
        have hUS : U ⊆ S := (mem_powerset.1 hU).trans sdiff_subset
        rw [card_sdiff_of_subset hUS, Nat.sub_sub_self (card_le_card hUS)]
      rw [sum_congr rfl h₃, sum_powerset_neg_one_pow_card]
      have : S \ descentSet σ = ∅ ↔ descentSet σ = S := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun h => subset_antisymm hσ h, fun h => h.ge⟩
      simp only [this]
      split_ifs <;> rfl
    · intro U hU V hV h
      have hUS : U ⊆ S := (mem_powerset.1 hU).trans sdiff_subset
      have hVS : V ⊆ S := (mem_powerset.1 hV).trans sdiff_subset
      rw [← Finset.sdiff_sdiff_eq_self hUS, ← Finset.sdiff_sdiff_eq_self hVS]
      exact congrArg (S \ ·) h
  · rw [filter_false_of_mem fun T hT h => hσ (h.trans (mem_powerset.1 hT)), sum_empty,
      ite_eq_right fun h => hσ h.subset, Nat.cast_zero]

/-! ### The homology -/

/-- Every chain of subsets of `Fin n` is contained in a chain with subsets of all cardinalities. -/
theorem exists_card_image_eq_range {c : Finset (Finset (Fin n))}
    (hc : c ∈ orderComplex (Finset (Fin n))) : ∃ t ∈ orderComplex (Finset (Fin n)), c ⊆ t ∧
      t.image Finset.card = range (n + 1) := by
  have hc' : c ∈ rankChains (P := Finset (Fin n)) Finset.card (c.image Finset.card) :=
    ⟨(mem_orderComplex_iff'.1 hc).2, rfl⟩
  have hsub : c.image Finset.card ⊆ range (n + 1) := image_subset_iff.2 fun A _ =>
    mem_range.2 (Nat.lt_succ_iff.2 ((card_le_univ A).trans_eq (Fintype.card_fin n)))
  have h := letterChain_mem subset_rfl (Tuple.sort (chainLevel c))
  have hct : c ⊆ letterChain (range (n + 1)) (Tuple.sort (chainLevel c)) := by
    conv_lhs => rw [← (descentSet_sort_chainLevel hc').2]
    exact image_subset_image hsub
  exact ⟨_, mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff'.1 hc).1.mono hct, h.1⟩, hct, h.2⟩

/-- The Boolean lattice of the subsets of `Fin n` is Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_finset (R : Type*) [CommRing R] (n : ℕ) :
    IsCohenMacaulay R (orderComplex (Finset (Fin n))).toPreAbstractSimplicialComplex := by
  have hpure : IsPure (orderComplex (Finset (Fin n))).toPreAbstractSimplicialComplex n := by
    refine isPure_iff.2 fun s hs => ?_
    obtain ⟨t, ht, hst, hcard⟩ := exists_card_image_eq_range hs
    refine ⟨t, ht, hst, ?_⟩
    rw [← card_eq_card_image_of_strictMono (r := Finset.card) (fun _ _ h => card_lt_card h)
      (mem_orderComplex_iff'.1 ht).2, hcard, card_range]
  exact (isHomotopyCohenMacaulay_of_isShellable (isShellable_iff_isNonpureShellable.2
    ⟨isNonpureShellable_orderComplex_finset n, hpure⟩)).isCohenMacaulay

theorem isAcyclicBelow_booleanRankSelected (R : Type*) [CommRing R] {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) : IsAcyclicBelow R
      (orderComplex {A : Finset (Fin n) // A.card ∈ S}).toPreAbstractSimplicialComplex S.card :=
  isAcyclicBelow_rankSelected (r := Finset.card) (isCohenMacaulay_orderComplex_finset R n)
    (fun _ _ h => card_lt_card h) ⟨∅⟩ (fun _ hs => exists_card_image_eq_range hs) hS

variable (k : Type*) [Field k]

/-- **The homology of the rank-selected Boolean lattice.** Let `S ⊆ {0, …, n}` have `d + 1`
elements. The dimension of the reduced homology in degree `d` of the poset of the subsets of `Fin n`
with cardinality in `S` is the number of the permutations of `Fin n` with descent set `S`. -/
theorem finrank_booleanRankSelected {S : Finset ℕ} (hS : S ⊆ range (n + 1)) {d : ℕ}
    (hd : S.card = d + 1) : Module.finrank k
      (RedHom k (augFaces (linearOrderComplex {A : Finset (Fin n) // A.card ∈ S})) d) =
        (univ.filter fun σ : Equiv.Perm (Fin n) => descentSet σ = S).card := by
  have h := finrank_rankSelected k (r := Finset.card) (P := Finset (Fin n))
    (fun _ _ h => card_lt_card h) hd (isAcyclicBelow_booleanRankSelected k hS)
  rw [sum_neg_one_pow_ncard_rankChains_card hS] at h
  exact_mod_cast h

/-- The symmetric group acts on the subsets of `Fin n` with cardinality in `S`. -/
@[instance_reducible]
def booleanRankSelectedMulAction (n : ℕ) (S : Finset ℕ) :
    MulAction (Equiv.Perm (Fin n)) {A : Finset (Fin n) // A.card ∈ S} where
  smul σ A := ⟨A.1.map σ.toEmbedding, (card_map _).symm ▸ A.2⟩
  one_smul _ := Subtype.ext map_refl
  mul_smul σ τ A := Subtype.ext (map_map τ.toEmbedding σ.toEmbedding A.1).symm

attribute [local instance] booleanRankSelectedMulAction

theorem covariantClass_booleanRankSelected (S : Finset ℕ) :
    CovariantClass (Equiv.Perm (Fin n)) {A : Finset (Fin n) // A.card ∈ S} (· • ·) (· ≤ ·) :=
  ⟨fun _ _ _ h => map_subset_map.2 h⟩

attribute [local instance] covariantClass_booleanRankSelected

/-- **The character of the symmetric group on the homology of the rank-selected Boolean lattice.**
Let `S ⊆ {0, …, n}` have `d + 1` elements. The character on the reduced homology in degree `d` of
the poset of the subsets of `Fin n` with cardinality in `S` takes at `σ` the value
`∑_{T ⊆ S} (-1) ^ (|S| - |T|) α_T(σ)`, where `α_T(σ)` is the number of the chains with set `T` of
cardinalities that consist of subsets `A` with `σ(A) = A`. -/
theorem character_booleanRankSelected {S : Finset ℕ} (hS : S ⊆ range (n + 1)) {d : ℕ}
    (hd : S.card = d + 1) (σ : Equiv.Perm (Fin n)) :
    (posetHomologyRep k (Equiv.Perm (Fin n)) {A : Finset (Fin n) // A.card ∈ S} d).character σ =
      ∑ T ∈ S.powerset, (-1 : k) ^ (S.card - T.card) *
        ({c ∈ rankChains (P := Finset (Fin n)) Finset.card T |
          ∀ A ∈ c, A.map σ.toEmbedding = A}.ncard : k) := by
  let : MulAction (Equiv.Perm (Fin n)) (Finset (Fin n)) :=
    { smul := fun σ A => A.map σ.toEmbedding
      one_smul := fun _ => map_refl
      mul_smul := fun σ τ A => (map_map τ.toEmbedding σ.toEmbedding A).symm }
  exact character_rankSelected k (r := Finset.card) (P := Finset (Fin n))
    (fun _ _ h => card_lt_card h) hd (fun _ _ => rfl) (isAcyclicBelow_booleanRankSelected k hS) σ

end TopComb
