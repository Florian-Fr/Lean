module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import TopComb.AbstractConvexity.Helly
public import TopComb.AbstractConvexity.StrongHelly

/-!
# Breadth and colorful Helly numbers

The *breadth* of a convexity space is defined like the strong Helly number, but only for families
with a common point. It is the largest size of a comatching with intersection. The Helly number `h`,
the colorful Helly number `ch`, the strong Helly number `sh`, the strong colorful Helly number `sch`
and the breadth `b` satisfy the following relations.

* `TopComb.AbstractConvexity.breadth_eq_max`, `TopComb.AbstractConvexity.breadth_eq`: the breadth
  is the comatching number with intersection, if there is a convex set different from `∅` and `X`.
* `TopComb.AbstractConvexity.helly_parameters_le`: `h ≤ ch ≤ sch`, `h ≤ sh ≤ sch`, `b ≤ sh ≤ b + 1`,
  `ch ≤ b + 1` and `sch ≤ sh + 1`.
* `TopComb.AbstractConvexity.helly_parameters_eq`: if `b = sh - 1`, then `h = ch = sh = sch`.
* `TopComb.AbstractConvexity.BreadthBound.strongColorfulHellyBound`: `sch ≤ b + 1`, from which the
  other inequalities follow.

## The proof of `sch ≤ b + 1`

Given `b + 1` families, choose a transversal whose intersection is minimal. If the intersection is
nonempty, then one of its sets can be omitted without changing the intersection, since there is no
comatching with intersection of size `b + 1`. By minimality this set can be exchanged for every
member of its family. So the intersection of the transversal lies in all members of the family.

## References

* M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson, S. Starchenko, *Vapnik–Chervonenkis
  density in some theories without the independence property, I*, Trans. Amer. Math. Soc. 368
  (2016), 5889–5949.
* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X κ : Type*} {C : Convex.ClosureSpace X} {𝓕 : Set (Set X)} {d k m n : ℕ}

/-! ### Breadth -/

/-- `BreadthBound 𝓕 k`: every finite subfamily `F` of `𝓕` with a common point contains at most `k`
sets with the same intersection as `F`. -/
def BreadthBound (𝓕 : Set (Set X)) (k : ℕ) : Prop :=
  ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓕 → (⋂₀ (F : Set (Set X))).Nonempty →
    ∃ G ⊆ F, #G ≤ k ∧ ⋂₀ (G : Set (Set X)) = ⋂₀ (F : Set (Set X))

/-- `BreadthBound 𝓕 k` is monotone in `k`. -/
theorem BreadthBound.mono (h : BreadthBound 𝓕 m) (hmn : m ≤ n) : BreadthBound 𝓕 n :=
  fun F hF hF' => (h F hF hF').imp fun _ hG => ⟨hG.1, hG.2.1.trans hmn, hG.2.2⟩

/-- **Breadth and comatchings with intersection**: `BreadthBound 𝓕 k` holds if and only if there is
no comatching with intersection of size `k + 1`. This is Theorem 3.10 of arXiv:2607.29403 as a
statement on upper bounds. It holds for all families of subsets of a set. -/
theorem breadthBound_iff_not_hasComatchingWithInter :
    BreadthBound 𝓕 k ↔ ¬ HasComatchingWithInter 𝓕 (k + 1) := by
  classical
  constructor
  · rintro h ⟨p, A, hA, hp, z, hz⟩
    obtain ⟨G, hG, hGk, hGe⟩ := h (univ.image A) (by
      rw [coe_image, coe_univ, Set.image_univ]
      exact Set.range_subset_iff.2 hA) ⟨z, by simpa using hz⟩
    have := card_le_of_sInter_eq hp hG hGe
    omega
  · intro h F hF hF'
    obtain ⟨G, hG, hGe, p, A, hA, hp, hAF⟩ := exists_subfamily_comatching F
    refine ⟨G, hG, ?_, hGe⟩
    by_contra! hlt
    exact h (HasComatchingWithInter.anti
      ⟨p, A, fun i => hF (hG (hA i)), hp, hAF.symm ▸ hF'⟩ hlt)

variable (C) in
/-- The *breadth* of a convexity space: the least `k ≥ 1` such that every finite family of convex
sets with a common point contains at most `k` sets with the same intersection, in `ℕ∞`. -/
noncomputable def breadth : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k ∧ BreadthBound C.sets k), (k : ℕ∞)

/-- The *comatching number with intersection* of a family of sets: the largest size of a comatching
whose sets have a common point, in `ℕ∞`. -/
noncomputable def comatchingNumberWithInter (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : HasComatchingWithInter 𝓕 m), (m : ℕ∞)

/-- `breadth C ≤ k` means that `k ≥ 1` and that families of convex sets with a common point contain
at most `k` sets with the same intersection. -/
theorem breadth_le_iff : breadth C ≤ k ↔ 1 ≤ k ∧ BreadthBound C.sets k :=
  iInf_natCast_le_iff (P := fun k => 1 ≤ k ∧ BreadthBound C.sets k)
    fun _ _ hmn h => ⟨h.1.trans hmn, h.2.mono hmn⟩

/-- `comatchingNumberWithInter 𝓕 ≤ d` means that there is no comatching with intersection of size
`d + 1`. -/
theorem comatchingNumberWithInter_le_iff :
    comatchingNumberWithInter 𝓕 ≤ d ↔ ¬ HasComatchingWithInter 𝓕 (d + 1) := by
  simp only [comatchingNumberWithInter, iSup_le_iff, Nat.cast_le]
  refine ⟨fun h h' => absurd (h _ h') (by omega), fun h m hm => ?_⟩
  by_contra! hlt
  exact h (hm.anti hlt)

variable (C) in
/-- **Breadth and comatching number with intersection** (Theorem 3.10 of arXiv:2607.29403): the
breadth is the maximum of `1` and the comatching number with intersection. The number `1` is needed
for the convexity with the only convex sets `∅` and `X`. -/
theorem breadth_eq_max : breadth C = max 1 (comatchingNumberWithInter C.sets) :=
  enat_eq_of_forall_le_natCast_iff fun n => by
    rw [breadth_le_iff, max_le_iff, comatchingNumberWithInter_le_iff,
      breadthBound_iff_not_hasComatchingWithInter, Nat.one_le_cast]

/-- **Breadth and comatching number with intersection** (Theorem 3.10 of arXiv:2607.29403): the two
numbers are equal if some convex set is different from `∅` and `X`. -/
theorem breadth_eq (h : ∃ A ∈ C.sets, A ≠ ∅ ∧ A ≠ Set.univ) :
    breadth C = comatchingNumberWithInter C.sets := by
  obtain ⟨A, hA, h0, h1⟩ := h
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem A).1 h1
  rw [breadth_eq_max, max_eq_right]
  have h2 : HasComatchingWithInter C.sets 1 :=
    ⟨fun _ => p, fun _ => A, fun _ => hA, fun i j => by simpa [Subsingleton.elim i j] using hp,
      by rwa [Set.iInter_const, Set.nonempty_iff_ne_empty]⟩
  exact le_iSup₂_of_le 1 h2 (by simp)

/-! ### Colorful Helly numbers -/

variable (C) in
/-- `ColorfulHellyBound C k`: for any `k` nonempty finite families of convex sets with empty
intersections there is a transversal with empty intersection. In other words, the colorful Helly
number is at most `k`. -/
def ColorfulHellyBound (k : ℕ) : Prop :=
  ∀ F : Fin k → Finset (Set X), (∀ i, (F i : Set (Set X)) ⊆ C.sets) → (∀ i, (F i).Nonempty) →
    (∀ i, ⋂₀ (F i : Set (Set X)) = ∅) → ∃ T : Fin k → Set X, (∀ i, T i ∈ F i) ∧ ⋂ i, T i = ∅

variable (C) in
/-- `StrongColorfulHellyBound C k`: for any `k` nonempty finite families of convex sets there is a
transversal whose intersection is contained in the intersection of one of the families. In other
words, the strong colorful Helly number is at most `k`. -/
def StrongColorfulHellyBound (k : ℕ) : Prop :=
  ∀ F : Fin k → Finset (Set X), (∀ i, (F i : Set (Set X)) ⊆ C.sets) → (∀ i, (F i).Nonempty) →
    ∃ T : Fin k → Set X, (∀ i, T i ∈ F i) ∧ ∃ i, ⋂ j, T j ⊆ ⋂₀ (F i : Set (Set X))

/-- A transversal of the first `m` of `n` nonempty families can be extended. -/
theorem exists_transversal_extension {F : Fin n → Finset (Set X)} (hF : ∀ i, (F i).Nonempty)
    (hmn : m ≤ n) {T : Fin m → Set X} (hT : ∀ i, T i ∈ F (Fin.castLE hmn i)) :
    ∃ T' : Fin n → Set X, (∀ i, T' i ∈ F i) ∧ ⋂ i, T' i ⊆ ⋂ i, T i := by
  refine ⟨fun i => if hi : (i : ℕ) < m then T ⟨i, hi⟩ else (hF i).choose, fun i => ?_, fun x hx =>
    Set.mem_iInter.2 fun i => ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hT ⟨i, hi⟩
    · exact (hF i).choose_spec
  · simpa using Set.mem_iInter.1 hx (Fin.castLE hmn i)

/-- `ColorfulHellyBound C k` is monotone in `k`. -/
theorem ColorfulHellyBound.mono (h : ColorfulHellyBound C m) (hmn : m ≤ n) :
    ColorfulHellyBound C n := by
  intro F hF hne h0
  obtain ⟨T, hT, hT0⟩ := h (F ∘ Fin.castLE hmn) (fun i => hF _) (fun i => hne _) fun i => h0 _
  obtain ⟨T', hT', hTT⟩ := exists_transversal_extension hne hmn hT
  exact ⟨T', hT', Set.subset_empty_iff.1 (hTT.trans hT0.subset)⟩

/-- `StrongColorfulHellyBound C k` is monotone in `k`. -/
theorem StrongColorfulHellyBound.mono (h : StrongColorfulHellyBound C m) (hmn : m ≤ n) :
    StrongColorfulHellyBound C n := by
  intro F hF hne
  obtain ⟨T, hT, i, hi⟩ := h (F ∘ Fin.castLE hmn) (fun i => hF _) fun i => hne _
  obtain ⟨T', hT', hTT⟩ := exists_transversal_extension hne hmn hT
  exact ⟨T', hT', Fin.castLE hmn i, hTT.trans hi⟩

/-- **A transversal with minimal intersection.** Finitely many nonempty finite families of sets have
a transversal `T` such that the following holds for each `i`: if the set `T i` can be omitted
without changing the intersection of `T`, then this intersection is contained in all members of
the family `F i`. -/
theorem exists_transversal_minimal [Finite κ] {F : κ → Finset (Set X)}
    (hF : ∀ i, (F i).Nonempty) : ∃ T : κ → Set X, (∀ i, T i ∈ F i) ∧
      ∀ i, (∀ x, (∀ j, j ≠ i → x ∈ T j) → x ∈ T i) → ⋂ j, T j ⊆ ⋂₀ (F i : Set (Set X)) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨T, hT, hmin⟩ := exists_minimalFor (fun T : κ → Set X => ⋂ j, T j) (Fintype.piFinset F)
    (Fintype.piFinset_nonempty.2 hF)
  rw [Fintype.mem_piFinset] at hT
  refine ⟨T, hT, fun i hi x hx D hD => ?_⟩
  have h1 : Function.update T i D ∈ Fintype.piFinset F := Fintype.mem_piFinset.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hD
    · simpa [hj] using hT j
  have h2 : (⋂ j, Function.update T i D j) ≤ ⋂ j, T j := fun y hy => by
    have h3 (j) (hj : j ≠ i) : y ∈ T j := by simpa [hj] using Set.mem_iInter.1 hy j
    refine Set.mem_iInter.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact hi y h3
    · exact h3 j hj
  simpa using Set.mem_iInter.1 (hmin h1 h2 hx) i

/-- **The strong colorful Helly number is at most the breadth plus one.** The proof is the argument
of Theorems 3.11 and 3.12 of arXiv:2607.29403, which goes back to C. Pohoata, K. Yang and
S. Zhang. -/
theorem BreadthBound.strongColorfulHellyBound (h : BreadthBound C.sets k) :
    StrongColorfulHellyBound C (k + 1) := by
  intro F hF hne
  obtain ⟨T, hT, hmin⟩ := exists_transversal_minimal hne
  refine ⟨T, hT, ?_⟩
  rcases (⋂ j, T j).eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, h0 ▸ Set.empty_subset _⟩
  by_contra! hcon
  have key (i) : ∃ x, (∀ j, j ≠ i → x ∈ T j) ∧ x ∉ T i := by
    by_contra! hi
    exact hcon i (hmin i hi)
  choose p hp hp' using key
  refine breadthBound_iff_not_hasComatchingWithInter.1 h ⟨p, T, fun i => hF i (hT i),
    fun i j => ⟨?_, fun hij => hp i j hij.symm⟩, h0⟩
  rintro hi rfl
  exact hp' i hi

/-! ### Relations between the parameters -/

/-- The colorful Helly property implies the Helly property: `h ≤ ch`. -/
theorem ColorfulHellyBound.hellyBound (h : ColorfulHellyBound C k) : HellyBound C k := by
  classical
  refine hellyBound_iff.2 fun F hF h0 => ?_
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_rfl, by simp, h0⟩
  obtain ⟨T, hT, hT0⟩ := h (fun _ => F) (fun _ => hF) (fun _ => hne) fun _ => h0
  exact ⟨univ.image T, image_subset_iff.2 fun i _ => hT i, card_image_le.trans_eq (by simp),
    by simpa using hT0⟩

/-- The strong colorful Helly property implies the colorful Helly property: `ch ≤ sch`. -/
theorem StrongColorfulHellyBound.colorfulHellyBound (h : StrongColorfulHellyBound C k) :
    ColorfulHellyBound C k := by
  intro F hF hne h0
  obtain ⟨T, hT, i, hi⟩ := h F hF hne
  exact ⟨T, hT, Set.subset_empty_iff.1 (hi.trans (h0 i).subset)⟩

/-- The strong Helly property implies the Helly property: `h ≤ sh`. -/
theorem StrongHellyBound.hellyBound (h : StrongHellyBound C.sets k) : HellyBound C k :=
  hellyBound_iff.2 fun F hF h0 => (h F hF).imp fun _ hG => ⟨hG.1, hG.2.1, hG.2.2.trans h0⟩

/-- The strong colorful Helly property implies the strong Helly property: `sh ≤ sch`. -/
theorem StrongColorfulHellyBound.strongHellyBound (h : StrongColorfulHellyBound C k) :
    StrongHellyBound C.sets k := by
  classical
  intro F hF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_rfl, by simp, rfl⟩
  obtain ⟨T, hT, _, hTi⟩ := h (fun _ => F) (fun _ => hF) fun _ => hne
  have hsub : univ.image T ⊆ F := image_subset_iff.2 fun i _ => hT i
  refine ⟨univ.image T, hsub, card_image_le.trans_eq (by simp),
    Set.Subset.antisymm ?_ (Set.sInter_mono (coe_subset.2 hsub))⟩
  simpa using hTi

/-- The strong Helly property implies the bound for the breadth: `b ≤ sh`. -/
theorem StrongHellyBound.breadthBound (h : StrongHellyBound 𝓕 k) : BreadthBound 𝓕 k :=
  fun F hF _ => h F hF

variable (C) in
/-- The *colorful Helly number* `ch` of a convexity space: the least `k` such that any `k` nonempty
finite families of convex sets with empty intersections have a transversal with empty intersection,
in `ℕ∞`. It is not to be confused with `colorfulHellyNumber r`, an upper bound for spaces with Radon
number at most `r`. -/
noncomputable def leastColorfulHellyNumber : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ColorfulHellyBound C k), (k : ℕ∞)

variable (C) in
/-- The *strong colorful Helly number* `sch` of a convexity space: the least `k` such that any `k`
nonempty finite families of convex sets have a transversal whose intersection is contained in the
intersection of one of the families, in `ℕ∞`. -/
noncomputable def strongColorfulHellyNumber : ℕ∞ :=
  ⨅ (k : ℕ) (_ : StrongColorfulHellyBound C k), (k : ℕ∞)

/-- `leastColorfulHellyNumber C ≤ k` means that `k` has the colorful Helly property. -/
theorem leastColorfulHellyNumber_le_iff :
    leastColorfulHellyNumber C ≤ k ↔ ColorfulHellyBound C k :=
  iInf_natCast_le_iff fun _ _ hmn h => h.mono hmn

/-- `strongColorfulHellyNumber C ≤ k` means that `k` has the strong colorful Helly property. -/
theorem strongColorfulHellyNumber_le_iff :
    strongColorfulHellyNumber C ≤ k ↔ StrongColorfulHellyBound C k :=
  iInf_natCast_le_iff fun _ _ hmn h => h.mono hmn

/-- An inequality `a ≤ b` in `ℕ∞` follows from the inequalities `a ≤ n` for all natural numbers
`n ≥ b`. -/
theorem enat_le_of_forall_natCast {a b : ℕ∞} (h : ∀ n : ℕ, b ≤ n → a ≤ n) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hb
    exact h n le_rfl

/-- An inequality `a ≤ b + 1` in `ℕ∞` follows from the inequalities `a ≤ n + 1` for all natural
numbers `n ≥ b`. -/
theorem enat_le_add_one_of_forall_natCast {a b : ℕ∞} (h : ∀ n : ℕ, b ≤ n → a ≤ (n + 1 : ℕ)) :
    a ≤ b + 1 := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hb
    exact_mod_cast h n le_rfl

variable (C) in
/-- The strong colorful Helly number is at most the breadth plus one: `sch ≤ b + 1`. -/
theorem strongColorfulHellyNumber_le_breadth_add_one :
    strongColorfulHellyNumber C ≤ breadth C + 1 :=
  enat_le_add_one_of_forall_natCast fun _ hn =>
    strongColorfulHellyNumber_le_iff.2 (breadth_le_iff.1 hn).2.strongColorfulHellyBound

variable (C) in
/-- **Relations between the parameters of Helly type** (Theorem 3.11, items 1–4, of
arXiv:2607.29403). In a nonempty convexity space the Helly number `h`, the colorful Helly number
`ch`, the strong Helly number `sh`, the strong colorful Helly number `sch` and the breadth `b`
satisfy `h ≤ ch ≤ sch`, `h ≤ sh ≤ sch`, `b ≤ sh ≤ b + 1`, `ch ≤ b + 1` and `sch ≤ sh + 1`. -/
theorem helly_parameters_le [Nonempty X] :
    (hellyNumber C ≤ leastColorfulHellyNumber C ∧ hellyNumber C ≤ strongHellyNumber C.sets ∧
      leastColorfulHellyNumber C ≤ strongColorfulHellyNumber C ∧
      strongHellyNumber C.sets ≤ strongColorfulHellyNumber C) ∧
    (breadth C ≤ strongHellyNumber C.sets ∧ strongHellyNumber C.sets ≤ breadth C + 1) ∧
    leastColorfulHellyNumber C ≤ breadth C + 1 ∧
    strongColorfulHellyNumber C ≤ strongHellyNumber C.sets + 1 := by
  have h1 : leastColorfulHellyNumber C ≤ strongColorfulHellyNumber C :=
    enat_le_of_forall_natCast fun n hn => leastColorfulHellyNumber_le_iff.2
      (strongColorfulHellyNumber_le_iff.1 hn).colorfulHellyBound
  have h2 : strongHellyNumber C.sets ≤ strongColorfulHellyNumber C :=
    enat_le_of_forall_natCast fun n hn => strongHellyNumber_le_iff.2
      (strongColorfulHellyNumber_le_iff.1 hn).strongHellyBound
  have h3 : breadth C ≤ strongHellyNumber C.sets := enat_le_of_forall_natCast fun n hn => by
    have h := strongHellyNumber_le_iff.1 hn
    exact breadth_le_iff.2 ⟨((isGenerating_sets C).strongHellyBound_iff.1 h).pos, h.breadthBound⟩
  have h4 := strongColorfulHellyNumber_le_breadth_add_one C
  refine ⟨⟨?_, ?_, h1, h2⟩, ⟨h3, h2.trans h4⟩, h1.trans h4, h4.trans (add_le_add_left h3 1)⟩
  · exact enat_le_of_forall_natCast fun n hn => hellyNumber_le_iff.2
      (leastColorfulHellyNumber_le_iff.1 hn).hellyBound
  · exact enat_le_of_forall_natCast fun n hn => hellyNumber_le_iff.2
      (strongHellyNumber_le_iff.1 hn).hellyBound

/-- **If the breadth is smaller than the strong Helly number, then the strong Helly number is at
most the Helly number.** If there are comatchings of size `d + 1`, but none with intersection, then
the Helly number is larger than `d`. -/
theorem not_hellyBound_of_breadthBound (hb : BreadthBound 𝓕 d) (hs : ¬ StrongHellyBound 𝓕 d)
    (h𝓕 : 𝓕 ⊆ C.sets) : ¬ HellyBound C d := by
  classical
  intro h
  rw [strongHellyBound_iff_not_hasComatching, not_not] at hs
  obtain ⟨p, A, hA, hp⟩ := hs
  have h0 : ⋂ i, A i = ∅ := by
    by_contra hne
    exact breadthBound_iff_not_hasComatchingWithInter.1 hb
      ⟨p, A, hA, hp, Set.nonempty_iff_ne_empty.2 hne⟩
  have h1 : ⋂₀ ((univ.image A : Finset (Set X)) : Set (Set X)) = ∅ := by simpa using h0
  obtain ⟨G, hG, hGd, hG0⟩ := hellyBound_iff.1 h (univ.image A) (fun B hB => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact h𝓕 (hA i)) h1
  have := card_le_of_sInter_eq hp hG (hG0.trans h1.symm)
  omega

/-- **The case `b = sh - 1`** (Theorem 3.11, item 5, and Theorem 3.12 of arXiv:2607.29403): if the
breadth is `d` and the strong Helly number is `d + 1`, for a natural number `d`, then the Helly
number, the colorful Helly number and the strong colorful Helly number are equal to `d + 1`, too. -/
theorem helly_parameters_eq (hb : breadth C = d) (hs : strongHellyNumber C.sets = d + 1) :
    hellyNumber C = d + 1 ∧ leastColorfulHellyNumber C = d + 1 ∧
      strongColorfulHellyNumber C = d + 1 := by
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ hellyNumber C := by
    refine le_iInf₂ fun k hk => ?_
    rw [Nat.cast_le]
    by_contra! hlt
    refine not_hellyBound_of_breadthBound (breadth_le_iff.1 hb.le).2 (fun h => ?_) subset_rfl
      (hk.mono (Nat.lt_succ_iff.1 hlt))
    have h2 := strongHellyNumber_le_iff.2 h
    rw [hs] at h2
    have h3 : d + 1 ≤ d := by exact_mod_cast h2
    omega
  have h2 : hellyNumber C ≤ leastColorfulHellyNumber C :=
    enat_le_of_forall_natCast fun n hn => hellyNumber_le_iff.2
      (leastColorfulHellyNumber_le_iff.1 hn).hellyBound
  have h3 : leastColorfulHellyNumber C ≤ strongColorfulHellyNumber C :=
    enat_le_of_forall_natCast fun n hn => leastColorfulHellyNumber_le_iff.2
      (strongColorfulHellyNumber_le_iff.1 hn).colorfulHellyBound
  have h4 := strongColorfulHellyNumber_le_breadth_add_one C
  rw [hb] at h4
  rw [Nat.cast_add, Nat.cast_one] at h1
  exact ⟨((h2.trans h3).trans h4).antisymm h1, (h3.trans h4).antisymm (h1.trans h2),
    h4.antisymm ((h1.trans h2).trans h3)⟩

end TopComb.AbstractConvexity
