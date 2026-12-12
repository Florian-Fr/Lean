module

public import ColorfulWords.Defs
public import TopComb.Por.StretchedTuples

@[expose] public section

/-!
# Colorful words and Tverberg tuples (arXiv:2205.04776)

The dictionary between colorful subwords of a word `W` of length `m` and colorful Tverberg tuples
of a sequence `p₀, …, p_{m-1}` whose minimal Tverberg tuples are exactly the colorful ones
(`MinimalColorful`), as in the proof of Lemma 13 of F. Frick, R. A. Jeffs, *Colorful Words and
$d$-Tverberg Complexes*. The stretched moment curve of the library (`TopComb.stretchedPts`) has
this property (`minimalColorful_stretchedPts`).

* `hasColorful_iff_iInter_nonempty`: for such a sequence, `W` contains a `d`-colorful subword on
  a nonempty alphabet `σ` if and only if the convex hulls of the point sets
  `{p i | W i = a}`, `a ∈ σ`, share a point;
* `exists_isColorfulWord`: every nonempty alphabet carries a `d`-colorful word;
* `lemma_15`: a `d`-colorful word on `σ` contains a `d`-colorful subword on every nonempty
  `τ ⊆ σ`. The proof is the geometric one sketched in §5 of the paper: on the stretched moment
  curve the subwords on `σ` give a Tverberg tuple, and dropping parts keeps it a Tverberg tuple.
-/

noncomputable section

open scoped List

namespace ColorfulWords

variable {α : Type*}

/-- An enumeration `Fin |σ| → α` of the finite set `σ`. -/
def enum (σ : Finset α) (j : Fin σ.card) : α := (σ.equivFin.symm j : α)

theorem enum_injective (σ : Finset α) : Function.Injective (enum σ) :=
  fun _ _ h => σ.equivFin.symm.injective (Subtype.ext h)

theorem enum_mem (σ : Finset α) (j : Fin σ.card) : enum σ j ∈ σ := (σ.equivFin.symm j).2

theorem exists_enum_eq {σ : Finset α} {a : α} (ha : a ∈ σ) : ∃ j, enum σ j = a :=
  ⟨σ.equivFin ⟨a, ha⟩, by simp [enum]⟩

variable [DecidableEq α]

omit [DecidableEq α] in
theorem block_ofFn {r d : ℕ} (f : Fin ((r - 1) * (d + 1) + 1) → α) (k : Fin (d + 1)) :
    block r k (List.ofFn f) =
      List.ofFn (fun j : Fin r => f ⟨(r - 1) * k + j, TopComb.window_lt k.2 j.2⟩) := by
  have hk := block_le_length (r := r) (Nat.lt_succ_iff.1 k.2)
  apply List.ext_getElem
  · simp only [block, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i h1 h2
    simp only [block, List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- A word `a_{c(0)} a_{c(1)} …` (for an enumeration `a` of `σ`) is `d`-colorful if and only if
the coloring `c` is colorful in the sense of the library (`TopComb.Colorful`). -/
theorem isColorfulWord_ofFn_iff {σ : Finset α} (hσ : σ.Nonempty) {d : ℕ}
    (c : Fin ((σ.card - 1) * (d + 1) + 1) → Fin σ.card) :
    IsColorfulWord d σ (List.ofFn (fun k => enum σ (c k))) ↔ TopComb.Colorful σ.card d c := by
  have key : ∀ g : Fin σ.card → Fin σ.card,
      (List.ofFn (fun j => enum σ (g j))).toFinset = σ ↔ Function.Bijective g := by
    intro g
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      have hj : enum σ j ∈ (List.ofFn (fun j => enum σ (g j))).toFinset := by
        rw [h]; exact enum_mem σ j
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hj)
      exact ⟨i, enum_injective σ hi⟩
    · intro h
      ext a
      simp only [List.mem_toFinset, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩
        exact enum_mem σ _
      · intro ha
        obtain ⟨j, rfl⟩ := exists_enum_eq ha
        obtain ⟨i, rfl⟩ := h j
        exact ⟨i, rfl⟩
  unfold IsColorfulWord TopComb.Colorful
  simp only [hσ, true_and, List.length_ofFn]
  constructor
  · intro h k
    have hb := h k (Nat.lt_succ_iff.1 k.2)
    rw [block_ofFn (fun k => enum σ (c k)) k] at hb
    exact (key _).1 hb
  · intro h k hk
    have hb := h ⟨k, Nat.lt_succ_iff.2 hk⟩
    rw [show k = ((⟨k, Nat.lt_succ_iff.2 hk⟩ : Fin (d + 1)) : ℕ) from rfl,
      block_ofFn (fun k => enum σ (c k))]
    exact (key _).2 hb

/-- The zigzag coloring `0, 1, …, r - 1, r - 2, …, 0, 1, …` of `0, …, (r - 1)(d + 1)`. -/
def zigzag (r t : ℕ) : ℕ := if (t / (r - 1)) % 2 = 0 then t % (r - 1) else r - 1 - t % (r - 1)

theorem zigzag_lt {r t : ℕ} (ht : t < (r - 1) * 0 + r ∨ 2 ≤ r) : zigzag r t < r := by
  unfold zigzag
  rcases ht with ht | hr
  · have h : t % (r - 1) ≤ t := Nat.mod_le _ _
    split <;> omega
  · have h : t % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
    split <;> omega

theorem zigzag_block {r : ℕ} (hr : 2 ≤ r) (k j : ℕ) (hj : j < r) :
    zigzag r ((r - 1) * k + j) = if k % 2 = 0 then j else r - 1 - j := by
  have hpos : 0 < r - 1 := by omega
  unfold zigzag
  rcases Nat.lt_or_ge j (r - 1) with h | h
  · rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h]
  · have hj' : j = r - 1 := by omega
    subst hj'
    rw [show (r - 1) * k + (r - 1) = (r - 1) * (k + 1) by ring, Nat.mul_div_cancel_left _ hpos,
      Nat.mul_mod_right]
    split <;> split <;> omega

/-- **Every nonempty alphabet carries a `d`-colorful word** (the zigzag word). -/
theorem exists_isColorfulWord {σ : Finset α} (hσ : σ.Nonempty) (d : ℕ) :
    ∃ W, IsColorfulWord d σ W := by
  have hr : 1 ≤ σ.card := hσ.card_pos
  let c : Fin ((σ.card - 1) * (d + 1) + 1) → Fin σ.card := fun t =>
    ⟨zigzag σ.card t, zigzag_lt (by
      rcases Nat.lt_or_ge 1 σ.card with h | h
      · exact Or.inr h
      · left
        have ht := t.2
        have h1 : σ.card - 1 = 0 := by omega
        have h2 : (σ.card - 1) * (d + 1) = 0 := by rw [h1, Nat.zero_mul]
        simp only [Nat.mul_zero]
        omega)⟩
  refine ⟨_, (isColorfulWord_ofFn_iff hσ c).2 fun k => ?_⟩
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  simp only [c, Fin.mk.injEq] at hij
  rcases Nat.lt_or_ge 1 σ.card with h | h
  · rw [zigzag_block h, zigzag_block h] at hij
    · ext
      split at hij <;> omega
    · exact j.2
    · exact i.2
  · ext
    omega

/-- The indices at which the letter `a` occurs in `W`. -/
def occ (W : List α) (a : α) : Finset (Fin W.length) :=
  Finset.univ.filter fun i => W.get i = a

/-- **Colorful subwords are colorful tuples**: `W` contains a `d`-colorful subword on `σ` if and
only if the index sets of the letters of `σ` contain a colorful tuple. -/
theorem hasColorful_iff_exists_isColorfulTuple {d : ℕ} {σ : Finset α} (hσ : σ.Nonempty)
    (W : List α) :
    HasColorful d σ W ↔ ∃ S : Fin σ.card → Finset (Fin W.length),
      (∀ j, S j ⊆ occ W (enum σ j)) ∧ TopComb.IsColorfulTuple σ.card d S := by
  constructor
  · rintro ⟨V, hV, hc⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hV
    have hlen := hc.2.1
    let e : Fin ((σ.card - 1) * (d + 1) + 1) ↪o Fin W.length :=
      (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans f
    let c : Fin ((σ.card - 1) * (d + 1) + 1) → Fin σ.card := fun k =>
      σ.equivFin ⟨V.get (Fin.cast hlen.symm k), hc.mem (List.get_mem _ _)⟩
    have hcV : ∀ k, enum σ (c k) = V.get (Fin.cast hlen.symm k) := fun k => by simp [c, enum]
    have hVeq : List.ofFn (fun k => enum σ (c k)) = V := by
      apply List.ext_get
      · simp [hlen]
      · intro i h1 h2
        simp only [List.get_eq_getElem, List.getElem_ofFn, hcV]
        rfl
    refine ⟨fun j => (Finset.univ.filter fun k => c k = j).map e.toEmbedding,
      fun j i hi => ?_, e, c, (isColorfulWord_ofFn_iff hσ c).1 (hVeq ▸ hc), fun j => rfl⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, rfl, rfl⟩ := hi
    simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcV]
    exact (hf _).symm
  · rintro ⟨S, hS, e, c, hcol, hSdef⟩
    refine ⟨List.ofFn (fun k => enum σ (c k)),
      List.sublist_iff_exists_fin_orderEmbedding_get_eq.2
        ⟨(Fin.castOrderIso (List.length_ofFn)).toOrderEmbedding.trans e, fun i => ?_⟩,
      (isColorfulWord_ofFn_iff hσ c).2 hcol⟩
    set k : Fin ((σ.card - 1) * (d + 1) + 1) := Fin.cast List.length_ofFn i with hk
    have hmem : e k ∈ S (c k) := by
      rw [hSdef]
      exact Finset.mem_map_of_mem _ (by simp)
    have h2 := hS _ hmem
    simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h2 ⊢
    exact h2.symm

section Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sequence `p₀, …, p_{m-1}` has the property assumed in Lemma 13 of arXiv:2205.04776: its
minimal Tverberg tuples (with any number `r ≥ 1` of parts) are exactly the colorful ones. A
Tverberg tuple is minimal if no tuple of smaller index sets is a Tverberg tuple. -/
def MinimalColorful (d : ℕ) {m : ℕ} (p : Fin m → E) : Prop :=
  ∀ r, 1 ≤ r → ∀ S : Fin r → Finset (Fin m), TopComb.IsColorfulTuple r d S ↔
    TopComb.IsTverbergTuple p S ∧ ∀ S' : Fin r → Finset (Fin m), (∀ j, S' j ⊆ S j) → S' ≠ S →
      ¬ TopComb.IsTverbergTuple p S'

/-- The stretched moment curve has the property of Lemma 13 (the library's form of Pór's
theorem for this sequence). -/
theorem minimalColorful_stretchedPts (d m : ℕ) : MinimalColorful d (TopComb.stretchedPts d m) :=
  fun _ hr S => TopComb.isColorfulTuple_iff_minimal hr S

variable {d m : ℕ} {p : Fin m → E}

/-- For such a sequence, a Tverberg tuple contains a colorful tuple. -/
theorem MinimalColorful.exists_isColorfulTuple (hp : MinimalColorful d p) {r : ℕ} (hr : 1 ≤ r)
    {S : Fin r → Finset (Fin m)} (hT : TopComb.IsTverbergTuple p S) :
    ∃ S', (∀ j, S' j ⊆ S j) ∧ TopComb.IsColorfulTuple r d S' := by
  induction h : ∑ j, (S j).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ S' : Fin r → Finset (Fin m), (∀ j, S' j ⊆ S j) → S' ≠ S →
        ¬ TopComb.IsTverbergTuple p S'
    · exact ⟨S, fun _ => subset_rfl, (hp r hr S).2 ⟨hT, hmin⟩⟩
    · push Not at hmin
      obtain ⟨S', hsub, hne, hT'⟩ := hmin
      have hlt : ∑ j, (S' j).card < n := by
        rw [← h]
        obtain ⟨j, hj⟩ : ∃ j, S' j ≠ S j := by
          by_contra h'
          push Not at h'
          exact hne (funext h')
        exact Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hsub i))
          ⟨j, Finset.mem_univ _, Finset.card_lt_card ((hsub j).ssubset_of_ne hj)⟩
      obtain ⟨S'', h1, h2⟩ := ih _ hlt hT' rfl
      exact ⟨S'', fun j => (h1 j).trans (hsub j), h2⟩

/-- For such a sequence, pairwise disjoint index sets containing a colorful tuple form a
Tverberg tuple. -/
theorem MinimalColorful.isTverbergTuple_of_subset (hp : MinimalColorful d p) {r : ℕ}
    (hr : 1 ≤ r) {S S' : Fin r → Finset (Fin m)} (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hsub : ∀ j, S' j ⊆ S j) (hc : TopComb.IsColorfulTuple r d S') :
    TopComb.IsTverbergTuple p S := by
  obtain ⟨⟨_, hx⟩, _⟩ := (hp r hr S').1 hc
  refine ⟨hS, hx.mono (Set.iInter_mono fun j => convexHull_mono
    (Set.image_mono (Finset.coe_subset.2 (hsub j))))⟩

/-- **Colorful subwords and intersecting convex hulls** (the proof of Lemma 13 of
arXiv:2205.04776): if the minimal Tverberg tuples of `p` are exactly the colorful ones, then `W`
contains a `d`-colorful subword on the nonempty alphabet `σ` if and only if the convex hulls of
the sets `{p i | W i = a}`, `a ∈ σ`, share a point. -/
theorem hasColorful_iff_iInter_nonempty {W : List α} {p : Fin W.length → E}
    (hp : MinimalColorful d p) {σ : Finset α} (hσ : σ.Nonempty) :
    HasColorful d σ W ↔
      (⋂ a ∈ σ, convexHull ℝ (p '' {i | W.get i = a})).Nonempty := by
  have hr : 1 ≤ σ.card := hσ.card_pos
  have hdisj : ∀ i j, i ≠ j → Disjoint (occ W (enum σ i)) (occ W (enum σ j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hij (enum_injective σ (hx.symm.trans hy))
  have hset : (⋂ a ∈ σ, convexHull ℝ (p '' {i | W.get i = a})) =
      ⋂ j, convexHull ℝ (p '' (occ W (enum σ j) : Set (Fin W.length))) := by
    ext x
    simp only [Set.mem_iInter, occ, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h j => h _ (enum_mem σ j)
    · intro h a ha
      obtain ⟨j, rfl⟩ := exists_enum_eq ha
      exact h j
  rw [hasColorful_iff_exists_isColorfulTuple hσ, hset]
  constructor
  · rintro ⟨S, hS, hc⟩
    exact (hp.isTverbergTuple_of_subset hr hdisj hS hc).2
  · intro h
    exact hp.exists_isColorfulTuple hr ⟨hdisj, h⟩

end Geometry

/-- Subwords on smaller alphabets: if `W` contains a `d`-colorful subword on `σ`, then it
contains one on every nonempty `τ ⊆ σ`. -/
theorem HasColorful.of_subset {d : ℕ} {σ τ : Finset α} {W : List α} (h : HasColorful d σ W)
    (hτ : τ ⊆ σ) (hne : τ.Nonempty) : HasColorful d τ W := by
  have hp := minimalColorful_stretchedPts d W.length
  rw [hasColorful_iff_iInter_nonempty hp (hne.mono hτ)] at h
  rw [hasColorful_iff_iInter_nonempty hp hne]
  refine h.mono fun x hx => ?_
  simp only [Set.mem_iInter] at hx ⊢
  exact fun a ha => hx a (hτ ha)

/-- **Lemma 15 of arXiv:2205.04776**: a `d`-colorful word on `σ` contains a `d`-colorful
subword on every nonempty `τ ⊆ σ`. -/
theorem lemma_15 {d : ℕ} {σ τ : Finset α} {W : List α} (hW : IsColorfulWord d σ W)
    (hτ : τ ⊆ σ) (hne : τ.Nonempty) : HasColorful d τ W :=
  HasColorful.of_subset ⟨W, List.Sublist.refl W, hW⟩ hτ hne

end ColorfulWords
