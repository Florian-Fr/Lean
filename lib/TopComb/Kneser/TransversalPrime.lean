module

public import TopComb.Index.KneserHypergraphIndex
public import TopComb.Index.PosetDold
public import TopComb.Kneser.Stable
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Transversal Kneser hypergraphs for a prime number of sets

Let `p` be a prime number and let the ground set `[n]` be divided into classes of at most `p`
elements, given by a map `col`. The main result of this file is the lower bound for the number of
colors of a proper coloring of the Kneser `p`-hypergraph of the `k`-subsets of `[n]` that have at
most one element in each class: `n ≤ p (k - 1) + (p - 1) t` for a coloring with `t` colors
(`TopComb.TransversalKneser.le_of_familyColorable_prime`).

A face `A` of the join `(ℤ/p)^{*n}` is a nonempty partial labelling of `[n]` by elements of `ℤ/p`.
The number of the pairs (class, label) that occur in `A` is its weight.

* If the weight is at most `p (k - 1)`, then the face is sent to its weight and to a label, its
  direction. The direction depends equivariantly on the face. It is the average in `ℤ/p` of the
  labels in a selected class if not all labels occur in this class. If all labels occur, then the
  class has `p` elements, all of them are labelled, and the direction is the label of a selected
  element.
* If the weight is larger, then the elements with some label contain a transversal `k`-set. The face
  is sent to the set of the pairs (color, label) of these `k`-sets. A color occurs with at most
  `p - 1` labels.

This is an equivariant monotone map to a free poset with chains of at most `p (k - 1) + (p - 1) t`
elements, and the bound follows from Dold's theorem in the form
`TopComb.lt_of_equivariant_monotone_of_free`.

## References

* S. Azarpendar, A. Jafari, *On some topological and combinatorial lower bounds on chromatic number
  of Kneser type hypergraphs*, arXiv:2002.01748.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.TransversalKneser

open KneserHypergraph

/-! ### The direction of a set of labels -/

/-- The average of a set of labels in `ℤ/p`. -/
def average {p : ℕ} [Fact p.Prime] (s : Finset (Multiplicative (ZMod p))) :
    Multiplicative (ZMod p) :=
  .ofAdd ((∑ a ∈ s, a.toAdd) / (s.card : ZMod p))

/-- The average of a nonempty proper subset of `ℤ/p` moves with the set under translations. -/
theorem average_map_smul {p : ℕ} [Fact p.Prime] {s : Finset (Multiplicative (ZMod p))}
    (hs : s.Nonempty) (hs' : s ≠ univ) (g : Multiplicative (ZMod p)) :
    average (s.map ⟨(g * ·), mul_right_injective g⟩) = g * average s := by
  have hlt : s.card < p := by
    have h := card_lt_univ_of_notMem (s := s) (by
      by_contra! h
      exact hs' (eq_univ_of_forall h) : ∃ x, x ∉ s).choose_spec
    simpa [ZMod.card] using h
  have h0 : (s.card : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hs.card_pos h) (by omega)
  apply Multiplicative.toAdd.injective
  simp only [average, toAdd_ofAdd, toAdd_mul, sum_map, card_map, Function.Embedding.coeFn_mk,
    sum_add_distrib, sum_const, nsmul_eq_mul]
  field_simp

/-! ### The target poset -/

section Target

variable (G : Type) [Fintype G] (t r α : ℕ) (hr : 2 ≤ r)

/-- The pairs of a level `a ≤ α` and a face of the `r`-wise deleted join `(σ^{t-1})^{*G}_{Δ(r)}`,
which is a vertex if `a < α`, in the lexicographic order. -/
def LevelPoset : Type :=
  {q : ℕ ×ₗ Finset (Σ _ : Fin t, G) // (ofLex q).1 ≤ α ∧
    ((ofLex q).1 < α → (ofLex q).2.card = 1) ∧ (ofLex q).2 ∈ KneserHypergraph.targetCx G t r hr}

namespace LevelPoset

instance : PartialOrder (LevelPoset G t r α hr) := Subtype.partialOrder _

variable {G t r α hr}

/-- The level of an element. -/
def level (q : LevelPoset G t r α hr) : ℕ := (ofLex q.1).1

/-- The labels of an element, a set of pairs (color, copy). -/
def labels (q : LevelPoset G t r α hr) : Finset (Σ _ : Fin t, G) := (ofLex q.1).2

theorem ext' {q q' : LevelPoset G t r α hr} (h : q.level = q'.level) (h' : q.labels = q'.labels) :
    q = q' :=
  Subtype.ext (ofLex.injective (Prod.ext h h'))

theorem le_iff {q q' : LevelPoset G t r α hr} :
    q ≤ q' ↔ q.level < q'.level ∨ q.level = q'.level ∧ q.labels ⊆ q'.labels :=
  Prod.Lex.le_iff (x := q.1) (y := q'.1)

theorem level_le (q : LevelPoset G t r α hr) : q.level ≤ α := q.2.1

theorem card_labels (q : LevelPoset G t r α hr) (h : q.level < α) : q.labels.card = 1 := q.2.2.1 h

theorem labels_mem (q : LevelPoset G t r α hr) :
    q.labels ∈ KneserHypergraph.targetCx G t r hr := q.2.2.2

instance : Finite (LevelPoset G t r α hr) :=
  Finite.of_injective
    (fun q : LevelPoset G t r α hr => ((⟨q.level, Nat.lt_succ_of_le q.level_le⟩ : Fin (α + 1)),
      q.labels)) fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact ext' h.1 h.2

/-- The rank of an element: its level plus the dimension of its set of labels. -/
def rank (q : LevelPoset G t r α hr) : ℕ := q.level + (q.labels.card - 1)

theorem rank_strictMono : StrictMono (rank (G := G) (t := t) (r := r) (α := α) (hr := hr)) := by
  intro q q' h
  have hpos : 0 < q.labels.card := q.labels_mem.1.card_pos
  unfold rank
  rcases le_iff.mp h.le with hl | ⟨hl, hs⟩
  · have := q.card_labels (hl.trans_le q'.level_le)
    omega
  · have hne : q.labels ≠ q'.labels := fun he => h.ne (ext' hl he)
    have := card_lt_card (hs.ssubset_of_ne hne)
    omega

theorem rank_lt (q : LevelPoset G t r α hr) : q.rank < α + t * (r - 1) := by
  have h1 := q.level_le
  have h2 := KneserHypergraph.card_le_of_mem_targetCx hr q.labels_mem
  have h3 : 0 < q.labels.card := q.labels_mem.1.card_pos
  unfold rank
  omega

variable [Group G]

instance : MulAction G (LevelPoset G t r α hr) where
  smul g q := ⟨toLex (q.level, q.labels.map ⟨(g • ·), MulAction.injective g⟩), q.level_le,
    fun h => (card_map _).trans (q.card_labels h),
    IsSimplicialAction.smul_mem (K := KneserHypergraph.targetCx G t r hr) g q.labels_mem⟩
  one_smul q := ext' rfl (Sarkaria.map_one_smul q.labels)
  mul_smul g h q := ext' rfl (Sarkaria.map_smul_map g h q.labels).symm

@[simp] theorem level_smul (g : G) (q : LevelPoset G t r α hr) : (g • q).level = q.level := rfl

theorem labels_smul (g : G) (q : LevelPoset G t r α hr) :
    (g • q).labels = q.labels.map ⟨(g • ·), MulAction.injective g⟩ := rfl

instance : CovariantClass G (LevelPoset G t r α hr) (· • ·) (· ≤ ·) :=
  ⟨fun g q q' h => by
    rw [le_iff] at h ⊢
    simpa only [level_smul, labels_smul, map_subset_map] using h⟩

/-- The action on the poset is free if every nontrivial element of `G` has order at least `r`. -/
theorem eq_one_of_smul_le (hord : ∀ g : G, g ≠ 1 → r ≤ orderOf g) (g : G)
    (q : LevelPoset G t r α hr) (h : g • q ≤ q) : g = 1 := by
  rw [le_iff, level_smul, labels_smul] at h
  have hs := (h.resolve_left (lt_irrefl _)).2
  exact IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization
    (isFreeAction_targetCx hr hord) g q.labels_mem (eq_of_subset_of_card_le hs (card_map _).ge)

end LevelPoset

end Target

/-! ### Classes and labels in a face of the join -/

section Classes

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {ι : Type*} [DecidableEq ι]
  (col : Fin n → ι)

/-- The pairs of a class and a label that occur in a partial labelling. -/
def classLabels (A : Finset (Σ _ : Fin n, G)) : Finset (ι × G) := A.image fun v => (col v.1, v.2)

/-- The labels of a class. -/
def labelsAt (T : Finset (ι × G)) (i : ι) : Finset G := univ.filter fun g => (i, g) ∈ T

variable {col}

omit [Fintype G] in
theorem mem_classLabels {A : Finset (Σ _ : Fin n, G)} {i : ι} {g : G} :
    (i, g) ∈ classLabels col A ↔ ∃ v, col v = i ∧ (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A := by
  simp only [classLabels, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, a⟩, h, h1, rfl⟩
    exact ⟨v, h1, h⟩
  · rintro ⟨v, h1, h⟩
    exact ⟨_, h, h1, rfl⟩

omit [Fintype G] in
theorem classLabels_mono {A B : Finset (Σ _ : Fin n, G)} (h : A ⊆ B) :
    classLabels col A ⊆ classLabels col B := image_subset_image h

theorem mem_labelsAt {T : Finset (ι × G)} {i : ι} {g : G} : g ∈ labelsAt T i ↔ (i, g) ∈ T := by
  simp [labelsAt]

/-- If all labels occur in a class with at most as many elements as there are labels, then all
elements of the class are labelled. -/
theorem exists_label_of_labelsAt_eq_univ {A : Finset (Σ _ : Fin n, G)}
    (hA : Set.InjOn Sigma.fst (A : Set (Σ _ : Fin n, G))) {i : ι}
    (hi : (univ.filter fun v => col v = i).card ≤ Fintype.card G)
    (h : labelsAt (classLabels col A) i = univ) {v : Fin n} (hv : col v = i) :
    ∃ g, (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A := by
  have hex : ∀ g : G, ∃ v, col v = i ∧ (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A := fun g =>
    mem_classLabels.mp (mem_labelsAt.mp (h ▸ mem_univ g))
  choose w hw hwA using hex
  have hinj : Function.Injective w := fun a b hab => by
    have := hA (hwA a) (hwA b) hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
  have heq : univ.image w = univ.filter fun v => col v = i := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨g, -, rfl⟩ := mem_image.mp hx
      simp [hw]
    · rwa [card_image_of_injective _ hinj, card_univ]
  obtain ⟨g, -, rfl⟩ := mem_image.mp (heq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩)
  exact ⟨g, hwA g⟩

variable [Group G]

omit [Fintype G] in
theorem mem_classLabels_map_smul {A : Finset (Σ _ : Fin n, G)} {i : ι} {g a : G} :
    (i, a) ∈ classLabels col (A.map ⟨(g • ·), MulAction.injective g⟩) ↔
      (i, g⁻¹ * a) ∈ classLabels col A := by
  simp only [mem_classLabels, mem_map_smul]

theorem labelsAt_classLabels_map_smul (A : Finset (Σ _ : Fin n, G)) (i : ι) (g : G) :
    labelsAt (classLabels col (A.map ⟨(g • ·), MulAction.injective g⟩)) i =
      (labelsAt (classLabels col A) i).map ⟨(g * ·), mul_right_injective g⟩ := by
  ext a
  rw [mem_labelsAt, mem_classLabels_map_smul, Finset.mem_map]
  constructor
  · intro h
    exact ⟨g⁻¹ * a, mem_labelsAt.mpr h, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    simpa using mem_labelsAt.mp hb

omit [Fintype G] in
theorem image_fst_classLabels_map_smul (A : Finset (Σ _ : Fin n, G)) (g : G) :
    (classLabels col (A.map ⟨(g • ·), MulAction.injective g⟩)).image Prod.fst =
      (classLabels col A).image Prod.fst := by
  ext i
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_classLabels_map_smul]
  exact ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨g * a, by simpa using h⟩⟩

omit [Fintype G] in
theorem card_classLabels_map_smul (A : Finset (Σ _ : Fin n, G)) (g : G) :
    (classLabels col (A.map ⟨(g • ·), MulAction.injective g⟩)).card =
      (classLabels col A).card := by
  refine card_bij' (fun q _ => (q.1, g⁻¹ * q.2)) (fun q _ => (q.1, g * q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, a⟩ h
    exact mem_classLabels_map_smul.mp h
  · rintro ⟨i, a⟩ h
    exact mem_classLabels_map_smul.mpr (by simpa using h)
  · simp
  · simp

end Classes

/-! ### The direction of a face -/

section Direction

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)

/-- A selected element of a set of classes. -/
def selectClass (T : Finset ι) : ι := if h : T.Nonempty then h.choose else col 0

/-- A selected element of a class. -/
def selectElement (i : ι) : Fin (N + 1) :=
  open Classical in if h : ∃ v, col v = i then h.choose else 0

/-- The label of an element in a partial labelling. -/
def labelAt {G : Type} [Group G] (A : Finset (Σ _ : Fin (N + 1), G)) (v : Fin (N + 1)) : G :=
  open Classical in if h : ∃ g, (⟨v, g⟩ : Σ _ : Fin (N + 1), G) ∈ A then h.choose else 1

theorem labelAt_eq {G : Type} [Group G] {A : Finset (Σ _ : Fin (N + 1), G)}
    (hA : Set.InjOn Sigma.fst (A : Set (Σ _ : Fin (N + 1), G))) {v : Fin (N + 1)} {g : G}
    (h : (⟨v, g⟩ : Σ _ : Fin (N + 1), G) ∈ A) : labelAt A v = g := by
  have hex : ∃ g, (⟨v, g⟩ : Σ _ : Fin (N + 1), G) ∈ A := ⟨g, h⟩
  rw [labelAt, dite_eq_left hex]
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hA hex.choose_spec h rfl)).2

/-- The direction of a partial labelling: the average of the labels in a selected class, or the
label of a selected element of this class if all labels occur. -/
def direction (A : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))) :
    Multiplicative (ZMod p) :=
  let i := selectClass col ((classLabels col A).image Prod.fst)
  if labelsAt (classLabels col A) i = univ then labelAt A (selectElement col i)
  else average (labelsAt (classLabels col A) i)

variable {col}

theorem labelsAt_selectClass_nonempty {A : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))}
    (hA : A.Nonempty) : (labelsAt (classLabels col A)
      (selectClass col ((classLabels col A).image Prod.fst))).Nonempty := by
  have h : ((classLabels col A).image Prod.fst).Nonempty := (hA.image _).image _
  have hs := h.choose_spec
  rw [selectClass, dite_eq_left h]
  obtain ⟨⟨i, g⟩, hq, he⟩ := mem_image.mp hs
  exact ⟨g, mem_labelsAt.mpr (by rw [← he]; exact hq)⟩

theorem col_selectElement {i : ι} (h : ∃ v, col v = i) : col (selectElement col i) = i := by
  rw [selectElement, dite_eq_left h]
  exact h.choose_spec

theorem exists_label_selectElement {A : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))}
    (hA : A ∈ GIndex.E (Multiplicative (ZMod p)) N)
    (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ p) {i : ι}
    (h : labelsAt (classLabels col A) i = univ) :
    (⟨selectElement col i, labelAt A (selectElement col i)⟩ :
      Σ _ : Fin (N + 1), Multiplicative (ZMod p)) ∈ A := by
  have hA' := (TauCeti.mem_indexedJoin_iff.mp hA).2
  obtain ⟨v, hv, -⟩ := mem_classLabels.mp (mem_labelsAt.mp (h ▸ mem_univ 1))
  obtain ⟨g, hg⟩ := exists_label_of_labelsAt_eq_univ hA'
    (by simpa [ZMod.card] using hcol i) h (col_selectElement ⟨v, hv⟩)
  rwa [labelAt_eq hA' hg]

/-- The direction is equivariant. -/
theorem direction_map_smul (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ p)
    {A : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))}
    (hA : A ∈ GIndex.E (Multiplicative (ZMod p)) N) (g : Multiplicative (ZMod p)) :
    direction col (A.map ⟨(g • ·), MulAction.injective g⟩) = g * direction col A := by
  have hne := labelsAt_selectClass_nonempty (col := col) (TauCeti.mem_indexedJoin_iff.mp hA).1
  have hgA := IsSimplicialAction.smul_mem (K := GIndex.E (Multiplicative (ZMod p)) N) g hA
  simp only [direction, image_fst_classLabels_map_smul, labelsAt_classLabels_map_smul]
  generalize selectClass col ((classLabels col A).image Prod.fst) = i at *
  by_cases h : labelsAt (classLabels col A) i = univ
  · have h' : (labelsAt (classLabels col A) i).map ⟨(g * ·), mul_right_injective g⟩ = univ := by
      rw [h]
      exact map_univ_equiv (Equiv.mulLeft g)
    rw [ite_eq_left h, ite_eq_left h']
    refine labelAt_eq (TauCeti.mem_indexedJoin_iff.mp hgA).2 ?_
    rw [mem_map_smul, inv_mul_cancel_left]
    exact exists_label_selectElement hA hcol h
  · have h' : (labelsAt (classLabels col A) i).map ⟨(g * ·), mul_right_injective g⟩ ≠ univ := by
      intro h'
      apply h
      apply eq_univ_of_card
      rw [← card_map ⟨(g * ·), mul_right_injective g⟩, h', card_univ]
    rw [ite_eq_right h, ite_eq_right h', average_map_smul hne h]

/-- The direction does not change if elements are added and no new pair of a class and a label
occurs. -/
theorem direction_eq_of_subset (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ p)
    {A B : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))}
    (hA : A ∈ GIndex.E (Multiplicative (ZMod p)) N)
    (hB : B ∈ GIndex.E (Multiplicative (ZMod p)) N) (hAB : A ⊆ B)
    (h : classLabels col A = classLabels col B) : direction col A = direction col B := by
  simp only [direction, ← h]
  split_ifs with hi
  · exact (labelAt_eq (TauCeti.mem_indexedJoin_iff.mp hB).2
      (hAB (exists_label_selectElement hA hcol hi))).symm
  · rfl

end Direction

/-! ### The labelling map and the bound -/

section Bound

variable {p : ℕ} [Fact p.Prime] {N k t : ℕ} {ι : Type*} [DecidableEq ι] {col : Fin (N + 1) → ι}

/-- The pairs of a color and a label `g` such that some transversal `k`-set of this color consists
of elements with the label `g`. -/
def colorLabels {G : Type} [Fintype G] {n : ℕ} (col : Fin n → ι) (k t : ℕ)
    (c : Finset (Fin n) → ℕ) (A : Finset (Σ _ : Fin n, G)) : Finset (Σ _ : Fin t, G) :=
  open Classical in univ.filter fun q => ∃ F : Finset (Fin n),
    (F.card = k ∧ IsTransversal col F) ∧ (∀ v ∈ F, (⟨v, q.2⟩ : Σ _ : Fin n, G) ∈ A) ∧ c F = q.1

omit [DecidableEq ι] in
theorem mem_colorLabels {G : Type} [Fintype G] {n : ℕ} {col : Fin n → ι} {c : Finset (Fin n) → ℕ}
    {A : Finset (Σ _ : Fin n, G)} {q : Σ _ : Fin t, G} :
    q ∈ colorLabels col k t c A ↔ ∃ F : Finset (Fin n), (F.card = k ∧ IsTransversal col F) ∧
      (∀ v ∈ F, (⟨v, q.2⟩ : Σ _ : Fin n, G) ∈ A) ∧ c F = q.1 := by
  simp [colorLabels]

omit [DecidableEq ι] in
theorem colorLabels_mono {G : Type} [Fintype G] {n : ℕ} {col : Fin n → ι}
    {c : Finset (Fin n) → ℕ} {A B : Finset (Σ _ : Fin n, G)} (h : A ⊆ B) :
    colorLabels col k t c A ⊆ colorLabels col k t c B := fun q hq => by
  rw [mem_colorLabels] at hq ⊢
  obtain ⟨F, hF, hFA, hc⟩ := hq
  exact ⟨F, hF, fun v hv => h (hFA v hv), hc⟩

omit [DecidableEq ι] in
theorem colorLabels_map_smul {G : Type} [Fintype G] [Group G] {n : ℕ} {col : Fin n → ι}
    {c : Finset (Fin n) → ℕ} (A : Finset (Σ _ : Fin n, G)) (g : G) :
    colorLabels col k t c (A.map ⟨(g • ·), MulAction.injective g⟩) =
      (colorLabels col k t c A).map ⟨(g • ·), MulAction.injective g⟩ := by
  ext ⟨j, a⟩
  rw [mem_map_smul, mem_colorLabels, mem_colorLabels]
  simp only [mem_map_smul]

/-- If more than `p (k - 1)` pairs of a class and a label occur, then some transversal `k`-set has
only one label. -/
theorem exists_transversal_of_lt_card {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    {col : Fin n → ι} {A : Finset (Σ _ : Fin n, G)} (hk : 1 ≤ k)
    (h : Fintype.card G * (k - 1) < (classLabels col A).card) :
    ∃ (g : G) (F : Finset (Fin n)), (F.card = k ∧ IsTransversal col F) ∧
      ∀ v ∈ F, (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A := by
  classical
  obtain ⟨g, -, hg⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := classLabels col A) (t := univ) (f := Prod.snd) (n := k - 1) (fun _ _ => mem_univ _)
    (by simpa using h)
  let T := (univ.filter fun v : Fin n => (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A).image col
  have hT : k ≤ T.card := by
    have h1 : ((classLabels col A).filter fun q => q.2 = g).card ≤ T.card := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · rintro ⟨i, a⟩ hq
        obtain ⟨hq, he⟩ := mem_filter.mp (mem_coe.mp hq)
        rw [show a = g from he] at hq
        obtain ⟨v, hv, hvA⟩ := mem_classLabels.mp hq
        exact mem_coe.mpr (mem_image.mpr ⟨v, by simpa using hvA, hv⟩)
      · rintro ⟨i, a⟩ hq ⟨j, b⟩ hq' hij
        exact Prod.ext hij ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm)
    omega
  obtain ⟨T', hT', hcard⟩ := exists_subset_card_eq hT
  have hex : ∀ i ∈ T', ∃ v, (⟨v, g⟩ : Σ _ : Fin n, G) ∈ A ∧ col v = i := fun i hi => by
    obtain ⟨v, hv, he⟩ := mem_image.mp (hT' hi)
    exact ⟨v, by simpa using hv, he⟩
  have : Nonempty (Fin n) := by
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T'.card)
    exact ⟨(hex i hi).choose⟩
  choose! w hwA hw using hex
  have hinj : Set.InjOn w (T' : Set ι) := fun i hi j hj hij => by
    rw [← hw i hi, ← hw j hj, hij]
  refine ⟨g, T'.image w, ⟨by rw [card_image_of_injOn hinj, hcard], ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    rw [hw i hi, hw j hj] at hxy
    rw [hxy]
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hwA i hi

/-- For a proper coloring, every color occurs with at most `p - 1` labels. -/
theorem colorLabels_mem_targetCx (hk : 1 ≤ k) (hp : 2 ≤ p) {c : Finset (Fin (N + 1)) → ℕ}
    (hlt : ∀ σ ∈ {σ | σ ∈ kSets (N + 1) k ∧ IsTransversal col σ}, c σ < t)
    (hc : ∀ σ : Fin p → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ {σ | σ ∈ kSets (N + 1) k ∧ IsTransversal col σ}) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j))
    {A : Finset (Σ _ : Fin (N + 1), Multiplicative (ZMod p))}
    (hA : A ∈ GIndex.E (Multiplicative (ZMod p)) N)
    (h : p * (k - 1) < (classLabels col A).card) :
    colorLabels col k t c A ∈ KneserHypergraph.targetCx (Multiplicative (ZMod p)) t p hp := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨g, F, hF, hFA⟩ := exists_transversal_of_lt_card (col := col) (A := A) hk
      (by simpa [ZMod.card] using h)
    exact ⟨⟨⟨c F, hlt F hF⟩, g⟩, mem_colorLabels.mpr ⟨F, hF, hFA, rfl⟩⟩
  · by_contra! hle
    have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by simp [ZMod.card]
    have huniv : copiesOf (colorLabels col k t c A) j = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (hcard.le.trans hle))
    have hex : ∀ g, ∃ F : Finset (Fin (N + 1)), (F.card = k ∧ IsTransversal col F) ∧
        (∀ v ∈ F, (⟨v, g⟩ : Σ _ : Fin (N + 1), Multiplicative (ZMod p)) ∈ A) ∧ c F = j :=
      fun g => mem_colorLabels.mp (mem_copiesOf.mp (huniv ▸ mem_univ g))
    choose F hF hFA hFc using hex
    let e : Fin p ≃ Multiplicative (ZMod p) := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨a, b, hab⟩ := hc (fun i => F (e i)) (fun i => hF _) fun a b hne =>
      disjoint_left.mpr fun v hva hvb => hne <| e.injective <| eq_of_heq
        (Sigma.mk.inj_iff.mp
          ((TauCeti.mem_indexedJoin_iff.mp hA).2 (hFA _ v hva) (hFA _ v hvb) rfl)).2
    exact hab ((hFc _).trans (hFc _).symm)

/-- **The lower bound of arXiv:2002.01748 for a prime number of sets.** Let `p` be a prime number
and let the ground set be divided into classes of at most `p` elements. If the Kneser `p`-hypergraph
of the transversal `k`-sets, `k ≥ 1`, has a proper coloring with `t ≥ 1` colors, then the ground
set has at most `p (k - 1) + t (p - 1)` elements. -/
theorem le_of_familyColorable_prime (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ p)
    (hc : FamilyColorable p t {σ | σ ∈ kSets (N + 1) k ∧ IsTransversal col σ}) :
    N + 1 ≤ p * (k - 1) + t * (p - 1) := by
  classical
  obtain ⟨c, hlt, hc⟩ := hc
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : Nontrivial (Multiplicative (ZMod p)) := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact inferInstanceAs (Nontrivial (ZMod p))
  have hord : ∀ g : Multiplicative (ZMod p), g ≠ 1 → p ≤ orderOf g := fun g hg =>
    le_orderOf_zmod (Nat.Prime.minFac_eq Fact.out).ge g hg
  let j₀ : Fin t := ⟨0, ht⟩
  let L := LevelPoset (Multiplicative (ZMod p)) t p (p * (k - 1)) hp
  have hpos : ∀ A ∈ GIndex.E (Multiplicative (ZMod p)) N, 0 < (classLabels col A).card :=
    fun A hA => ((TauCeti.mem_indexedJoin_iff.mp hA).1.image _).card_pos
  let f : Face (GIndex.E (Multiplicative (ZMod p)) N).toPreAbstractSimplicialComplex → L :=
    fun σ => if h : (classLabels col σ.1).card ≤ p * (k - 1) then
      ⟨toLex ((classLabels col σ.1).card - 1, {⟨j₀, direction col σ.1⟩}), by
        have := hpos σ.1 σ.2
        exact ⟨by simp only [ofLex_toLex]; omega, fun _ => card_singleton _,
          (KneserHypergraph.targetCx _ t p hp).singleton_mem _⟩⟩
    else ⟨toLex (p * (k - 1), colorLabels col k t c σ.1), le_rfl, fun h => absurd h (lt_irrefl _),
      colorLabels_mem_targetCx hk hp hlt hc σ.2 (by omega)⟩
  have f_pos {σ} (h : (classLabels col σ.1).card ≤ p * (k - 1)) :
      (f σ).level = (classLabels col σ.1).card - 1 ∧
        (f σ).labels = {⟨j₀, direction col σ.1⟩} := by
    have e : f σ = _ := dite_eq_left h
    rw [e]
    exact ⟨rfl, rfl⟩
  have f_neg {σ} (h : ¬ (classLabels col σ.1).card ≤ p * (k - 1)) :
      (f σ).level = p * (k - 1) ∧ (f σ).labels = colorLabels col k t c σ.1 := by
    have e : f σ = _ := dite_eq_right h
    rw [e]
    exact ⟨rfl, rfl⟩
  have hmono : Monotone f := by
    intro σ τ hστ
    have hsub : σ.1 ⊆ τ.1 := hστ
    have hle := card_le_card (classLabels_mono (col := col) hsub)
    have h0 := hpos σ.1 σ.2
    rw [LevelPoset.le_iff]
    by_cases hτ : (classLabels col τ.1).card ≤ p * (k - 1)
    · rw [(f_pos (hle.trans hτ)).1, (f_pos (hle.trans hτ)).2, (f_pos hτ).1, (f_pos hτ).2]
      rcases hle.lt_or_eq with h | h
      · exact .inl (by omega)
      · refine .inr ⟨by omega, ?_⟩
        rw [direction_eq_of_subset hcol σ.2 τ.2 hsub
          (eq_of_subset_of_card_le (classLabels_mono hsub) h.ge)]
    · rw [(f_neg hτ).1, (f_neg hτ).2]
      by_cases hσ : (classLabels col σ.1).card ≤ p * (k - 1)
      · rw [(f_pos hσ).1]
        exact .inl (by omega)
      · rw [(f_neg hσ).1, (f_neg hσ).2]
        exact .inr ⟨rfl, colorLabels_mono hsub⟩
  let _ := faceMulActionPre (G := Multiplicative (ZMod p)) (GIndex.E (Multiplicative (ZMod p)) N)
  have hsmul : ∀ (g : Multiplicative (ZMod p)) (σ), f (g • σ) = g • f σ := by
    intro g σ
    have hval : (g • σ).1 = σ.1.map ⟨(g • ·), MulAction.injective g⟩ := rfl
    have hcard : (classLabels col (g • σ).1).card = (classLabels col σ.1).card := by
      rw [hval, card_classLabels_map_smul]
    by_cases h : (classLabels col σ.1).card ≤ p * (k - 1)
    · refine LevelPoset.ext' ?_ ?_
      · rw [LevelPoset.level_smul, (f_pos (hcard.trans_le h)).1, (f_pos h).1, hcard]
      · rw [LevelPoset.labels_smul, (f_pos (hcard.trans_le h)).2, (f_pos h).2, map_singleton,
          hval, direction_map_smul hcol σ.2]
        rfl
    · have h' : ¬ (classLabels col (g • σ).1).card ≤ p * (k - 1) := by rwa [hcard]
      refine LevelPoset.ext' ?_ ?_
      · rw [LevelPoset.level_smul, (f_neg h').1, (f_neg h).1]
      · rw [LevelPoset.labels_smul, (f_neg h').2, (f_neg h).2, hval, colorLabels_map_smul]
  have := lt_of_equivariant_monotone_of_free (Q := L) (LevelPoset.eq_one_of_smul_le hord)
    LevelPoset.rank LevelPoset.rank_strictMono LevelPoset.rank_lt ⟨f, hmono⟩ hsmul
  omega

end Bound

end TopComb.TransversalKneser
