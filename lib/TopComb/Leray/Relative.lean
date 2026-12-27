module

public import TopComb.Leray.Basic

/-!
# Relative Leray numbers

Let `X` and `Y` be complexes on a finite set `V`. The complex `X` is `d`-Leray relative to `Y` if
the reduced homology of `X[V ∖ σ]` vanishes in all degrees at least `d` for every face `σ` of `Y`.
For `Y = 2^V` these are the `d`-Leray complexes.

* `TopComb.Leray.IsRelativeLeray R d V Y X`: **`X` is `d`-Leray relative to `Y`** over `R`;
* `TopComb.Leray.relativeLerayNumber R V Y X`: the **relative Leray number** `L_Y(X)`, the least
  such `d`, as an element of `ℕ∞`; `TopComb.Leray.relativeLerayNumber_le_iff`;
* `TopComb.Leray.LinkDeletionVanishing R d V A k₁ k₂ X`: the reduced homology of the link of `σ₂` in
  `X[V ∖ σ₁]` vanishes in all degrees at least `d` for all disjoint subsets `σ₁`, `σ₂` of `A` with
  at most `k₁` and at most `k₂` elements;
* `TopComb.Leray.linkDeletionVanishing_add_one_iff`: this property for `(k₁, k₂ + 1)` is equivalent
  to the property for `(k₁ + 1, k₂)`, so it depends only on `k₁ + k₂`
  (`TopComb.Leray.linkDeletionVanishing_iff_of_add_eq`);
* `TopComb.Leray.isRelativeLeray_iff_link`: **`X` is `d`-Leray relative to `Y` if and only if
  `H̃ᵢ(lk(X, σ); R) = 0` for all faces `σ` of `Y` and all `i ≥ d`**; for the numbers this is
  `TopComb.Leray.relativeLerayNumber_eq_iInf_link`;
* `TopComb.Leray.relativeLerayNumber_powerset`: `L_Y(X)` is the Leray number of `X` for `Y = 2^V`.

The complexes are families of finite sets closed under subsets, and coefficients are taken in a
commutative ring. The induction on the number of deleted vertices uses the sequence of a vertex, its
link and its deletion (`TopComb.Leray.acyc_vertexDeletion`, `TopComb.Leray.acyc_vertexLink`).

## References

* G. Kalai, R. Meshulam, *Relative Leray numbers via spectral sequences*, arXiv:2002.06630.
* G. Kalai, R. Meshulam, *Intersections of Leray complexes and regularity of monomial ideals*,
  J. Combin. Theory Ser. A 113 (2006), 1586–1592, arXiv:math/0601745.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-! ### Definitions -/

/-- The complex `X` on the finite set `V` is **`d`-Leray relative to `Y`** over `R` if the reduced
homology of `X[V ∖ σ]` with coefficients in `R` vanishes in all degrees at least `d` for every
`σ ∈ Y`. -/
def IsRelativeLeray (d : ℕ) (V : Finset α) (Y X : Set (Finset α)) : Prop :=
  ∀ σ ∈ Y, ∀ i, d ≤ i → HZero R (induced X (V \ σ)) i

/-- The **relative Leray number** `L_Y(X; R)` of a complex `X` on the finite set `V` with respect to
`Y` (Definition 1.5 of arXiv:2002.06630): the least natural number `d` such that `X` is `d`-Leray
relative to `Y`, and `⊤` if there is no such `d`. -/
def relativeLerayNumber (V : Finset α) (Y X : Set (Finset α)) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : IsRelativeLeray R d V Y X), (d : ℕ∞)

/-- The property `P_d(k₁, k₂)` of the pair `(X, A)`, for a complex `X` on `V` and a set `A`: the
reduced homology of the link of `σ₂` in `X[V ∖ σ₁]` vanishes in all degrees at least `d` for all
disjoint subsets `σ₁`, `σ₂` of `A` with `|σ₁| ≤ k₁` and `|σ₂| ≤ k₂`
(Definition 2.2 of arXiv:2002.06630). -/
def LinkDeletionVanishing (d : ℕ) (V A : Finset α) (k₁ k₂ : ℕ) (X : Set (Finset α)) : Prop :=
  ∀ σ₁ ⊆ A, ∀ σ₂ ⊆ A, Disjoint σ₁ σ₂ → #σ₁ ≤ k₁ → #σ₂ ≤ k₂ →
    ∀ i, d ≤ i → HZero R (link (induced X (V \ σ₁)) σ₂) i

variable {R} {X Y : Set (Finset α)} {V : Finset α} {d : ℕ}

/-! ### Elementary properties -/

theorem IsRelativeLeray.mono (h : IsRelativeLeray R d V Y X) {d' : ℕ} (hd : d ≤ d') :
    IsRelativeLeray R d' V Y X := fun σ hσ i hi => h σ hσ i (hd.trans hi)

theorem IsRelativeLeray.anti (h : IsRelativeLeray R d V Y X) {Y' : Set (Finset α)} (hY : Y' ⊆ Y) :
    IsRelativeLeray R d V Y' X := fun σ hσ => h σ (hY hσ)

theorem relativeLerayNumber_le_iff :
    relativeLerayNumber R V Y X ≤ d ↔ IsRelativeLeray R d V Y X := by
  constructor
  · intro h
    by_contra hd
    have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ relativeLerayNumber R V Y X := le_iInf₂ fun d' h' => by
      rw [Nat.cast_le]
      by_contra hlt
      exact hd (h'.mono (by omega))
    have h2 := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · exact fun h => iInf₂_le d h

theorem IsRelativeLeray.relativeLerayNumber_le (h : IsRelativeLeray R d V Y X) :
    relativeLerayNumber R V Y X ≤ d := relativeLerayNumber_le_iff.2 h

/-- Relative Leray numbers are monotone in the second complex. -/
theorem relativeLerayNumber_mono {Y' : Set (Finset α)} (hY : Y' ⊆ Y) :
    relativeLerayNumber R V Y' X ≤ relativeLerayNumber R V Y X :=
  le_iInf₂ fun _ hd => (hd.anti hY).relativeLerayNumber_le

/-- A `d`-Leray complex is `d`-Leray relative to every family. -/
theorem IsLeray.isRelativeLeray (h : IsLeray R d X) (V : Finset α) (Y : Set (Finset α)) :
    IsRelativeLeray R d V Y X := fun σ _ => h (V \ σ)

theorem relativeLerayNumber_le_lerayNumber (V : Finset α) (X Y : Set (Finset α)) :
    relativeLerayNumber R V Y X ≤ lerayNumber R X :=
  le_iInf₂ fun _ hd => (hd.isRelativeLeray V Y).relativeLerayNumber_le

/-- Every complex on `V` is `|V|`-Leray relative to every family. -/
theorem isRelativeLeray_card (V : Finset α) (X Y : Set (Finset α)) :
    IsRelativeLeray R #V V Y X := fun σ _ i hi => acyc_of_card_ne fun s hs => by
  have := card_le_card (hs.2.trans sdiff_subset)
  omega

theorem relativeLerayNumber_ne_top : relativeLerayNumber R V Y X ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top #V) (isRelativeLeray_card V X Y).relativeLerayNumber_le

/-- The relative Leray number is attained. -/
theorem exists_relativeLerayNumber_eq (R : Type*) [CommRing R] (V : Finset α)
    (Y X : Set (Finset α)) :
    ∃ d : ℕ, relativeLerayNumber R V Y X = d ∧ IsRelativeLeray R d V Y X := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (relativeLerayNumber_ne_top (R := R) (V := V)
    (Y := Y) (X := X))
  exact ⟨d, hd.symm, relativeLerayNumber_le_iff.1 hd.symm.le⟩

omit [LinearOrder α] in
theorem induced_eq_self {V : Finset α} (hXV : ∀ s ∈ X, s ⊆ V) : induced X V = X :=
  Set.Subset.antisymm induced_subset fun s hs => ⟨hs, hXV s hs⟩

/-- For `Y = 2^V` a complex on `V` is `d`-Leray relative to `Y` if and only if it is `d`-Leray. -/
theorem isRelativeLeray_powerset_iff (hXV : ∀ s ∈ X, s ⊆ V) :
    IsRelativeLeray R d V {σ | σ ⊆ V} X ↔ IsLeray R d X := by
  refine ⟨fun h W i hi => ?_, fun h => h.isRelativeLeray V _⟩
  have h1 := h (V \ W) sdiff_subset i hi
  rwa [sdiff_sdiff_right_self, ← induced_induced, induced_eq_self hXV] at h1

/-- For `Y = 2^V` the relative Leray number is the Leray number. -/
theorem relativeLerayNumber_powerset (hXV : ∀ s ∈ X, s ⊆ V) :
    relativeLerayNumber R V {σ | σ ⊆ V} X = lerayNumber R X := by
  simp only [relativeLerayNumber, lerayNumber, isRelativeLeray_powerset_iff hXV]

/-! ### Deletions and links -/

theorem vertexDeletion_link_induced {σ₁ σ₂ : Finset α} {v : α} (hv : v ∉ σ₂) :
    vertexDeletion (link (induced X (V \ σ₁)) σ₂) v =
      link (induced X (V \ insert v σ₁)) σ₂ := by
  ext s
  simp only [mem_vertexDeletion, mem_link, mem_induced, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [sdiff_insert, subset_erase, mem_union, not_or, and_iff_left hv]

/-- **Exchange of deletions and links** (Proposition 2.3 of arXiv:2002.06630). For a complex `X` on
`V` and a set `A` the properties `P_d(k₁, k₂ + 1)` and `P_d(k₁ + 1, k₂)` are equivalent. -/
theorem linkDeletionVanishing_add_one_iff (hX : IsLowerSet X) (V A : Finset α) (d k₁ k₂ : ℕ) :
    LinkDeletionVanishing R d V A k₁ (k₂ + 1) X ↔ LinkDeletionVanishing R d V A (k₁ + 1) k₂ X := by
  have hL : ∀ σ₁ σ₂, IsLowerSet (link (induced X (V \ σ₁)) σ₂) := fun σ₁ σ₂ =>
    isLowerSet_link (isLowerSet_induced hX _) σ₂
  constructor
  · intro h τ₁ hτ₁ τ₂ hτ₂ hdisj h1 h2 i hi
    rcases Nat.lt_or_ge k₁ #τ₁ with hlt | hle
    · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #τ₁)
      have hvτ₂ : v ∉ τ₂ := disjoint_left.1 hdisj hv
      have hsub : τ₁.erase v ⊆ A := (erase_subset v τ₁).trans hτ₁
      have hcard : #(τ₁.erase v) ≤ k₁ := by rw [card_erase_of_mem hv]; omega
      have hd' : Disjoint (τ₁.erase v) τ₂ := hdisj.mono_left (erase_subset v τ₁)
      rw [← insert_erase hv, ← vertexDeletion_link_induced hvτ₂]
      refine acyc_vertexDeletion (hL _ _) (h _ hsub _ hτ₂ hd' hcard (by omega) i hi) ?_
      rw [← link_insert hvτ₂]
      refine h _ hsub _ (insert_subset (hτ₁ hv) hτ₂) ?_ hcard ?_ i hi
      · exact disjoint_insert_right.2 ⟨notMem_erase v τ₁, hd'⟩
      · rw [card_insert_of_notMem hvτ₂]; omega
    · exact h _ hτ₁ _ hτ₂ hdisj hle (by omega) i hi
  · intro h σ₁ hσ₁ σ₂ hσ₂ hdisj h1 h2 i hi
    rcases Nat.lt_or_ge k₂ #σ₂ with hlt | hle
    · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #σ₂)
      have hvσ₁ : v ∉ σ₁ := disjoint_right.1 hdisj hv
      have hsub : σ₂.erase v ⊆ A := (erase_subset v σ₂).trans hσ₂
      have hcard : #(σ₂.erase v) ≤ k₂ := by rw [card_erase_of_mem hv]; omega
      have hd' : Disjoint σ₁ (σ₂.erase v) := hdisj.mono_right (erase_subset v σ₂)
      rw [← insert_erase hv, link_insert (notMem_erase v σ₂)]
      refine acyc_vertexLink (hL _ _) (h _ hσ₁ _ hsub hd' (by omega) hcard (i + 1) (by omega)) ?_
      rw [vertexDeletion_link_induced (notMem_erase v σ₂)]
      refine h _ (insert_subset (hσ₂ hv) hσ₁) _ hsub ?_ ?_ hcard i hi
      · exact disjoint_insert_left.2 ⟨notMem_erase v σ₂, hd'⟩
      · rw [card_insert_of_notMem hvσ₁]; omega
    · exact h _ hσ₁ _ hσ₂ hdisj (by omega) hle i hi

theorem linkDeletionVanishing_zero_add_iff (hX : IsLowerSet X) (V A : Finset α) (d k₁ k₂ : ℕ) :
    LinkDeletionVanishing R d V A 0 (k₁ + k₂) X ↔ LinkDeletionVanishing R d V A k₁ k₂ X := by
  induction k₁ generalizing k₂ with
  | zero => rw [zero_add]
  | succ k₁ ih =>
    rw [← linkDeletionVanishing_add_one_iff hX, ← ih, Nat.add_right_comm, Nat.add_assoc]

/-- The property `P_d(k₁, k₂)` depends only on the sum `k₁ + k₂`. -/
theorem linkDeletionVanishing_iff_of_add_eq (hX : IsLowerSet X) (V A : Finset α) (d : ℕ)
    {k₁ k₂ l₁ l₂ : ℕ} (h : k₁ + k₂ = l₁ + l₂) :
    LinkDeletionVanishing R d V A k₁ k₂ X ↔ LinkDeletionVanishing R d V A l₁ l₂ X := by
  rw [← linkDeletionVanishing_zero_add_iff hX, h, linkDeletionVanishing_zero_add_iff hX]

/-- For one set `A` in place of `Y`: the homology of `X[V ∖ σ]` vanishes in degrees at least `d` for
all subsets `σ` of `A` if and only if the homology of the links of all these subsets does. -/
theorem forall_subset_hZero_induced_iff_link (hX : IsLowerSet X) (hXV : ∀ s ∈ X, s ⊆ V)
    (A : Finset α) : (∀ σ ⊆ A, ∀ i, d ≤ i → HZero R (induced X (V \ σ)) i) ↔
      ∀ σ ⊆ A, ∀ i, d ≤ i → HZero R (link X σ) i := by
  have h1 : LinkDeletionVanishing R d V A #A 0 X ↔
      ∀ σ ⊆ A, ∀ i, d ≤ i → HZero R (induced X (V \ σ)) i := by
    constructor
    · intro h σ hσ i hi
      have := h σ hσ ∅ (empty_subset A) (disjoint_empty_right σ) (card_le_card hσ) le_rfl i hi
      rwa [link_empty] at this
    · intro h σ₁ hσ₁ σ₂ _ _ _ h2 i hi
      rw [card_eq_zero.1 (Nat.le_zero.1 h2), link_empty]
      exact h σ₁ hσ₁ i hi
  have h2 : LinkDeletionVanishing R d V A 0 #A X ↔
      ∀ σ ⊆ A, ∀ i, d ≤ i → HZero R (link X σ) i := by
    constructor
    · intro h σ hσ i hi
      have := h ∅ (empty_subset A) σ hσ (disjoint_empty_left σ) le_rfl (card_le_card hσ) i hi
      rwa [sdiff_empty, induced_eq_self hXV] at this
    · intro h σ₁ _ σ₂ hσ₂ _ h1 _ i hi
      rw [card_eq_zero.1 (Nat.le_zero.1 h1), sdiff_empty, induced_eq_self hXV]
      exact h σ₂ hσ₂ i hi
  rw [← h1, ← h2]
  exact linkDeletionVanishing_iff_of_add_eq hX V A d (Nat.add_comm _ _)

/-- **Relative Leray complexes and links** (Proposition 2.1 of arXiv:2002.06630). Let `X` and `Y` be
complexes on the finite set `V`. Then `X` is `d`-Leray relative to `Y` if and only if the reduced
homology of the link of `σ` in `X` vanishes in all degrees at least `d` for all faces `σ`
of `Y`. -/
theorem isRelativeLeray_iff_link (hX : IsLowerSet X) (hXV : ∀ s ∈ X, s ⊆ V) (hY : IsLowerSet Y) :
    IsRelativeLeray R d V Y X ↔ ∀ σ ∈ Y, ∀ i, d ≤ i → HZero R (link X σ) i := by
  constructor
  · intro h σ hσ
    exact (forall_subset_hZero_induced_iff_link hX hXV σ).1 (fun τ hτ => h τ (hY hτ hσ)) σ
      (Subset.refl σ)
  · intro h σ hσ
    exact (forall_subset_hZero_induced_iff_link hX hXV σ).2 (fun τ hτ => h τ (hY hτ hσ)) σ
      (Subset.refl σ)

/-- **Relative Leray numbers and links** (Proposition 2.1 of arXiv:2002.06630). For complexes `X`
and `Y` on the finite set `V` the relative Leray number `L_Y(X)` is the least `d` such that the
reduced homology of the link of `σ` in `X` vanishes in all degrees at least `d` for all faces `σ`
of `Y`. -/
theorem relativeLerayNumber_eq_iInf_link (hX : IsLowerSet X) (hXV : ∀ s ∈ X, s ⊆ V)
    (hY : IsLowerSet Y) : relativeLerayNumber R V Y X =
      ⨅ (d : ℕ) (_ : ∀ σ ∈ Y, ∀ i, d ≤ i → HZero R (link X σ) i), (d : ℕ∞) := by
  simp only [relativeLerayNumber, isRelativeLeray_iff_link hX hXV hY]

end TopComb.Leray
