import SphericalRips.RipsLawBand

/-!
# The color classes of a pentagon-free balancing polytope (Lemma `lem:colors`)

Manuscript, Section `sec:second`, Lemma `lem:colors`. Let `x : ι → ℝ^m` be a labeled tuple
(repeated labels allowed) and `S` a finite set of labels with a positive dependence, in the
no-small-circuit band (`NoSmall x S`), such that no two-face of the balancing polytope `P(S)` has
five or more vertices (`FewVerts x S`, the labeled form of pentagon-freeness). Then:

* `exists_isColoring` (**Lemma `lem:colors`**): the labels of `S` have a partition into
  `m + 1 = d + 1` nonempty groups, given by a coloring `c : ι → Fin (m + 1)`, such that the
  positive bases contained in `S` are exactly the transversals of the groups (`IsColoring`);
* `IsColoring.eq_iff`: two labels of `S` have the same color exactly when no positive basis
  contains both; so the partition is determined by the positive bases, and
  `IsColoring.exists_perm` shows that it is unique up to a permutation of the colors;
* `IsColoring.restrict`: the partition restricts to the partition of every sub-tuple with a
  positive dependence;
* `IsColoring.same_of_eq`: repeated points lie in one group.

The manuscript transports colors along the edges of `P(S)` and uses that the two-skeleton of a
polytope is simply connected. We argue directly by induction on `|S|`, removing a label `y`
that vanishes at some vertex. The color of `y` is the color of the label that `y` replaces in
the (unique) exchange at a positive basis of `S \ {y}` (`exists_exch`, `exch_unique`). That this
color does not depend on the basis is checked along single swaps between transversals, inside
the polygon spanned by `d + 3` labels, using only that edges are segments
(`not_three_verts`) and that polygons have at most four vertices (`exch_color_eq`). The positive
bases through `y` are reached from the facet `p_y = 0` by one edge (Lemma `lem:simple`,
`exists_adj_zero`).
-/

noncomputable section

open Finset

namespace SphericalRips.Law

section Colors

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}

/-! ## Positive bases inside `(m+2)`-sets -/

/-- A set of `m + 1` labels inside a set of `m + 2` labels omits exactly one of them. -/
theorem eq_erase_of_subset_card {B U : Finset ι} (hBU : B ⊆ U) (hc : B.card + 1 = U.card) :
    ∃ u ∈ U, B = U.erase u := by
  have h1 : (U \ B).card = 1 := by rw [card_sdiff_of_subset hBU]; omega
  obtain ⟨u, hu⟩ := card_eq_one.mp h1
  have huU : u ∈ U \ B := by rw [hu]; exact mem_singleton_self u
  obtain ⟨huU, huB⟩ := mem_sdiff.mp huU
  refine ⟨u, huU, eq_of_subset_of_card_le (fun l hl => mem_erase.mpr ⟨?_, hBU hl⟩) ?_⟩
  · rintro rfl; exact huB hl
  · rw [card_erase_of_mem huU]; omega

/-- **Edges are segments** (`not_three_verts`): a set of `m + 2` labels contains at most two
positive bases. -/
theorem basis_three (hN : NoSmall x S) {U : Finset ι} (hUS : U ⊆ S) (hU : U.card = m + 2)
    {B₁ B₂ B₃ : Finset ι} (h₁ : IsPosBasis x B₁) (h₂ : IsPosBasis x B₂) (h₃ : IsPosBasis x B₃)
    (s₁ : B₁ ⊆ U) (s₂ : B₂ ⊆ U) (s₃ : B₃ ⊆ U) (n₁₂ : B₁ ≠ B₂) (n₁₃ : B₁ ≠ B₃)
    (n₂₃ : B₂ ≠ B₃) : False := by
  obtain ⟨p₁, hp₁, e₁⟩ := h₁.exists_isVert (s₁.trans hUS)
  obtain ⟨p₂, hp₂, e₂⟩ := h₂.exists_isVert (s₂.trans hUS)
  obtain ⟨p₃, hp₃, e₃⟩ := h₃.exists_isVert (s₃.trans hUS)
  refine not_three_verts hN hU hp₁ hp₂ hp₃ (by rw [e₁]; exact s₁) (by rw [e₂]; exact s₂)
    (by rw [e₃]; exact s₃) ?_ ?_ ?_
  · rintro rfl; exact n₁₂ (e₁.symm.trans e₂)
  · rintro rfl; exact n₁₃ (e₁.symm.trans e₃)
  · rintro rfl; exact n₂₃ (e₂.symm.trans e₃)

/-- An edge through a vertex: a set of `m + 2` labels containing a positive basis contains a
second one. -/
theorem exists_other_basis (hN : NoSmall x S) {U B : Finset ι} (hUS : U ⊆ S)
    (hU : U.card = m + 2) (hB : IsPosBasis x B) (hBU : B ⊆ U) :
    ∃ B', IsPosBasis x B' ∧ B' ⊆ U ∧ B' ≠ B := by
  obtain ⟨p, hp, e⟩ := hB.exists_isVert (hBU.trans hUS)
  obtain ⟨q, hq, hqU, hqp⟩ := exists_exchange hN hp hUS hU (by rw [e]; exact hBU)
  refine ⟨spt S q, isPosBasis_spt_of_isVert hN hq, hqU, fun h => hqp ?_⟩
  exact hp.eq_of_spt_eq hN hq (h.trans e.symm)

/-- **Exchange** (the edge of `P(S)` at the vertex `B` leaving the facet `p_y = 0`): for a
positive basis `B ⊆ S` and a label `y ∈ S \ B`, some `z ∈ B` can be exchanged for `y`. -/
theorem exists_exch (hN : NoSmall x S) {B : Finset ι} (hB : IsPosBasis x B) (hBS : B ⊆ S)
    {y : ι} (hy : y ∈ S) (hyB : y ∉ B) : ∃ z ∈ B, IsPosBasis x (insert y (B.erase z)) := by
  have hU : (insert y B).card = m + 2 := by rw [card_insert_of_notMem hyB, hB.card]
  obtain ⟨B', hB', hB'U, hne⟩ :=
    exists_other_basis hN (insert_subset hy hBS) hU hB (subset_insert y B)
  obtain ⟨u, huU, rfl⟩ := eq_erase_of_subset_card hB'U (by rw [hB'.card, hU])
  have huy : u ≠ y := by
    rintro rfl; exact hne (by rw [erase_insert hyB])
  have huB : u ∈ B := by
    rcases mem_insert.mp huU with h | h
    · exact absurd h huy
    · exact h
  refine ⟨u, huB, ?_⟩
  rwa [erase_insert_of_ne (Ne.symm huy)] at hB'

/-- **Uniqueness of the exchange**: the label `z` of `exists_exch` is unique. -/
theorem exch_unique (hN : NoSmall x S) {B : Finset ι} (hB : IsPosBasis x B) (hBS : B ⊆ S)
    {y : ι} (hy : y ∈ S) (hyB : y ∉ B) {z z' : ι} (hz' : z' ∈ B)
    (h : IsPosBasis x (insert y (B.erase z))) (h' : IsPosBasis x (insert y (B.erase z'))) :
    z = z' := by
  by_contra hne
  have hU : (insert y B).card = m + 2 := by rw [card_insert_of_notMem hyB, hB.card]
  have hsub : ∀ w, insert y (B.erase w) ⊆ insert y B :=
    fun w => insert_subset_insert y (erase_subset w B)
  refine basis_three hN (insert_subset hy hBS) hU hB h h' (subset_insert y B) (hsub z) (hsub z')
    ?_ ?_ ?_
  · intro e; exact hyB (e ▸ mem_insert_self y _)
  · intro e; exact hyB (e ▸ mem_insert_self y _)
  · intro e
    have h1 : z' ∈ insert y (B.erase z) :=
      mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hz'⟩)
    rw [e] at h1
    rcases mem_insert.mp h1 with h2 | h2
    · exact hyB (h2 ▸ hz')
    · exact (notMem_erase z' B) h2

/-! ## `FewVerts` in terms of positive bases -/

omit [DecidableEq ι] in
theorem mem_vertSupps_iff (hN : NoSmall x S) {T B : Finset ι} (hTS : T ⊆ S) :
    B ∈ vertSupps x S T ↔ B ⊆ T ∧ IsPosBasis x B := by
  classical
  rw [mem_vertSupps]
  constructor
  · rintro ⟨hBT, h⟩
    exact ⟨hBT, (isPosBasis_iff_exists_isVert hN (hBT.trans hTS)).mpr h⟩
  · rintro ⟨hBT, h⟩
    exact ⟨hBT, (isPosBasis_iff_exists_isVert hN (hBT.trans hTS)).mp h⟩

/-- The positive bases inside `T`. -/
def basesIn (x : ι → Eu m) (T : Finset ι) : Finset (Finset ι) := by
  classical exact T.powerset.filter fun B => IsPosBasis x B

omit [DecidableEq ι] in
theorem mem_basesIn {T B : Finset ι} : B ∈ basesIn x T ↔ B ⊆ T ∧ IsPosBasis x B := by
  classical
  unfold basesIn
  simp

omit [DecidableEq ι] in
theorem vertSupps_eq_basesIn (hN : NoSmall x S) {T : Finset ι} (hTS : T ⊆ S) :
    vertSupps x S T = basesIn x T := by
  ext B; rw [mem_vertSupps_iff hN hTS, mem_basesIn]

omit [DecidableEq ι] in
/-- `FewVerts` (no two-face with five or more vertices) says that every set of `m + 3` labels
contains at most four positive bases. -/
theorem fewVerts_iff (hN : NoSmall x S) :
    FewVerts x S ↔ ∀ T ⊆ S, T.card = m + 3 → (basesIn x T).card ≤ 4 := by
  constructor
  · intro h T hTS hT; rw [← vertSupps_eq_basesIn hN hTS]; exact h T hTS hT
  · intro h T hTS hT; rw [vertSupps_eq_basesIn hN hTS]; exact h T hTS hT

omit [DecidableEq ι] in
theorem FewVerts.mono (hN : NoSmall x S) (hF : FewVerts x S) {S' : Finset ι} (hS' : S' ⊆ S) :
    FewVerts x S' :=
  (fewVerts_iff (noSmall_mono hN hS')).mpr fun T hT hc =>
    (fewVerts_iff hN).mp hF T (hT.trans hS') hc

/-! ## The polygon step -/

/-- Four distinct elements of a set with at most four elements exhaust it. -/
theorem mem_of_card_le_four {α : Type*} [DecidableEq α] {F : Finset α} (hF : F.card ≤ 4)
    {a b c d w : α} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) (hw : w ∈ F)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    w = a ∨ w = b ∨ w = c ∨ w = d := by
  by_contra hne
  push Not at hne
  obtain ⟨hwa, hwb, hwc, hwd⟩ := hne
  have hsub : ({w, a, b, c, d} : Finset α) ⊆ F := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({w, a, b, c, d} : Finset α).card = 5 := by
    rw [card_insert_of_notMem (by simp [hwa, hwb, hwc, hwd]),
      card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_insert_of_notMem (by simp [hcd]),
      card_singleton]
  have := card_le_card hsub
  omega

/-- The case of a polygon in which the two exchanges replace different labels other than the
swapped ones: impossible when the polygon has at most four vertices. -/
theorem exch_aux2 (hN : NoSmall x S) (hF : FewVerts x S) {y : ι} (hy : y ∈ S)
    {B₁ B₂ : Finset ι} (h₁ : IsPosBasis x B₁) (h₂ : IsPosBasis x B₂) (s₁ : B₁ ⊆ S)
    (s₂ : B₂ ⊆ S) (y₁ : y ∉ B₁) (y₂ : y ∉ B₂) {u u' : ι} (hu : u ∈ B₁) (hu' : u' ∈ B₂)
    (hu'₁ : u' ∉ B₁) (he : B₁.erase u = B₂.erase u') {a₁ a₂ : ι} (ha₁ : a₁ ∈ B₁)
    (ha₂ : a₂ ∈ B₂) (hv₁ : IsPosBasis x (insert y (B₁.erase a₁)))
    (hv₂ : IsPosBasis x (insert y (B₂.erase a₂))) (hau : a₁ ≠ u) (ha : a₁ ≠ a₂) : False := by
  have hyu' : y ≠ u' := fun h => y₂ (h ▸ hu')
  have hB₂ : B₂ = insert u' (B₁.erase u) := by
    rw [he, insert_erase hu']
  set K := insert y (insert u' B₁) with hK
  have hKS : K ⊆ S := insert_subset hy (insert_subset (s₂ hu') s₁)
  have hKc : K.card = m + 3 := by
    rw [hK, card_insert_of_notMem, card_insert_of_notMem hu'₁, h₁.card]
    rw [mem_insert, not_or]; exact ⟨hyu', y₁⟩
  have ha₁B₂ : a₁ ∈ B₂ := by
    have : a₁ ∈ B₁.erase u := mem_erase.mpr ⟨hau, ha₁⟩
    rw [he] at this; exact (mem_erase.mp this).2
  set V₁ := insert y (B₁.erase a₁) with hV₁
  set V₂ := insert y (B₂.erase a₂) with hV₂
  have hB₁K : B₁ ⊆ K := (subset_insert u' B₁).trans (subset_insert y _)
  have hB₂K : B₂ ⊆ K := by
    rw [hB₂]; exact (insert_subset_insert u' (erase_subset u B₁)).trans (subset_insert y _)
  have hV₁K : V₁ ⊆ K :=
    insert_subset_insert y ((erase_subset a₁ B₁).trans (subset_insert u' B₁))
  have hV₂K : V₂ ⊆ K := insert_subset (mem_insert_self y _) ((erase_subset a₂ B₂).trans
    (hB₂K.trans (subset_refl K)) |>.trans (fun l hl => hl))
  have hyV₁ : y ∈ V₁ := mem_insert_self y _
  have hyV₂ : y ∈ V₂ := mem_insert_self y _
  have ha₁V₂ : a₁ ∈ V₂ := mem_insert_of_mem (mem_erase.mpr ⟨ha, ha₁B₂⟩)
  have ha₁V₁ : a₁ ∉ V₁ := by
    rw [hV₁, mem_insert, not_or]
    exact ⟨fun h => y₁ (h ▸ ha₁), notMem_erase a₁ B₁⟩
  have n12 : B₁ ≠ B₂ := fun h => hu'₁ (h ▸ hu')
  have n13 : B₁ ≠ V₁ := fun h => y₁ (h ▸ hyV₁)
  have n14 : B₁ ≠ V₂ := fun h => y₁ (h ▸ hyV₂)
  have n23 : B₂ ≠ V₁ := fun h => y₂ (h ▸ hyV₁)
  have n24 : B₂ ≠ V₂ := fun h => y₂ (h ▸ hyV₂)
  have n34 : V₁ ≠ V₂ := fun h => ha₁V₁ (h ▸ ha₁V₂)
  -- the second basis on the edge `V₁ ∪ {u'}`
  have hu'V₁ : u' ∉ V₁ := by
    rw [hV₁, mem_insert, not_or]
    exact ⟨Ne.symm hyu', fun h => hu'₁ (mem_of_mem_erase h)⟩
  have hUc : (insert u' V₁).card = m + 2 := by
    rw [card_insert_of_notMem hu'V₁, hV₁, card_insert_of_notMem
      (fun h => y₁ (mem_of_mem_erase h)), card_erase_of_mem ha₁, h₁.card]
    omega
  have hUK : insert u' V₁ ⊆ K := insert_subset (mem_insert_of_mem (mem_insert_self u' B₁)) hV₁K
  obtain ⟨W, hW, hWU, hWne⟩ :=
    exists_other_basis hN (hUK.trans hKS) hUc hv₁ (subset_insert u' V₁)
  have hFK := (fewVerts_iff hN).mp hF K hKS hKc
  have hmem : ∀ {B}, B ⊆ K → IsPosBasis x B → B ∈ basesIn x K :=
    fun hBK hB => mem_basesIn.mpr ⟨hBK, hB⟩
  have hWcases := mem_of_card_le_four hFK (hmem hB₁K h₁) (hmem hB₂K h₂) (hmem hV₁K hv₁)
    (hmem hV₂K hv₂) (hmem (hWU.trans hUK) hW) n12 n13 n14 n23 n24 n34
  have ha₁U : a₁ ∉ insert u' V₁ := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hu'₁ (h ▸ ha₁), ha₁V₁⟩
  rcases hWcases with rfl | rfl | rfl | rfl
  · exact ha₁U (hWU ha₁)
  · exact ha₁U (hWU ha₁B₂)
  · exact hWne rfl
  · exact ha₁U (hWU ha₁V₂)

/-- **The polygon step.** Let `B₂ = B₁ - u + u'` be adjacent positive bases avoiding `y`, and let
`a₁ ∈ B₁`, `a₂ ∈ B₂` be the labels exchanged for `y`. Then either both exchanges replace the
swapped labels, or they replace the same label. -/
theorem exch_color_eq (hN : NoSmall x S) (hF : FewVerts x S) {y : ι} (hy : y ∈ S)
    {B₁ B₂ : Finset ι} (h₁ : IsPosBasis x B₁) (h₂ : IsPosBasis x B₂) (s₁ : B₁ ⊆ S)
    (s₂ : B₂ ⊆ S) (y₁ : y ∉ B₁) (y₂ : y ∉ B₂) {u u' : ι} (hu : u ∈ B₁) (hu' : u' ∈ B₂)
    (hu₂ : u ∉ B₂) (hu'₁ : u' ∉ B₁) (he : B₁.erase u = B₂.erase u') {a₁ a₂ : ι}
    (ha₁ : a₁ ∈ B₁) (ha₂ : a₂ ∈ B₂) (hv₁ : IsPosBasis x (insert y (B₁.erase a₁)))
    (hv₂ : IsPosBasis x (insert y (B₂.erase a₂))) : (a₁ = u ∧ a₂ = u') ∨ a₁ = a₂ := by
  by_cases hau : a₁ = u
  · subst hau
    left
    refine ⟨rfl, exch_unique hN h₂ s₂ hy y₂ hu' hv₂ ?_⟩
    rwa [← he]
  by_cases hau' : a₂ = u'
  · subst hau'
    exact absurd (exch_unique hN h₁ s₁ hy y₁ hu hv₁ (by rwa [he])) hau
  right
  by_contra ha
  exact exch_aux2 hN hF hy h₁ h₂ s₁ s₂ y₁ y₂ hu hu' hu'₁ he ha₁ ha₂ hv₁ hv₂ hau ha

/-! ## Transversals and colorings -/

/-- `B` is a transversal of the coloring `c`: it has `m + 1` labels of distinct colors. -/
def IsTrans (c : ι → Fin (m + 1)) (B : Finset ι) : Prop := B.card = m + 1 ∧ Set.InjOn c B

/-- **The color classes of Lemma `lem:colors`**: `c` colors the labels of `S` with `m + 1 = d + 1`
colors, each used on `S`, such that the positive bases contained in `S` are exactly the
transversals. -/
def IsColoring (x : ι → Eu m) (S : Finset ι) (c : ι → Fin (m + 1)) : Prop :=
  (∀ B ⊆ S, IsPosBasis x B ↔ IsTrans c B) ∧ ∀ k, ∃ i ∈ S, c i = k

omit [DecidableEq ι] in
theorem IsTrans.image_eq {c : ι → Fin (m + 1)} {B : Finset ι} (h : IsTrans c B) :
    B.image c = univ := by
  classical
  refine eq_univ_of_card _ ?_
  rw [card_image_of_injOn h.2, h.1, Fintype.card_fin]

omit [DecidableEq ι] in
theorem IsTrans.exists_mem {c : ι → Fin (m + 1)} {B : Finset ι} (h : IsTrans c B)
    (k : Fin (m + 1)) : ∃ i ∈ B, c i = k := by
  classical
  have : k ∈ B.image c := by rw [h.image_eq]; exact mem_univ k
  simpa using this

theorem IsTrans.swap {c : ι → Fin (m + 1)} {B : Finset ι} (h : IsTrans c B) {u u' : ι}
    (hu : u ∈ B) (hu' : u' ∉ B) (hc : c u' = c u) : IsTrans c (insert u' (B.erase u)) := by
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem (fun h' => hu' (mem_of_mem_erase h')), card_erase_of_mem hu, h.1]
    omega
  · intro i hi j hj hij
    simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | ⟨hi, hiu⟩ <;> rcases hj with rfl | ⟨hj, hju⟩
    · rfl
    · exact absurd (h.2 hu hj (hc.symm.trans hij)) (Ne.symm hju)
    · exact absurd (h.2 hu hi (hc.symm.trans hij.symm)) (Ne.symm hiu)
    · exact h.2 hi hj hij

omit [DecidableEq ι] in
theorem isTrans_congr {c c' : ι → Fin (m + 1)} {B : Finset ι} (h : ∀ i ∈ B, c i = c' i) :
    IsTrans c B ↔ IsTrans c' B := by
  refine and_congr Iff.rfl ⟨fun hc i hi j hj hij => hc hi hj ?_,
    fun hc i hi j hj hij => hc hi hj ?_⟩
  · rw [h i hi, h j hj]; exact hij
  · rw [← h i hi, ← h j hj]; exact hij

/-! ## Existence of the coloring -/

/-- The color of the inserted label is well defined: along transversals of `c'` in
`S' = S \ {y}`, the label exchanged for `y` always has the color of the one exchanged at `B`. -/
theorem exch_color_const (hN : NoSmall x S) (hF : FewVerts x S) {y : ι} (hy : y ∈ S)
    {c' : ι → Fin (m + 1)} (hc' : IsColoring x (S.erase y) c') {B : Finset ι}
    (hB : IsPosBasis x B) (hBS : B ⊆ S.erase y) {w : ι} (hw : w ∈ B)
    (hwB : IsPosBasis x (insert y (B.erase w))) :
    ∀ B₁ ⊆ S.erase y, IsPosBasis x B₁ → ∀ a ∈ B₁, IsPosBasis x (insert y (B₁.erase a)) →
      c' a = c' w := by
  have hyS' : ∀ {B' : Finset ι}, B' ⊆ S.erase y → y ∉ B' := fun h hy' => by
    simpa using h hy'
  have hS'S : S.erase y ⊆ S := erase_subset y S
  intro B₁
  induction hn : (B₁ \ B).card using Nat.strong_induction_on generalizing B₁ with
  | _ n ih =>
  intro hB₁S hB₁ a ha hva
  by_cases h0 : n = 0
  · subst h0
    have hsub : B₁ ⊆ B := by
      intro l hl; by_contra hlB
      have : l ∈ B₁ \ B := mem_sdiff.mpr ⟨hl, hlB⟩
      rw [card_eq_zero.mp hn] at this; exact notMem_empty l this
    have heq : B₁ = B := eq_of_subset_of_card_le hsub (by rw [hB.card, hB₁.card])
    subst heq
    rw [exch_unique hN hB₁ (hB₁S.trans hS'S) hy (hyS' hB₁S) hw hva hwB]
  · obtain ⟨u, hu⟩ : (B₁ \ B).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨huB₁, huB⟩ := mem_sdiff.mp hu
    have hT₁ := ((hc'.1 B₁ hB₁S).mp hB₁)
    have hT := ((hc'.1 B hBS).mp hB)
    obtain ⟨u', hu'B, hcu'⟩ := hT.exists_mem (c' u)
    have hu'B₁ : u' ∉ B₁ := fun h => huB ((hT₁.2 huB₁ h hcu'.symm) ▸ hu'B)
    set B₂ := insert u' (B₁.erase u) with hB₂
    have hT₂ : IsTrans c' B₂ := hT₁.swap huB₁ hu'B₁ hcu'
    have hB₂S : B₂ ⊆ S.erase y :=
      insert_subset (hBS hu'B) ((erase_subset u B₁).trans hB₁S)
    have hB₂b : IsPosBasis x B₂ := (hc'.1 B₂ hB₂S).mpr hT₂
    have hcard : (B₂ \ B).card < n := by
      have : B₂ \ B ⊆ (B₁ \ B).erase u := by
        intro l hl
        obtain ⟨hl₂, hlB⟩ := mem_sdiff.mp hl
        rcases mem_insert.mp hl₂ with rfl | hl₁
        · exact absurd hu'B hlB
        · obtain ⟨hlu, hl₁⟩ := mem_erase.mp hl₁
          exact mem_erase.mpr ⟨hlu, mem_sdiff.mpr ⟨hl₁, hlB⟩⟩
      have := card_le_card this
      rw [card_erase_of_mem hu, hn] at this
      omega
    obtain ⟨a₂, ha₂, hva₂⟩ := exists_exch hN hB₂b (hB₂S.trans hS'S) hy (hyS' hB₂S)
    have ih₂ := ih _ hcard B₂ rfl hB₂S hB₂b a₂ ha₂ hva₂
    have hu'₂ : u' ∈ B₂ := mem_insert_self u' _
    have hu₂ : u ∉ B₂ := by
      rw [hB₂, mem_insert, not_or]
      exact ⟨fun h => hu'B₁ (h ▸ huB₁), notMem_erase u B₁⟩
    have he : B₁.erase u = B₂.erase u' := by
      rw [hB₂, erase_insert (fun h => hu'B₁ (mem_of_mem_erase h))]
    rcases exch_color_eq hN hF hy hB₁ hB₂b (hB₁S.trans hS'S) (hB₂S.trans hS'S) (hyS' hB₁S)
        (hyS' hB₂S) huB₁ hu'₂ hu₂ hu'B₁ he ha ha₂ hva hva₂ with ⟨rfl, rfl⟩ | rfl
    · rw [← ih₂, hcu']
    · exact ih₂

/-- The induction step of Lemma `lem:colors`: from a coloring of `S \ {y}` and a positive basis
avoiding `y`, a coloring of `S`. -/
theorem isColoring_insert (hN : NoSmall x S) (hF : FewVerts x S) {y : ι} (hy : y ∈ S)
    {B : Finset ι} (hB : IsPosBasis x B) (hBS : B ⊆ S.erase y) {c' : ι → Fin (m + 1)}
    (hc' : IsColoring x (S.erase y) c') : ∃ c, IsColoring x S c := by
  have hS'S : S.erase y ⊆ S := erase_subset y S
  have hyS' : ∀ {B' : Finset ι}, B' ⊆ S.erase y → y ∉ B' := fun h hy' => by
    simpa using h hy'
  obtain ⟨w, hwB, hw⟩ := exists_exch hN hB (hBS.trans hS'S) hy (hyS' hBS)
  have hconst := exch_color_const hN hF hy hc' hB hBS hwB hw
  set γ := c' w
  set c := Function.update c' y γ with hc
  have hcy : c y = γ := Function.update_self y γ c'
  have hcne : ∀ i, i ≠ y → c i = c' i := fun i hi => Function.update_of_ne hi γ c'
  have htr : ∀ {B' : Finset ι}, y ∉ B' → (IsTrans c B' ↔ IsTrans c' B') := fun h =>
    isTrans_congr fun i hi => hcne i fun e => h (e ▸ hi)
  have hsplit : ∀ {B' : Finset ι}, B' ⊆ S → y ∉ B' → B' ⊆ S.erase y := fun h hy' l hl =>
    mem_erase.mpr ⟨fun e => hy' (e ▸ hl), h hl⟩
  -- a vertex with `p_y = 0`
  obtain ⟨p₀, hp₀, hp₀B⟩ := hB.exists_isVert (hBS.trans hS'S)
  have hq : ∃ q, IsBal x S q ∧ q y = 0 := ⟨p₀, hp₀.1, hp₀.1.eq_zero_of_not_mem (by
    rw [hp₀B]; exact hyS' hBS)⟩
  refine ⟨c, fun B'' hB''S => ⟨fun hb => ?_, fun ht => ?_⟩, fun k => ?_⟩
  · -- positive bases are transversals
    by_cases hyB'' : y ∈ B''
    · obtain ⟨u, hu, hub⟩ := hb.exists_isVert hB''S
      have huy : 0 < u y := hu.1.pos_of_mem (by rw [hub]; exact hyB'')
      obtain ⟨z, hz, hzy, l, hzl⟩ := exists_adj_zero hN hF hq u hu huy
      set B₃ := spt S z with hB₃
      have hB₃b : IsPosBasis x B₃ := isPosBasis_spt_of_isVert hN hz
      have hyB₃ : y ∉ B₃ := fun h => (mem_spt.mp h).2 hzy
      have hB₃S : B₃ ⊆ S.erase y := hsplit (spt_subset z) hyB₃
      rw [hub] at hzl
      have hlB'' : l ∉ B''.erase y := by
        intro hl
        have hsub : B₃ ⊆ B''.erase y := by
          intro j hj
          rcases mem_insert.mp (hzl hj) with rfl | hj'
          · exact hl
          · exact mem_erase.mpr ⟨fun e => hyB₃ (e ▸ hj), hj'⟩
        have := card_le_card hsub
        rw [hB₃b.card, card_erase_of_mem hyB'', hb.card] at this
        omega
      have hB₃eq : B₃ = insert l (B''.erase y) := by
        refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
        · rcases mem_insert.mp (hzl hj) with rfl | hj'
          · exact mem_insert_self j _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hyB₃ (e ▸ hj), hj'⟩)
        · rw [card_insert_of_notMem hlB'', card_erase_of_mem hyB'', hb.card, hB₃b.card]; omega
      have hlB₃ : l ∈ B₃ := by rw [hB₃eq]; exact mem_insert_self l _
      have hB''eq : B'' = insert y (B₃.erase l) := by
        rw [hB₃eq, erase_insert hlB'', insert_erase hyB'']
      have hcl : c' l = γ := hconst B₃ hB₃S hB₃b l hlB₃ (hB''eq ▸ hb)
      have hT₃ : IsTrans c B₃ := (htr hyB₃).mpr ((hc'.1 B₃ hB₃S).mp hB₃b)
      rw [hB''eq]
      exact hT₃.swap hlB₃ hyB₃ (by rw [hcy, hcne l (fun e => hyB₃ (e ▸ hlB₃)), hcl])
    · exact (htr hyB'').mpr ((hc'.1 B'' (hsplit hB''S hyB'')).mp hb)
  · -- transversals are positive bases
    by_cases hyB'' : y ∈ B''
    · have hwy : w ≠ y := fun e => hyS' hBS (e ▸ hwB)
      have hwB'' : w ∉ B'' := fun h => hwy (ht.2 h hyB'' (by rw [hcy, hcne w hwy]))
      set T' := insert w (B''.erase y) with hT'
      have hyT' : y ∉ T' := by
        rw [hT', mem_insert, not_or]; exact ⟨Ne.symm hwy, notMem_erase y B''⟩
      have hT'S : T' ⊆ S.erase y :=
        hsplit (insert_subset (hS'S (hBS hwB)) ((erase_subset y B'').trans hB''S)) hyT'
      have hTT' : IsTrans c T' := ht.swap hyB'' hwB'' (by rw [hcy, hcne w hwy])
      have hT'c : IsTrans c' T' := (htr hyT').mp hTT'
      have hT'b : IsPosBasis x T' := (hc'.1 T' hT'S).mpr hT'c
      obtain ⟨a, haT', hva⟩ := exists_exch hN hT'b (hT'S.trans hS'S) hy hyT'
      have hca : c' a = c' w := hconst T' hT'S hT'b a haT' hva
      have haw : a = w := hT'c.2 haT' (mem_insert_self w _) hca
      subst haw
      have : insert y (T'.erase a) = B'' := by
        rw [hT', erase_insert (fun h => hwB'' (mem_of_mem_erase h)), insert_erase hyB'']
      rwa [this] at hva
    · exact (hc'.1 B'' (hsplit hB''S hyB'')).mpr ((htr hyB'').mp ht)
  · obtain ⟨i, hi, hik⟩ := hc'.2 k
    refine ⟨i, hS'S hi, ?_⟩
    rw [hcne i (fun e => hyS' (subset_refl _) (e ▸ hi)), hik]

/-- The coloring of a single positive basis. -/
theorem isColoring_of_basis {B : Finset ι} (hB : IsPosBasis x B) : ∃ c, IsColoring x B c := by
  let e : B ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB.card])
  let c : ι → Fin (m + 1) := fun i => if h : i ∈ B then e ⟨i, h⟩ else 0
  have hce : ∀ i (h : i ∈ B), c i = e ⟨i, h⟩ := fun i h => by simp [c, h]
  have hinj : Set.InjOn c B := by
    intro i hi j hj hij
    rw [hce i hi, hce j hj] at hij
    exact congrArg Subtype.val (e.injective hij)
  refine ⟨c, fun B' hB'B => ⟨fun h => ?_, fun h => ?_⟩, fun k => ?_⟩
  · have : B' = B := eq_of_subset_of_card_le hB'B (by rw [h.card, hB.card])
    subst this; exact ⟨hB.card, hinj⟩
  · have : B' = B := eq_of_subset_of_card_le hB'B (by rw [h.1, hB.card])
    subst this; exact hB
  · refine ⟨(e.symm k : ι), (e.symm k).2, ?_⟩
    simp [c]

/-- **Lemma `lem:colors`** (existence). If `S` has a positive dependence, lies in the
no-small-circuit band and `P(S)` has no two-face with five or more vertices, then the labels of
`S` are colored with `m + 1 = d + 1` colors, each used, such that the positive bases in `S` are
exactly the transversals. -/
theorem exists_isColoring (hN : NoSmall x S) (hF : FewVerts x S) (hq : ∃ q, IsBal x S q) :
    ∃ c, IsColoring x S c := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  obtain ⟨q, hq⟩ := hq
  obtain ⟨B, hBS, hB⟩ := exists_isPosBasis_of_isBal hN hq
  by_cases hSB : S ⊆ B
  · have : B = S := subset_antisymm hBS hSB
    subst this; exact isColoring_of_basis hB
  obtain ⟨y, hyS, hyB⟩ := not_subset.mp hSB
  have hBS' : B ⊆ S.erase y := fun l hl => mem_erase.mpr ⟨fun e => hyB (e ▸ hl), hBS hl⟩
  obtain ⟨p, hp, -⟩ := hB.exists_isVert hBS'
  have hlt : (S.erase y).card < n := by
    rw [card_erase_of_mem hyS, ← hn]; exact Nat.sub_lt (card_pos.mpr ⟨y, hyS⟩) one_pos
  obtain ⟨c', hc'⟩ := ih _ hlt (noSmall_mono hN (erase_subset y S))
    (FewVerts.mono hN hF (erase_subset y S)) ⟨p, hp.1⟩ rfl
  exact isColoring_insert hN hF hyS hB hBS' hc'

/-! ## Uniqueness and restriction -/

omit [DecidableEq ι] in
/-- The transversal through prescribed labels of distinct colors. -/
theorem IsColoring.exists_trans {c : ι → Fin (m + 1)} (hc : IsColoring x S c) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : c i ≠ c j) :
    ∃ B ⊆ S, IsTrans c B ∧ i ∈ B ∧ j ∈ B := by
  classical
  choose r hrS hrc using hc.2
  let r' : Fin (m + 1) → ι := fun k => if k = c i then i else if k = c j then j else r k
  have hr'c : ∀ k, c (r' k) = k := by
    intro k
    simp only [r']
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact hrc k
  have hr'S : ∀ k, r' k ∈ S := by
    intro k; simp only [r']; split_ifs
    · exact hi
    · exact hj
    · exact hrS k
  have hinj : Function.Injective r' := fun k k' h => by rw [← hr'c k, ← hr'c k', h]
  refine ⟨univ.image r', fun l hl => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hl; exact hr'S k
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro l hl l' hl' h
    obtain ⟨k, -, rfl⟩ := mem_image.mp (mem_coe.mp hl)
    obtain ⟨k', -, rfl⟩ := mem_image.mp (mem_coe.mp hl')
    rw [hr'c, hr'c] at h; rw [h]
  · exact mem_image.mpr ⟨c i, mem_univ _, by simp [r']⟩
  · refine mem_image.mpr ⟨c j, mem_univ _, ?_⟩
    simp [r', Ne.symm hij]

omit [DecidableEq ι] in
/-- **Lemma `lem:colors`, the partition is intrinsic**: two labels of `S` have the same color
exactly when no positive basis in `S` contains both. -/
theorem IsColoring.eq_iff {c : ι → Fin (m + 1)} (hc : IsColoring x S c) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) :
    c i = c j ↔ ∀ B ⊆ S, IsPosBasis x B → i ∈ B → j ∈ B → i = j := by
  constructor
  · intro h B hBS hB hiB hjB
    exact ((hc.1 B hBS).mp hB).2 hiB hjB h
  · intro h
    by_contra hne
    obtain ⟨B, hBS, hT, hiB, hjB⟩ := hc.exists_trans hi hj hne
    have := h B hBS ((hc.1 B hBS).mpr hT) hiB hjB
    subst this; exact hne rfl

omit [DecidableEq ι] in
/-- **Lemma `lem:colors`, uniqueness**: two colorings of `S` differ by a permutation of the
colors. -/
theorem IsColoring.exists_perm {c c' : ι → Fin (m + 1)} (hc : IsColoring x S c)
    (hc' : IsColoring x S c') : ∃ σ : Equiv.Perm (Fin (m + 1)), ∀ i ∈ S, c' i = σ (c i) := by
  choose r hrS hrc using hc.2
  have hsame : ∀ {i j}, i ∈ S → j ∈ S → (c i = c j ↔ c' i = c' j) := fun hi hj => by
    rw [hc.eq_iff hi hj, hc'.eq_iff hi hj]
  let f : Fin (m + 1) → Fin (m + 1) := fun k => c' (r k)
  have hf : Function.Injective f := fun k k' h => by
    rw [← hrc k, ← hrc k']; exact (hsame (hrS k) (hrS k')).mpr h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i hi => ?_⟩
  change c' i = c' (r (c i))
  exact ((hsame hi (hrS (c i))).mp (hrc (c i)).symm)

omit [DecidableEq ι] in
/-- **Lemma `lem:colors`, restriction**: a coloring of `S` restricts to a coloring of every
`S' ⊆ S` with a positive dependence. -/
theorem IsColoring.restrict {c : ι → Fin (m + 1)} (hc : IsColoring x S c) (hN : NoSmall x S)
    {S' : Finset ι} (hS' : S' ⊆ S) (hq : ∃ q, IsBal x S' q) : IsColoring x S' c := by
  classical
  obtain ⟨q, hq⟩ := hq
  refine ⟨fun B hB => hc.1 B (hB.trans hS'), fun k => ?_⟩
  obtain ⟨B, hBS', hB⟩ := exists_isPosBasis_of_isBal (noSmall_mono hN hS') hq
  obtain ⟨i, hi, hik⟩ := ((hc.1 B (hBS'.trans hS')).mp hB).exists_mem k
  exact ⟨i, hBS' hi, hik⟩

omit [DecidableEq ι] in
/-- Colorings only see the positive bases. -/
theorem IsColoring.congr {x' : ι → Eu m} {c : ι → Fin (m + 1)} (hc : IsColoring x S c)
    (h : ∀ B ⊆ S, IsPosBasis x B ↔ IsPosBasis x' B) : IsColoring x' S c :=
  ⟨fun B hB => (h B hB).symm.trans (hc.1 B hB), hc.2⟩

/-- Two labels at the same point never lie in a common positive basis. -/
theorem not_isPosBasis_of_eq {B : Finset ι} {i j : ι} (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (hx : x i = x j) : ¬ IsPosBasis x B := by
  intro hB
  have hδ : (Pi.single i (1 : ℝ) - Pi.single j 1 : ι → ℝ) ∈ depSub x B := by
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · have hli : l ≠ i := fun e => hl (e ▸ hi)
      have hlj : l ≠ j := fun e => hl (e ▸ hj)
      simp [hli, hlj]
    · simp only [Pi.sub_apply, sum_sub_distrib]
      simp [sum_pi_single', hi, hj]
    · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
      rw [sum_eq_single_of_mem i hi (fun l _ hl => by simp [hl]),
        sum_eq_single_of_mem j hj (fun l _ hl => by simp [hl])]
      simp [hx]
  rw [hB.2.1, Submodule.mem_bot] at hδ
  have := congrFun hδ i
  simp [hij] at this

omit [DecidableEq ι] in
/-- **Repeated points lie in one group.** -/
theorem IsColoring.same_of_eq {c : ι → Fin (m + 1)} (hc : IsColoring x S c) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hx : x i = x j) : c i = c j := by
  classical
  refine (hc.eq_iff hi hj).mpr fun B _ hB hiB hjB => ?_
  by_contra hij
  exact not_isPosBasis_of_eq hiB hjB hij hx hB

end Colors

end SphericalRips.Law
