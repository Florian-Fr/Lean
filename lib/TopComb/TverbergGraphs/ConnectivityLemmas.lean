module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TopComb.TverbergGraphs.ListColorings

/-!
# Three connectivity lemmas for complexes of partial proper list colorings

The complex of partial proper list colorings of a graph `F` with the lists `L` is covered by the
cones over the complexes `Z_c`, `c ∈ L_u`, for a vertex `u`. Here `Z_c` is the complex of `F - u` in
which the neighbors of `u` lose the color `c`. This cover, the deletion of vertices one after
another until a cone remains, and a partition of the list of `u` give three criteria for the
connectivity of the complex (Section 3 of arXiv:2611.41670).

* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones`: **Lemma 3.1**;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain`: **Lemma 3.2**;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition`: **Lemma 3.5**;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph`: **Proposition 3.4**.

A complex `K` is homologically `τ`-connected over `R` if `TopComb.IsAcyclicBelow R K (τ + 2)` holds.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.TverbergGraphs

variable {Y κ : Type*} [DecidableEq Y] [DecidableEq κ] {F : SimpleGraph Y} {L : Y → Finset κ}
  {R : Type*} [CommRing R] {m : ℕ}

/-- The faces of an intersection of complexes. -/
theorem mem_iInf_complex {α : Type*} {ι : Sort*} (X : ι → PreAbstractSimplicialComplex α)
    {σ : Finset α} : σ ∈ ⨅ i, X i ↔ σ.Nonempty ∧ ∀ i, σ ∈ X i := by
  change σ ∈ (⋂ P ∈ Set.range X, P.faces) ∩ {t | t.Nonempty} ↔ _
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_range, Set.mem_ofPred_eq,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The faces of the intersection of finitely many complexes. -/
theorem mem_biInf_complex {α ι : Type*} (X : ι → PreAbstractSimplicialComplex α) {Γ : Finset ι}
    (hΓ : Γ.Nonempty) {σ : Finset α} : σ ∈ ⨅ i ∈ Γ, X i ↔ ∀ i ∈ Γ, σ ∈ X i := by
  simp only [mem_iInf_complex]
  obtain ⟨i, hi⟩ := hΓ
  exact ⟨fun h i hi => (h.2 i).2 hi, fun h =>
    ⟨((X i).isRelLowerSet_faces (h i hi)).1, fun j =>
      ⟨((X i).isRelLowerSet_faces (h i hi)).1, fun hj => h j hj⟩⟩⟩

/-! ### Lists without some colors -/

/-- The lists in which the vertices in `A` lose the color `c`. -/
def dropColor (L : Y → Finset κ) (A : Finset Y) (c : κ) (y : Y) : Finset κ :=
  if y ∈ A then (L y).erase c else L y

theorem mem_dropColor {A : Finset Y} {b c : κ} {y : Y} :
    b ∈ dropColor L A c y ↔ b ∈ L y ∧ (y ∈ A → b ≠ c) := by
  rw [dropColor]
  split_ifs with h
  · rw [mem_erase]
    tauto
  · tauto

/-- The lists for the graph `F - u` in which the neighbors of `u` lose the colors in `Γ`. -/
def dropColors (F : SimpleGraph Y) (L : Y → Finset κ) (u : Y) (Γ : Finset κ) (y : Y) : Finset κ :=
  open scoped Classical in if y = u then ∅ else if F.Adj u y then L y \ Γ else L y

theorem mem_dropColors {u y : Y} {Γ : Finset κ} {b : κ} :
    b ∈ dropColors F L u Γ y ↔ b ∈ L y ∧ y ≠ u ∧ (F.Adj u y → b ∉ Γ) := by
  rw [dropColors]
  split_ifs with h h'
  · simp [h]
  · rw [mem_sdiff]
    tauto
  · tauto

theorem dropColors_singleton (F : SimpleGraph Y) (L : Y → Finset κ) (u : Y) (c : κ) :
    dropColors F L u {c} = linkLists F L u c := by
  funext y
  ext b
  rw [mem_dropColors, mem_linkLists, mem_singleton]

/-! ### Cones -/

/-- If the vertex `w` has only one color `c` and no neighbor of `w` has the color `c`, the complex
is a cone. -/
theorem isAcyclicBelow_of_apex {w : Y} {c : κ} (hw : L w = {c}) (h : ∀ y, F.Adj w y → c ∉ L y)
    (m : ℕ) : IsAcyclicBelow R (listColoringComplex F L) m := by
  refine isAcyclicBelow_of_cone_homologicalConnectivity (x := ⟨w, c⟩)
    (singleton_mem_listColoringComplex.2 (by simp [hw])) (fun σ hσ => ?_) m
  refine ⟨insert_nonempty _ _, fun v hv => ?_, fun v hv v' hv' h1 => ?_, fun v hv v' hv' h1 => ?_⟩
  · rcases mem_insert.1 hv with rfl | hv
    · simp [hw]
    · exact hσ.2.1 v hv
  · have key (x) (hx : x ∈ σ) (hxw : x.1 = w) : x = ⟨w, c⟩ := by
      obtain ⟨x, b⟩ := x
      obtain rfl : x = w := hxw
      have hb := hσ.2.1 _ hx
      rw [hw, mem_singleton] at hb
      obtain rfl : b = c := hb
      rfl
    rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hv' with rfl | hv'
    · rfl
    · exact (key _ hv' h1.symm).symm
    · exact key _ hv h1
    · exact hσ.2.2.1 v hv v' hv' h1
  · rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hv' with rfl | hv'
    · exact absurd rfl h1.ne
    · intro h2
      obtain ⟨y, b⟩ := v'
      obtain rfl : c = b := h2
      exact h y h1 (hσ.2.1 _ hv')
    · intro h2
      obtain ⟨y, b⟩ := v
      obtain rfl : b = c := h2
      exact h y h1.symm (hσ.2.1 ⟨y, b⟩ ‹_›)
    · exact hσ.2.2.2 v hv v' hv' h1

/-- The cone with apex `⟨u, c⟩` over the complex `Z_c`: the faces `σ` such that `σ ∪ {⟨u, c⟩}` is a
face. -/
def coneOver (F : SimpleGraph Y) (L : Y → Finset κ) (u : Y) (c : κ) :
    PreAbstractSimplicialComplex (Σ _ : Y, κ) where
  faces := {σ | σ.Nonempty ∧ insert ⟨u, c⟩ σ ∈ listColoringComplex F L}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ ht hne => ⟨hne,
    ((listColoringComplex F L).isRelLowerSet_faces hσ.2).2 (insert_subset_insert _ ht)
      (insert_nonempty _ _)⟩⟩

theorem mem_coneOver {u : Y} {c : κ} {σ : Finset (Σ _ : Y, κ)} :
    σ ∈ coneOver F L u c ↔ σ.Nonempty ∧ insert ⟨u, c⟩ σ ∈ listColoringComplex F L := Iff.rfl

theorem isAcyclicBelow_coneOver {u : Y} {c : κ} (hc : c ∈ L u) (m : ℕ) :
    IsAcyclicBelow R (coneOver F L u c) m := by
  refine isAcyclicBelow_of_cone_homologicalConnectivity (x := ⟨u, c⟩) (mem_coneOver.2 ⟨singleton_nonempty _, ?_⟩)
    (fun σ hσ => mem_coneOver.2 ⟨insert_nonempty _ _, ?_⟩) m
  · rw [insert_eq_of_mem (mem_singleton_self _)]
    exact singleton_mem_listColoringComplex.2 hc
  · rw [insert_idem]
    exact hσ.2

theorem coneOver_le (F : SimpleGraph Y) (L : Y → Finset κ) (u : Y) (c : κ) :
    coneOver F L u c ≤ listColoringComplex F L := fun _ hσ =>
  ((listColoringComplex F L).isRelLowerSet_faces hσ.2).2 (subset_insert _ _) hσ.1

/-- A face of `Z_c` lies in the cone over `Z_c`. -/
theorem linkLists_le_coneOver {u : Y} {c : κ} (hc : c ∈ L u) :
    listColoringComplex F (linkLists F L u c) ≤ coneOver F L u c := by
  rw [← link_listColoringComplex hc]
  intro σ hσ
  have hσ' := mem_link_nonempty.1 hσ
  exact ⟨hσ'.1, by rw [insert_eq, union_comm]; exact hσ'.2.2⟩

/-- The intersection of at least two of the cones is the complex `Z_Γ`. -/
theorem biInf_coneOver {u : Y} {Γ : Finset κ} (hΓ : Γ ⊆ L u) (h2 : 2 ≤ #Γ) :
    ⨅ c ∈ Γ, coneOver F L u c = listColoringComplex F (dropColors F L u Γ) := by
  have hmem (σ : Finset (Σ _ : Y, κ)) :
      σ ∈ ⨅ c ∈ Γ, coneOver F L u c ↔ ∀ c ∈ Γ, σ ∈ coneOver F L u c :=
    mem_biInf_complex _ (card_pos.1 (by omega : 0 < #Γ))
  refine SetLike.ext fun σ => ?_
  rw [hmem]
  constructor
  · intro h
    obtain ⟨c₁, h1, c₂, h2, h12⟩ := one_lt_card.1 h2
    have hσ := coneOver_le F L u c₁ (h c₁ h1)
    refine ⟨hσ.1, fun v hv => mem_dropColors.2 ⟨hσ.2.1 v hv, fun hvu => ?_, fun hadj hvΓ => ?_⟩,
      hσ.2.2⟩
    · have key {c} (hc : c ∈ Γ) : v = ⟨u, c⟩ :=
        (h c hc).2.2.2.1 v (mem_insert_of_mem hv) _ (mem_insert_self _ _) hvu
      have := (key h1).symm.trans (key h2)
      exact h12 (eq_of_heq (Sigma.mk.inj this).2)
    · exact (h _ hvΓ).2.2.2.2 _ (mem_insert_self _ _) v (mem_insert_of_mem hv) hadj rfl
  · intro hσ c hc
    refine linkLists_le_coneOver (hΓ hc) (listColoringComplex_mono (fun y b hb => ?_) hσ)
    rw [mem_dropColors] at hb
    exact mem_linkLists.2 ⟨hb.1, hb.2.1, fun h h' => hb.2.2 h (h' ▸ hc)⟩

/-- **Lemma 3.1 of arXiv:2611.41670.** Let `u` be a vertex of `F`, `τ ≥ 0`, `m = τ + 2`, and let
`S ⊆ L_u` be a nonempty set. Assume that every partial coloring of `F - u` lies in `Z_c` for some
`c ∈ S`, that for every `Γ ⊆ S` with `|Γ| ≥ 2` the complex `Z_Γ` of `F - u` in which the neighbors
of `u` lose the colors in `Γ` is homologically `(τ - |Γ| + 1)`-connected, and that every `Z_c`, `c ∈
L_u`, is homologically `(τ - 1)`-connected. Then the complex of partial proper list colorings of `F`
is homologically `τ`-connected. (The condition that `Z_Γ` has a vertex is not needed if `τ - |Γ| + 1
< -1`, and it is contained in the connectivity otherwise.) -/
theorem isAcyclicBelow_listColoringComplex_of_cones {u : Y} {S : Finset κ} (hS : S.Nonempty)
    (hSu : S ⊆ L u)
    (hA : ∀ σ ∈ listColoringComplex F (Function.update L u ∅),
      ∃ c ∈ S, σ ∈ listColoringComplex F (linkLists F L u c))
    (hB : ∀ Γ ⊆ S, 2 ≤ #Γ →
      IsAcyclicBelow R (listColoringComplex F (dropColors F L u Γ)) (m + 1 - #Γ))
    (hC : ∀ c ∈ L u, IsAcyclicBelow R (listColoringComplex F (linkLists F L u c)) (m - 1)) :
    IsAcyclicBelow R (listColoringComplex F L) m := by
  have hW : ⨆ c ∈ S, coneOver F L u c = listColoringComplex F (Function.update L u S) := by
    refine SetLike.ext fun σ => ?_
    simp only [mem_iSup_complex, exists_prop]
    constructor
    · rintro ⟨c, hc, hσ⟩
      have hσ' := coneOver_le F L u c hσ
      refine ⟨hσ.1, fun v hv => ?_, hσ'.2.2⟩
      by_cases hvu : v.1 = u
      · have := hσ.2.2.2.1 v (mem_insert_of_mem hv) _ (mem_insert_self _ _) hvu
        rw [this, Function.update_self]
        exact hc
      · rw [Function.update_of_ne hvu]
        exact hσ'.2.1 v hv
    · intro hσ
      have hσL : σ ∈ listColoringComplex F L := listColoringComplex_mono (fun y => by
        by_cases hy : y = u
        · rw [hy, Function.update_self]
          exact hSu
        · rw [Function.update_of_ne hy]) hσ
      by_cases h : ∃ v ∈ σ, v.1 = u
      · obtain ⟨⟨x, c⟩, hv, rfl⟩ := h
        have hc := hσ.2.1 _ hv
        rw [Function.update_self] at hc
        exact ⟨c, hc, hσ.1, by rwa [insert_eq_of_mem hv]⟩
      · push Not at h
        obtain ⟨c, hc, hσc⟩ := hA σ ⟨hσ.1, fun v hv => by
          rw [Function.update_of_ne (h v hv)]
          exact hσL.2.1 v hv, hσ.2.2⟩
        exact ⟨c, hc, linkLists_le_coneOver (hSu hc) hσc⟩
  have h0 : IsAcyclicBelow R (listColoringComplex F (Function.update L u S)) m := by
    rw [← hW]
    refine .biSup hS _ m fun Γ hΓ hne => ?_
    rcases Nat.lt_or_ge #Γ 2 with h | h
    · obtain ⟨c, rfl⟩ := card_eq_one.1 (by have := hne.card_pos; omega : #Γ = 1)
      simpa using isAcyclicBelow_coneOver (hSu (hΓ (mem_singleton_self c))) m
    · rw [biInf_coneOver (hΓ.trans hSu) h]
      exact hB Γ hΓ h
  have key : ∀ C : Finset κ, C ⊆ L u \ S →
      IsAcyclicBelow R (listColoringComplex F (Function.update L u (S ∪ C))) m := by
    intro C
    induction C using Finset.induction_on with
    | empty => exact fun _ => by rwa [union_empty]
    | insert c C hc ih =>
      intro hCS
      have hcS := mem_sdiff.1 (hCS (mem_insert_self c C))
      refine isAcyclicBelow_of_erase_of_link (w := u) (c := c) (by simp) ?_ ?_
      · rw [Function.update_self, Function.update_idem, union_insert, erase_insert (by
          rw [mem_union, not_or]; exact ⟨hcS.2, hc⟩)]
        exact ih fun x hx => hCS (mem_insert_of_mem hx)
      · convert hC c hcS.1 using 2
        funext y
        ext b
        rw [mem_linkLists, mem_linkLists]
        by_cases hy : y = u
        · simp [hy]
        · rw [Function.update_of_ne hy]
  have := key _ subset_rfl
  rwa [union_sdiff_of_subset hSu, Function.update_eq_self] at this

/-! ### Deletion of vertices one after another -/

/-- **Lemma 3.2 of arXiv:2611.41670.** Let `τ ≥ -1`, `m = τ + 2`, let `w` be a vertex of `F` and
`c* ∈ L_w`, and let `ys = [y_1, …, y_j]` be all neighbors of `w` whose lists contain `c*`, in any
order. Assume that the following complexes are homologically `(τ - 1)`-connected: for every `i` the
complex of `F - y_i` in which `c*` is removed from the lists of the neighbors of `y_i` and of
`y_1, …, y_{i-1}`, and for every `c ∈ L_w`, `c ≠ c*`, the complex of `F - w` in which `c*` is
removed from the lists of `y_1, …, y_j` and `c` from the lists of all neighbors of `w`. Then the
complex of partial proper list colorings of `F` is homologically `τ`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_chain {w : Y} {c₀ : κ} (hc₀ : c₀ ∈ L w) {ys : List Y}
    (hnd : ys.Nodup) (hys : ∀ y, y ∈ ys ↔ F.Adj w y ∧ c₀ ∈ L y)
    (hA : ∀ (ys₁ : List Y) (y : Y) (ys₂ : List Y), ys = ys₁ ++ y :: ys₂ →
      IsAcyclicBelow R
        (listColoringComplex F (linkLists F (dropColor L ys₁.toFinset c₀) y c₀)) (m - 1))
    (hB : ∀ c ∈ L w, c ≠ c₀ → IsAcyclicBelow R
      (listColoringComplex F (linkLists F (dropColor L ys.toFinset c₀) w c)) (m - 1)) :
    IsAcyclicBelow R (listColoringComplex F L) m := by
  -- the complex in which all neighbors of `w` have lost the color `c₀`
  have hlast : IsAcyclicBelow R (listColoringComplex F (dropColor L ys.toFinset c₀)) m := by
    set M := dropColor L ys.toFinset c₀ with hM
    have hw : w ∉ ys := fun h => ((hys w).1 h).1.ne rfl
    have hMw : M w = L w := by rw [hM, dropColor, ite_eq_right (by simpa using hw)]
    have key : ∀ C : Finset κ, C ⊆ (L w).erase c₀ →
        IsAcyclicBelow R (listColoringComplex F (Function.update M w (insert c₀ C))) m := by
      intro C
      induction C using Finset.induction_on with
      | empty =>
        refine fun _ => isAcyclicBelow_of_apex (w := w) (c := c₀) (by simp) (fun y hy => ?_) m
        rw [Function.update_of_ne hy.ne', hM, mem_dropColor, List.mem_toFinset, hys]
        exact fun h => h.2 ⟨hy, h.1⟩ rfl
      | insert c C hc ih =>
        intro hCS
        have hcw := mem_erase.1 (hCS (mem_insert_self c C))
        refine isAcyclicBelow_of_erase_of_link (w := w) (c := c) (by simp) ?_ ?_
        · rw [Function.update_self, Function.update_idem, insert_comm, erase_insert (by
            rw [mem_insert, not_or]; exact ⟨hcw.1, hc⟩)]
          exact ih fun x hx => hCS (mem_insert_of_mem hx)
        · convert hB c hcw.2 hcw.1 using 2
          funext y
          ext b
          rw [mem_linkLists, mem_linkLists]
          by_cases hy : y = w
          · simp [hy]
          · rw [Function.update_of_ne hy]
    have := key _ subset_rfl
    rwa [insert_erase hc₀, ← hMw, Function.update_eq_self] at this
  have key : ∀ ys₂ ys₁ : List Y, ys = ys₁ ++ ys₂ →
      IsAcyclicBelow R (listColoringComplex F (dropColor L ys₁.toFinset c₀)) m := by
    intro ys₂
    induction ys₂ with
    | nil =>
      intro ys₁ h
      rwa [h, List.append_nil] at hlast
    | cons y ys₂ ih =>
      intro ys₁ h
      have hy : y ∉ ys₁ := by
        rw [h] at hnd
        exact fun h' => (List.nodup_append.1 hnd).2.2 y h' y (by simp) rfl
      have hyL : dropColor L ys₁.toFinset c₀ y = L y := by
        rw [dropColor, ite_eq_right (by simpa using hy)]
      refine isAcyclicBelow_of_erase_of_link (w := y) (c := c₀) ?_ ?_ (hA ys₁ y ys₂ h)
      · rw [hyL]
        exact ((hys y).1 (by simp [h])).2
      · convert ih (ys₁ ++ [y]) (by simp [h]) using 2
        funext z
        ext b
        by_cases hz : z = y
        · subst hz
          rw [Function.update_self, hyL, mem_dropColor, mem_erase]
          simp
          tauto
        · rw [Function.update_of_ne hz, mem_dropColor, mem_dropColor]
          simp [hz]
  have := key ys [] rfl
  have h0 : dropColor L ([] : List Y).toFinset c₀ = L := by
    funext y
    simp [dropColor]
  rwa [h0] at this

/-! ### Partitions of the list of a vertex -/

/-- **Lemma 3.5 of arXiv:2611.41670.** Let `u` be a vertex of `F` and let the list of `u` be the
disjoint union of the sets `S_j`, `j ∈ J`, `J` nonempty. Let `τ ≥ -1` and `m = τ + 2`. If for every
`j` the complex in which `S_j` is the list of `u` is homologically `τ`-connected, and the complex of
`F - u` is homologically `(τ - 1)`-connected, then the complex of partial proper list colorings of
`F` is homologically `τ`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_partition {u : Y} {ι : Type*} [DecidableEq ι]
    {J : Finset ι} (hJ : J.Nonempty) {S : ι → Finset κ} (hLu : L u = J.biUnion S)
    (hdis : (J : Set ι).PairwiseDisjoint S)
    (h1 : ∀ j ∈ J, IsAcyclicBelow R (listColoringComplex F (Function.update L u (S j))) m)
    (h2 : IsAcyclicBelow R (listColoringComplex F (Function.update L u ∅)) (m - 1)) :
    IsAcyclicBelow R (listColoringComplex F L) m := by
  have hle {j} (hj : j ∈ J) :
      listColoringComplex F (Function.update L u (S j)) ≤ listColoringComplex F L :=
    listColoringComplex_mono fun y => by
      by_cases hy : y = u
      · rw [hy, Function.update_self, hLu]
        exact subset_biUnion_of_mem S hj
      · rw [Function.update_of_ne hy]
  have hsup : ⨆ j ∈ J, listColoringComplex F (Function.update L u (S j)) =
      listColoringComplex F L := by
    refine SetLike.ext fun σ => ?_
    simp only [mem_iSup_complex, exists_prop]
    refine ⟨fun ⟨j, hj, hσ⟩ => hle hj hσ, fun hσ => ?_⟩
    obtain ⟨j, hj, hjσ⟩ : ∃ j ∈ J, ∀ v ∈ σ, v.1 = u → v.2 ∈ S j := by
      by_cases h : ∃ v ∈ σ, v.1 = u
      · obtain ⟨v, hv, hvu⟩ := h
        have hv' := hσ.2.1 v hv
        rw [hvu, hLu, mem_biUnion] at hv'
        obtain ⟨j, hj, hvj⟩ := hv'
        exact ⟨j, hj, fun v' hv' h' => hσ.2.2.1 v hv v' hv' (hvu.trans h'.symm) ▸ hvj⟩
      · obtain ⟨j, hj⟩ := hJ
        exact ⟨j, hj, fun v hv h' => absurd ⟨v, hv, h'⟩ h⟩
    refine ⟨j, hj, hσ.1, fun v hv => ?_, hσ.2.2⟩
    by_cases hvu : v.1 = u
    · rw [hvu, Function.update_self]
      exact hjσ v hv hvu
    · rw [Function.update_of_ne hvu]
      exact hσ.2.1 v hv
  rw [← hsup]
  refine .biSup hJ _ m fun Γ hΓ hne => ?_
  rcases Nat.lt_or_ge #Γ 2 with h | h
  · obtain ⟨j, rfl⟩ := card_eq_one.1 (by have := hne.card_pos; omega : #Γ = 1)
    simpa using h1 j (hΓ (mem_singleton_self j))
  · refine IsAcyclicBelow.mono ?_ (by omega : m + 1 - #Γ ≤ m - 1)
    convert h2 using 1
    refine SetLike.ext fun σ => ?_
    rw [mem_biInf_complex _ hne]
    constructor
    · intro hσ
      obtain ⟨j₁, hj₁, j₂, hj₂, h12⟩ := one_lt_card.1 h
      refine ⟨(hσ j₁ hj₁).1, fun v hv => ?_, (hσ j₁ hj₁).2.2⟩
      have hv₁ := (hσ j₁ hj₁).2.1 v hv
      have hv₂ := (hσ j₂ hj₂).2.1 v hv
      by_cases hvu : v.1 = u
      · rw [hvu, Function.update_self] at hv₁ hv₂
        exact absurd hv₂ (disjoint_left.1 (hdis (hΓ hj₁) (hΓ hj₂) h12) hv₁)
      · rw [Function.update_of_ne hvu] at hv₁ ⊢
        exact hv₁
    · intro hσ j _
      refine listColoringComplex_mono (fun y => ?_) hσ
      by_cases hy : y = u
      · rw [hy, Function.update_self]
        exact empty_subset _
      · rw [Function.update_of_ne hy, Function.update_of_ne hy]

/-! ### Edgeless graphs and stars -/

/-- If the vertices with nonempty lists are pairwise nonadjacent, the complex is a join of discrete
complexes: it is homologically `(v - 2)`-connected if `v` is the number of vertices with nonempty
lists. -/
theorem isAcyclicBelow_listColoringComplex_of_not_adj (s : Finset Y) :
    ∀ L : Y → Finset κ, (∀ y ∈ s, (L y).Nonempty) → (∀ y ∉ s, L y = ∅) →
      (∀ x ∈ s, ∀ y ∈ s, ¬F.Adj x y) → IsAcyclicBelow R (listColoringComplex F L) #s := by
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ _ => isAcyclicBelow_zero
  | insert w s hw ih =>
    intro L h1 h0 h2
    obtain ⟨c₀, hc₀⟩ := h1 w (mem_insert_self w s)
    have hadj (y) (h : F.Adj w y) : L y = ∅ := h0 y fun hy => h2 w (mem_insert_self w s) y hy h
    rw [card_insert_of_notMem hw]
    refine isAcyclicBelow_listColoringComplex_of_chain hc₀ (ys := []) List.nodup_nil (fun y => ?_)
      (fun _ _ _ h => by simp at h) fun c _ _ => ih _ (fun y hy => ?_) (fun y hy => ?_)
        fun x hx y hy => h2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    · refine ⟨fun h => by simp at h, fun h => ?_⟩
      rw [hadj y h.1] at h
      exact absurd h.2 (notMem_empty _)
    · obtain ⟨b, hb⟩ := h1 y (mem_insert_of_mem hy)
      exact ⟨b, mem_linkLists.2 ⟨mem_dropColor.2 ⟨hb, by simp⟩, fun h => hw (h ▸ hy),
        fun h => absurd h (h2 w (mem_insert_self w s) y (mem_insert_of_mem hy))⟩⟩
    · refine eq_empty_of_forall_notMem fun b hb => ?_
      obtain ⟨hb, hyw, -⟩ := mem_linkLists.1 hb
      have h3 := (mem_dropColor.1 hb).1
      rw [h0 y (by rw [mem_insert, not_or]; exact ⟨hyw, hy⟩)] at h3
      exact notMem_empty _ h3

/-- **Proposition 3.4 of arXiv:2611.41670.** Let `F` be a star with center `u` and `k ≥ 1` leaves.
If the list of `u` has at least `k + 1` colors and the lists of the leaves have at least `k + 2`
colors, then the complex of partial proper list colorings is homologically `(k - 1)`-connected. -/
theorem isAcyclicBelow_listColoringComplex_starGraph [Fintype Y] {u : Y} {k : ℕ}
    (hY : Fintype.card Y = k + 1) (hu : k + 1 ≤ #(L u)) (hL : ∀ w, w ≠ u → k + 2 ≤ #(L w)) :
    IsAcyclicBelow R (listColoringComplex (SimpleGraph.starGraph u) L) (k + 1) := by
  obtain ⟨S, hSu, hS⟩ := exists_subset_card_eq hu
  have hΓ (Γ : Finset κ) (hΓ : #Γ ≤ k + 1) : IsAcyclicBelow R
      (listColoringComplex (SimpleGraph.starGraph u)
        (dropColors (SimpleGraph.starGraph u) L u Γ)) k := by
    have hcard : #(univ.erase u : Finset Y) = k := by
      rw [card_erase_of_mem (mem_univ _), card_univ, hY, Nat.add_sub_cancel]
    rw [← hcard]
    refine isAcyclicBelow_listColoringComplex_of_not_adj _ _ (fun y hy => ?_) (fun y hy => ?_)
      fun x hx y hy h => ?_
    · have hyu := (mem_erase.1 hy).1
      obtain ⟨b, hb, hbΓ⟩ := exists_mem_notMem_of_card_lt_card
        ((Nat.lt_succ_of_le hΓ).trans_le (hL y hyu))
      exact ⟨b, mem_dropColors.2 ⟨hb, hyu, fun _ => hbΓ⟩⟩
    · obtain rfl : y = u := by simpa using hy
      simp [dropColors]
    · rcases (SimpleGraph.starGraph_adj.1 h).2 with h | h
      · exact (mem_erase.1 hx).1 h
      · exact (mem_erase.1 hy).1 h
  refine isAcyclicBelow_listColoringComplex_of_cones (S := S) (card_pos.1 (by omega)) hSu
    (fun σ hσ => ?_) (fun Γ hΓS h2 => (hΓ Γ ((card_le_card hΓS).trans hS.le)).mono (by omega))
    fun c _ => by
      rw [← dropColors_singleton]
      exact hΓ {c} (by simp)
  -- a partial coloring of the leaves uses at most `k` colors
  have hσu (v) (hv : v ∈ σ) : v.1 ≠ u := by
    intro h
    have := hσ.2.1 v hv
    rw [h, Function.update_self] at this
    exact notMem_empty _ this
  have hσk : #(σ.image Sigma.snd) < #S := by
    have h1 : #σ ≤ #(univ.erase u : Finset Y) := card_le_card_of_injOn Sigma.fst
      (fun v hv => mem_erase.2 ⟨hσu v hv, mem_univ _⟩) fun v hv w hw h => hσ.2.2.1 v hv w hw h
    rw [card_erase_of_mem (mem_univ _), card_univ, hY] at h1
    have := card_image_le (s := σ) (f := Sigma.snd)
    omega
  obtain ⟨c, hc, hcσ⟩ := exists_mem_notMem_of_card_lt_card hσk
  refine ⟨c, hc, hσ.1, fun v hv => mem_linkLists.2 ⟨?_, hσu v hv, fun _ h => ?_⟩, hσ.2.2⟩
  · have := hσ.2.1 v hv
    rwa [Function.update_of_ne (hσu v hv)] at this
  · exact hcσ (mem_image.2 ⟨v, hv, h⟩)

end TopComb.TverbergGraphs
