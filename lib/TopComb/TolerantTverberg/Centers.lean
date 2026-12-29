module

public import TopComb.TolerantTverberg.Basic
public import Mathlib.Algebra.IsPrimePow

/-!
# Universal centers and the conjecture of Kim and Lew

* `TopComb.TolerantTverberg.Blocks f C v`: the vertex `v` blocks the family `(C₁, …, C_r)`,
  condition (A.1).
* `TopComb.TolerantTverberg.IsUniversalCenter f C`: the sets `C₁, …, C_r` are pairwise disjoint and
  no vertex outside of them blocks them. The number of vertices of the center is `∑ i, #(C i)`.
* `TopComb.TolerantTverberg.IsTverbergCenter f c J`: `J ⊊ V` is a Tverberg center of the partition
  given by the labeling `c`.
* `TopComb.TolerantTverberg.CenterConjecture`: Conjecture A.1, and `CenterConjectureAt r d n` for
  fixed numbers of parts, dimension and vertices.

The remarks around Conjecture A.1 are proved: for `C ≠ V` a universal center is the same as a
Tverberg center of an extending partition (`isUniversalCenter_iff_exists_isTverbergCenter`),
vertices can be added to a universal center (`IsUniversalCenter.of_subset`,
`IsUniversalCenter.exists_card_eq`), and the formulation with pairwise disjoint faces is equivalent
(`exists_isUniversalCenter_iff_exists_disjoint`).

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {V W E : Type*} [Fintype V] [Fintype W] {r m : ℕ} {f : (V → ℝ) → E}
  {C C' : Fin r → Finset V} {v : V}

/-! ### Definitions -/

/-- A vertex `v` outside of all `C_i` **blocks** `(C₁, …, C_r)` if it cannot be added to any part:
condition (A.1) holds for every `j`. -/
def Blocks {r : ℕ} (f : (V → ℝ) → E) (C : Fin r → Finset V) (v : V) : Prop :=
  (∀ i, v ∉ C i) ∧
    ∀ j, f '' face (insert v (C j : Set V)) ∩ ⋂ i, ⋂ (_ : i ≠ j), f '' face (C i : Set V) = ∅

/-- `(C₁, …, C_r)` is a **universal center** of `f`: the sets are pairwise disjoint, possibly empty,
and every vertex outside of them can be added to some part `C_j` such that the images of the faces
spanned by the parts have a common point. -/
def IsUniversalCenter {r : ℕ} (f : (V → ℝ) → E) (C : Fin r → Finset V) : Prop :=
  Pairwise (fun i j => Disjoint (C i) (C j)) ∧
  ∀ v, (∀ i, v ∉ C i) →
    ∃ j, (⋂ i, f '' face (if i = j then insert v (C i : Set V) else C i)).Nonempty

/-- A set `J ⊊ V` is a **Tverberg center** of the partition of `V` into the fibres of `c` if for
every vertex `v` outside of `J` the partition induced on `J ∪ {v}` is a Tverberg partition. -/
def IsTverbergCenter {r : ℕ} (f : (V → ℝ) → E) (c : V → Fin r) (J : Finset V) : Prop :=
  (∃ v, v ∉ J) ∧
    ∀ v ∉ J, (⋂ i, f '' face {u | u ∈ insert v (J : Set V) ∧ c u = i}).Nonempty

/-- Conjecture A.1 for fixed numbers `r` of parts, `d` (dimension) and `n` of vertices: every
continuous map from the simplex with `n` vertices to `ℝ^d` has a universal center with
`(r - 1) (d + 1)` vertices. -/
def CenterConjectureAt (r d n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (Fin n)) →
    ∃ C : Fin r → Finset (Fin n), ∑ i, #(C i) = (r - 1) * (d + 1) ∧ IsUniversalCenter f C

/-- **Conjecture A.1 of arXiv:2612.30206** (Kim and Lew): for every prime power `r`, every `d ≥ 1`
and every simplex with at least `(r - 1) (d + 1) + 2` vertices, every continuous map to `ℝ^d` has a
universal center with `(r - 1) (d + 1)` vertices. This is a definition; the statement is refuted in
`TopComb.TolerantTverberg.not_centerConjecture`. -/
def CenterConjecture : Prop :=
  ∀ r d n : ℕ, IsPrimePow r → 1 ≤ d → (r - 1) * (d + 1) + 2 ≤ n → CenterConjectureAt r d n

/-! ### Blocking vertices -/

theorem iInter_image_face_ite (f : (V → ℝ) → E) (C : Fin r → Finset V) (v : V) (j : Fin r) :
    ⋂ i, f '' face (if i = j then insert v (C i : Set V) else C i) =
      f '' face (insert v (C j : Set V)) ∩ ⋂ i, ⋂ (_ : i ≠ j), f '' face (C i : Set V) := by
  ext y
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · refine fun h => ⟨by simpa using h j, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h, h'⟩ i
    by_cases hi : i = j
    · subst hi; simpa using h
    · simpa [hi] using h' i hi

/-- A universal center is a family of pairwise disjoint sets that no vertex blocks. -/
theorem isUniversalCenter_iff_forall_not_blocks : IsUniversalCenter f C ↔
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ∀ v, ¬ Blocks f C v := by
  simp only [IsUniversalCenter, Blocks, iInter_image_face_ite, Set.nonempty_iff_ne_empty, not_and,
    not_forall, ne_eq]

/-- Only the values of `f` on the simplex matter. -/
theorem IsUniversalCenter.congr {g : (V → ℝ) → E} (h : IsUniversalCenter f C)
    (hfg : Set.EqOn f g (simplex V)) : IsUniversalCenter g C := by
  have key : ∀ A : Set V, g '' face A = f '' face A := fun A =>
    (Set.EqOn.image_eq fun x hx => hfg (face_subset_simplex A hx)).symm
  simpa only [IsUniversalCenter, key] using h

/-! ### Adding vertices -/

/-- Vertices can be added to the parts of a universal center. -/
theorem IsUniversalCenter.of_subset (h : IsUniversalCenter f C) (hC : ∀ i, C i ⊆ C' i)
    (hd : Pairwise fun i j => Disjoint (C' i) (C' j)) : IsUniversalCenter f C' := by
  refine ⟨hd, fun v hv => ?_⟩
  obtain ⟨j, y, hy⟩ := h.2 v fun i hi => hv i (hC i hi)
  refine ⟨j, y, Set.mem_iInter.2 fun i => Set.image_mono (face_mono ?_) (Set.mem_iInter.1 hy i)⟩
  split_ifs
  · exact Set.insert_subset_insert (coe_subset.2 (hC i))
  · exact coe_subset.2 (hC i)

/-- A universal center with at most `m ≤ |V|` vertices can be enlarged to one with exactly `m`
vertices. -/
theorem IsUniversalCenter.exists_card_eq (h : IsUniversalCenter f C) (hr : 0 < r)
    (hm : ∑ i, #(C i) ≤ m) (hm' : m ≤ Fintype.card V) :
    ∃ C' : Fin r → Finset V, (∀ i, C i ⊆ C' i) ∧ ∑ i, #(C' i) = m ∧ IsUniversalCenter f C' := by
  classical
  have hU : #(univ.biUnion C) = ∑ i, #(C i) := card_biUnion fun i _ j _ hij => h.1 hij
  obtain ⟨J, hCJ, -, hJ⟩ := exists_subsuperset_card_eq (subset_univ (univ.biUnion C))
    (hU.trans_le hm) (by simpa using hm')
  have hCJ' : ∀ i, C i ⊆ J := fun i => (subset_biUnion_of_mem C (mem_univ i)).trans hCJ
  let C' : Fin r → Finset V := fun i =>
    if i = ⟨0, hr⟩ then C i ∪ (J \ univ.biUnion C) else C i
  have hsub : ∀ i, C i ⊆ C' i := fun i => by
    dsimp only [C']; split_ifs
    · exact subset_union_left
    · exact subset_rfl
  have hd : Pairwise fun i j => Disjoint (C' i) (C' j) := by
    have hC : ∀ i, Disjoint (C i) (J \ univ.biUnion C) := fun i =>
      disjoint_sdiff.mono_left (subset_biUnion_of_mem C (mem_univ i))
    intro i j hij
    dsimp only [C']
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · exact disjoint_union_left.2 ⟨h.1 hij, (hC j).symm⟩
    · exact disjoint_union_right.2 ⟨h.1 hij, hC i⟩
    · exact h.1 hij
  refine ⟨C', hsub, ?_, h.of_subset hsub hd⟩
  rw [← hJ, ← card_biUnion fun i _ j _ hij => hd hij]
  congr 1
  ext v
  simp only [mem_biUnion, mem_univ, true_and, C']
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi
    · exact (mem_union.1 hi).elim (@hCJ' i v) fun h => (mem_sdiff.1 h).1
    · exact hCJ' i hi
  · intro hv
    by_cases hv' : ∃ i, v ∈ C i
    · exact hv'.imp fun i hi => hsub i hi
    · exact ⟨⟨0, hr⟩, by simp [hv, not_exists.1 hv']⟩

/-! ### Equivalent forms -/

/-- For pairwise disjoint sets `C_i` with union `J ≠ V`: they form a universal center exactly if `J`
is a Tverberg center of some partition of `V` that extends `(C₁, …, C_r)`. -/
theorem isUniversalCenter_iff_exists_isTverbergCenter
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {J : Finset V}
    (hJ : ∀ v, v ∈ J ↔ ∃ i, v ∈ C i) (hJV : ∃ v, v ∉ J) :
    IsUniversalCenter f C ↔
      ∃ c : V → Fin r, (∀ i, ∀ v ∈ C i, c v = i) ∧ IsTverbergCenter f c J := by
  classical
  constructor
  · intro h
    have key : ∀ v, ∃ j, (∀ i, v ∈ C i → j = i) ∧ (v ∉ J →
        (⋂ i, f '' face (if i = j then insert v (C i : Set V) else C i)).Nonempty) := by
      intro v
      by_cases hv : v ∈ J
      · obtain ⟨i, hi⟩ := (hJ v).1 hv
        refine ⟨i, fun j hj => ?_, fun h => absurd hv h⟩
        by_contra hij
        exact disjoint_left.1 (hC hij) hi hj
      · have hv' : ∀ i, v ∉ C i := fun i hi => hv ((hJ v).2 ⟨i, hi⟩)
        obtain ⟨j, hj⟩ := h.2 v hv'
        exact ⟨j, fun i hi => absurd hi (hv' i), fun _ => hj⟩
    choose c hc hc' using key
    refine ⟨c, fun i v hv => hc v i hv, hJV, fun v hv => ?_⟩
    refine (hc' v hv).mono (Set.iInter_mono fun i => Set.image_mono (face_mono fun u hu => ?_))
    split_ifs at hu with hi
    · rcases hu with rfl | hu
      · exact ⟨Set.mem_insert _ _, hi.symm⟩
      · exact ⟨Set.mem_insert_of_mem _ ((hJ u).2 ⟨i, hu⟩), hc u i hu⟩
    · exact ⟨Set.mem_insert_of_mem _ ((hJ u).2 ⟨i, hu⟩), hc u i hu⟩
  · rintro ⟨c, hc, -, h⟩
    refine ⟨hC, fun v hv => ⟨c v, ?_⟩⟩
    refine (h v fun hvJ => ((hJ v).1 hvJ).elim hv).mono
      (Set.iInter_mono fun i => Set.image_mono (face_mono ?_))
    rintro u ⟨rfl | hu, rfl⟩
    · simp
    · obtain ⟨j, hj⟩ := (hJ u).1 hu
      obtain rfl := hc j u hj
      split_ifs
      · exact Set.mem_insert_of_mem _ hj
      · exact hj

/-- A map has a universal center with `m < |V|` vertices exactly if some partition has a Tverberg
center with `m` vertices. -/
theorem exists_isUniversalCenter_iff_exists_isTverbergCenter (hm : m < Fintype.card V) :
    (∃ C : Fin r → Finset V, ∑ i, #(C i) = m ∧ IsUniversalCenter f C) ↔
      ∃ (c : V → Fin r) (J : Finset V), #J = m ∧ IsTverbergCenter f c J := by
  classical
  constructor
  · rintro ⟨C, hC, h⟩
    have hJ : #(univ.biUnion C) = m := by rw [← hC]; exact card_biUnion fun i _ j _ hij => h.1 hij
    obtain ⟨c, -, hc⟩ := (isUniversalCenter_iff_exists_isTverbergCenter h.1
      (J := univ.biUnion C) (by simp) (by
        by_contra! hcon
        rw [eq_univ_of_forall hcon, card_univ] at hJ
        omega)).1 h
    exact ⟨c, _, hJ, hc⟩
  · rintro ⟨c, J, hJ, h⟩
    have hd : Pairwise fun i j => Disjoint ({v ∈ J | c v = i} : Finset V) {v ∈ J | c v = j} :=
      fun i j hij => disjoint_left.2 fun v hi hj =>
        hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
    refine ⟨fun i => {v ∈ J | c v = i}, ?_, ?_⟩
    · rw [← hJ]
      exact (card_eq_sum_card_fiberwise (by simp)).symm
    · exact (isUniversalCenter_iff_exists_isTverbergCenter hd (J := J) (by simp) h.1).2
        ⟨c, fun i v hv => (mem_filter.1 hv).2, h⟩

/-- **The formulation of Kim and Lew with faces.** For `m < |V|` a map has a universal center with
`m` vertices exactly if there are pairwise disjoint sets `A₁, …, A_r` and a set `J` of `m` vertices
such that, for every vertex `v` outside of `J`, the images of the faces spanned by the sets
`A_i ∩ (J ∪ {v})` have a common point. -/
theorem exists_isUniversalCenter_iff_exists_disjoint (hr : 0 < r) (hm : m < Fintype.card V) :
    (∃ C : Fin r → Finset V, ∑ i, #(C i) = m ∧ IsUniversalCenter f C) ↔
      ∃ (A : Fin r → Finset V) (J : Finset V), Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        #J = m ∧ ∀ v ∉ J, (⋂ i, f '' face (A i ∩ insert v (J : Set V))).Nonempty := by
  classical
  rw [exists_isUniversalCenter_iff_exists_isTverbergCenter hm]
  constructor
  · rintro ⟨c, J, hJ, -, h⟩
    refine ⟨fun i => {v | c v = i}, J, fun i j hij => disjoint_left.2 fun v hi hj =>
      hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2), hJ, fun v hv => ?_⟩
    refine (h v hv).mono (Set.iInter_mono fun i => Set.image_mono (face_mono fun u hu => ?_))
    exact ⟨by simpa using hu.2, hu.1⟩
  · rintro ⟨A, J, hA, hJ, h⟩
    refine ⟨fun v => if h : ∃ i, v ∈ A i then h.choose else ⟨0, hr⟩, J, hJ, ?_, fun v hv => ?_⟩
    · by_contra! hcon
      rw [eq_univ_of_forall hcon, card_univ] at hJ
      omega
    · refine (h v hv).mono (Set.iInter_mono fun i => Set.image_mono (face_mono fun u hu => ?_))
      have hu' : ∃ i, u ∈ A i := ⟨i, hu.1⟩
      refine ⟨hu.2, ?_⟩
      simp only [hu', dite_true]
      by_contra hij
      exact disjoint_left.1 (hA hij) hu'.choose_spec hu.1

/-! ### Relabelling the vertex set -/

/-- Universal centers can be transported along a bijection `e : V ≃ W` of vertex sets. -/
theorem isUniversalCenter_comp_equiv (e : V ≃ W) {f : (W → ℝ) → E} :
    IsUniversalCenter (fun x : V → ℝ => f (x ∘ e.symm)) C ↔
      IsUniversalCenter f fun i => (C i).map e.toEmbedding := by
  have key : ∀ A : Set V, (fun x : V → ℝ => f (x ∘ e.symm)) '' face A = f '' face (e '' A) := by
    intro A
    have h := image_comp_extend_face e.toEmbedding f A
    simp only [extend_equiv] at h
    exact h
  have h1 : ∀ (i j : Fin r) (v : V),
      e '' (if i = j then insert v (C i : Set V) else C i) =
        if i = j then insert (e v) ((C i).map e.toEmbedding : Set W)
          else ((C i).map e.toEmbedding : Set W) := by
    intro i j v
    split_ifs <;> simp [Set.image_insert_eq]
  simp only [IsUniversalCenter, key, h1, disjoint_map]
  refine and_congr_right fun _ => ?_
  rw [← e.forall_congr_right]
  simp

/-- The conjecture for `n = |V|` vertices, stated for the vertex set `V`. -/
theorem centerConjectureAt_card_iff {d : ℕ} : CenterConjectureAt r d (Fintype.card V) ↔
    ∀ f : (V → ℝ) → Fin d → ℝ, ContinuousOn f (simplex V) →
      ∃ C : Fin r → Finset V, ∑ i, #(C i) = (r - 1) * (d + 1) ∧ IsUniversalCenter f C := by
  let e := Fintype.equivFin V
  constructor
  · intro h f hf
    have hf' := ContinuousOn.comp_extend e.symm.toEmbedding hf
    simp only [extend_equiv] at hf'
    obtain ⟨C, hC, h⟩ := h _ hf'
    exact ⟨_, by simpa using hC, (isUniversalCenter_comp_equiv e.symm (f := f)).1 h⟩
  · intro h f hf
    obtain ⟨C, hC, h⟩ := h (fun x => f (x ∘ e.symm)) (by
      simpa only [extend_equiv] using ContinuousOn.comp_extend e.toEmbedding hf)
    exact ⟨_, by simpa using hC, (isUniversalCenter_comp_equiv e (f := f)).1 h⟩

end TopComb.TolerantTverberg
