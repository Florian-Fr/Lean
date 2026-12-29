module

public import TopComb.Piercing.IntersectingBoxPairs
public import TopComb.Piercing.RectanglePiercing

/-!
# The largest piercing number of a family of boxes with few disjoint members

For a finite family `F` of closed axis-parallel boxes in `ℝ^d` let `ν(F)` be the largest number of
pairwise disjoint members and `τ(F)` the least number of points that meet all members. The number
`f(n, d)` is the largest value of `τ(F)` for families with `ν(F) ≤ n`. Boxes may be degenerate and
repeated, but not empty.

* `TopComb.Piercing.exists_cut`: a family of sets with `ν ≤ k + l + 1`, to each of which an interval
  `[a i, b i]` of a linear order is assigned such that members with disjoint intervals are disjoint,
  has a cut `t` such that `ν ≤ k` for the members to the left of `t` and `ν ≤ l` for the members to
  the right of `t`.
* `TopComb.Piercing.maxBoxPiercingNumber n d`: the number `f(n, d)`.
* `TopComb.Piercing.bddAbove_piercingNumber`: the number `f(n, d)` is finite, and
  `TopComb.Piercing.exists_matchingNumber_eq_and_piercingNumber_eq`: for `d ≥ 1` it is attained by a
  family with `ν(F) = n`.
* `TopComb.Piercing.maxBoxPiercingNumber_one_left`, `TopComb.Piercing.maxBoxPiercingNumber_one`:
  `f(1, d) = 1` and `f(n, 1) = n`.
* `TopComb.Piercing.maxBoxPiercingNumber_succ_le`: the recursion
  `f(k + l + 1, d + 1) ≤ f(k, d + 1) + f(l, d + 1) + f(k + l + 1, d)` of D. G. Fon-Der-Flaass and
  A. V. Kostochka.
* `TopComb.Piercing.add_maxBoxPiercingNumber_le`: `f(k, d) + f(l, d) ≤ f(k + l, d)` for `d ≥ 1`.

The recursion is proved by a cut with a hyperplane `x j = t`: the boxes on each side are pierced
separately, and the boxes that meet the hyperplane are given by boxes in `ℝ^d`.

## References

* A. Akopyan, *On Point Coverings of Boxes in `ℝ^d`*, arXiv:0706.3405; Math. Notes 83 (2008).
* D. G. Fon-Der-Flaass, A. V. Kostochka, *Covering boxes by points*, Discrete Math. 120 (1993),
  269–275.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Piercing

open Rectangles

variable {ι X : Type*} {d k l m n : ℕ}

/-! ### Subfamilies -/

/-- No `n + 1` members of the family `F` with indices in `s` are pairwise disjoint. -/
def MatchingLEOn (s : Finset ι) (F : ι → Set X) (n : ℕ) : Prop :=
  ∀ u ⊆ s, (u : Set ι).PairwiseDisjoint F → #u ≤ n

/-- Some set of at most `m` points meets all members of `F` with indices in `s`. -/
def PiercedOn (s : Finset ι) (F : ι → Set X) (m : ℕ) : Prop :=
  ∃ P : Finset X, #P ≤ m ∧ ∀ i ∈ s, ∃ x ∈ P, x ∈ F i

theorem MatchingLEOn.mono {s u : Finset ι} {F : ι → Set X} (h : MatchingLEOn s F n) (hu : u ⊆ s) :
    MatchingLEOn u F n :=
  fun v hv => h v (hv.trans hu)

theorem MatchingLEOn.eq_empty {s : Finset ι} {F : ι → Set X} (h : MatchingLEOn s F 0) : s = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  simpa using h {i} (singleton_subset_iff.2 hi) (by simp)

/-- The points for three subfamilies pierce every family contained in their union. -/
theorem PiercedOn.of_cover {s s₁ s₂ s₃ : Finset ι} {F : ι → Set X} (h₁ : PiercedOn s₁ F k)
    (h₂ : PiercedOn s₂ F l) (h₃ : PiercedOn s₃ F m) (hs : ∀ i ∈ s, i ∈ s₁ ∨ i ∈ s₂ ∨ i ∈ s₃) :
    PiercedOn s F (k + l + m) := by
  classical
  obtain ⟨P, hP, h₁⟩ := h₁
  obtain ⟨Q, hQ, h₂⟩ := h₂
  obtain ⟨R, hR, h₃⟩ := h₃
  refine ⟨P ∪ Q ∪ R, ?_, fun i hi => ?_⟩
  · have := card_union_le (P ∪ Q) R
    have := card_union_le P Q
    lia
  · rcases hs i hi with h | h | h
    · obtain ⟨x, hx, hxi⟩ := h₁ i h
      exact ⟨x, by simp [hx], hxi⟩
    · obtain ⟨x, hx, hxi⟩ := h₂ i h
      exact ⟨x, by simp [hx], hxi⟩
    · obtain ⟨x, hx, hxi⟩ := h₃ i h
      exact ⟨x, by simp [hx], hxi⟩

/-- **Cutting a family.** Let an interval `[a i, b i]` of a linear order be assigned to each member
of a family such that members with disjoint intervals are disjoint. If no `k + l + 2` members are
pairwise disjoint, then there is `t` such that no `k + 1` members with intervals to the left of `t`
and no `l + 1` members with intervals to the right of `t` are pairwise disjoint. -/
theorem exists_cut {α : Type*} [LinearOrder α] [Nonempty α] {s : Finset ι} {F : ι → Set X}
    {a b : ι → α} (hab : ∀ i, a i ≤ b i) (hF : ∀ i j, b i < a j → Disjoint (F i) (F j))
    (h : MatchingLEOn s F (k + l + 1)) :
    ∃ t, MatchingLEOn {i ∈ s | b i < t} F k ∧ MatchingLEOn {i ∈ s | t < a i} F l := by
  classical
  by_cases hk : MatchingLEOn s F k
  · obtain ⟨t, ht⟩ := (s.image b).exists_le
    refine ⟨t, hk.mono (filter_subset _ _), fun u hu _ => ?_⟩
    rw [subset_empty.1 (hu.trans fun i hi => ?_), card_empty]
    · exact Nat.zero_le _
    · obtain ⟨his, hi⟩ := mem_filter.1 hi
      exact absurd (hi.trans_le ((hab i).trans (ht _ (mem_image_of_mem b his)))) (lt_irrefl _)
  -- the members `i` such that `k + 1` disjoint members end not after `i`
  let A : Finset ι :=
    {i ∈ s | ∃ u ⊆ s, (u : Set ι).PairwiseDisjoint F ∧ k < #u ∧ ∀ j ∈ u, b j ≤ b i}
  have hA : ∀ u ⊆ s, (u : Set ι).PairwiseDisjoint F → k < #u → ∃ i ∈ u, i ∈ A := by
    intro u hu hd hku
    obtain ⟨i, hi, hmax⟩ := u.exists_max_image b (card_pos.1 (by lia))
    exact ⟨i, hi, mem_filter.2 ⟨hu hi, u, hu, hd, hku, hmax⟩⟩
  have hne : A.Nonempty := by
    simp only [MatchingLEOn, not_forall, not_le] at hk
    obtain ⟨u, hu, hd, hku⟩ := hk
    obtain ⟨i, -, hi⟩ := hA u hu hd hku
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hmin⟩ := A.exists_min_image b hne
  refine ⟨b i, fun u hu hd => ?_, fun v hv hd => ?_⟩
  · by_contra! hku
    obtain ⟨j, hj, hjA⟩ := hA u (hu.trans (filter_subset _ _)) hd hku
    exact (hmin j hjA).not_gt (mem_filter.1 (hu hj)).2
  · obtain ⟨-, u, hu, hud, hku, hle⟩ := mem_filter.1 hi
    have hlt : ∀ x ∈ u, ∀ y ∈ v, b x < a y := fun x hx y hy =>
      (hle x hx).trans_lt (mem_filter.1 (hv hy)).2
    have huv : Disjoint u v := disjoint_left.2 fun x hx hy =>
      ((hlt x hx x hy).trans_le (hab x)).false
    have h1 := h (u ∪ v) (union_subset hu (hv.trans (filter_subset _ _))) (by
      rw [coe_union, Set.pairwiseDisjoint_union]
      exact ⟨hud, hd, fun x hx y hy _ => hF x y (hlt x hx y hy)⟩)
    rw [card_union_of_disjoint huv] at h1
    lia

/-! ### Cutting boxes with a hyperplane -/

/-- Families of boxes in `ℝ^d` with `ν ≤ n` are pierced by `m` points. -/
def BoxBound (n d m : ℕ) : Prop :=
  ∀ (N : ℕ) (F : Fin N → Set (Fin d → ℝ)), (∀ i, IsClosedBox (F i)) → matchingNumber F ≤ n →
    piercingNumber F ≤ m

theorem BoxBound.piercedOn (h : BoxBound n d m) {F : ι → Set (Fin d → ℝ)}
    (hF : ∀ i, IsClosedBox (F i)) {s : Finset ι} (hs : MatchingLEOn s F n) : PiercedOn s F m := by
  let e : Fin #s ↪ ι := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hν : matchingNumber (F ∘ e) ≤ n := matchingLE_iff.1 fun u hu => by
    rw [← card_map e]
    refine hs _ (fun i hi => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact (s.equivFin.symm j).2
    · rw [coe_map]
      exact (Set.InjOn.pairwiseDisjoint_image e.injective.injOn).2 hu
  obtain ⟨P, hP, hPF⟩ := exists_card_eq_piercingNumber fun i => (hF (e i)).nonempty
  refine ⟨P, hP.trans_le (h _ _ (fun i => hF (e i)) hν), fun i hi => ?_⟩
  simpa [e] using hPF (s.equivFin ⟨i, hi⟩)

theorem boxBound_of_piercedOn (h : ∀ (N : ℕ) (F : Fin N → Set (Fin d → ℝ)),
    (∀ i, IsClosedBox (F i)) → MatchingLEOn univ F n → PiercedOn univ F m) : BoxBound n d m := by
  intro N F hF hν
  obtain ⟨P, hP, hPF⟩ := h N F hF fun u _ => matchingLE_iff.2 hν u
  exact (piercingNumber_le_card fun i => hPF i (mem_univ i)).trans hP

/-- **Cutting a family of boxes with a hyperplane.** If no `k + l + 2` members of a finite family of
boxes are pairwise disjoint, then a hyperplane `x j = t` leaves a subfamily `s₁` without `k + 1`
pairwise disjoint members on one side and a subfamily `s₂` without `l + 1` pairwise disjoint members
on the other side. The other boxes meet the hyperplane: they contain every point with the
coordinate `x j = t` whose other coordinates are those of points of the box. -/
theorem exists_hyperplane_cut {κ : Type*} {F : ι → Set (κ → ℝ)}
    (hF : ∀ i, IsClosedBox (F i)) {s : Finset ι} (h : MatchingLEOn s F (k + l + 1)) (j : κ) :
    ∃ (t : ℝ) (s₁ s₂ s₃ : Finset ι), MatchingLEOn s₁ F k ∧ MatchingLEOn s₂ F l ∧ s₂ ⊆ s ∧ s₃ ⊆ s ∧
      (∀ i ∈ s, i ∈ s₁ ∨ i ∈ s₂ ∨ i ∈ s₃) ∧
      ∀ i ∈ s₃, ∀ x : κ → ℝ, x j = t → (∀ c ≠ j, ∃ y ∈ F i, y c = x c) → x ∈ F i := by
  classical
  choose a b hab hF using hF
  obtain ⟨t, h₁, h₂⟩ := exists_cut (a := fun i => a i j) (b := fun i => b i j) (fun i => hab i j)
    (fun i i' hlt => Set.disjoint_left.2 fun x hx hx' => by
      rw [hF] at hx hx'
      exact (((hx' j trivial).1.trans (hx j trivial).2).trans_lt hlt).false) h
  refine ⟨t, _, _, {i ∈ s | a i j ≤ t ∧ t ≤ b i j}, h₁, h₂, filter_subset _ _, filter_subset _ _,
    fun i hi => ?_, fun i hi x hx hy => ?_⟩
  · simp only [mem_filter, hi, true_and]
    by_cases h1 : b i j < t
    · exact .inl h1
    · by_cases h2 : t < a i j
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨not_lt.1 h2, not_lt.1 h1⟩)
  · rw [hF]
    intro c _
    by_cases hc : c = j
    · subst hc
      exact hx ▸ (mem_filter.1 hi).2
    · obtain ⟨y, hy, hyc⟩ := hy c hc
      rw [hF] at hy
      exact hyc ▸ hy c trivial

/-- The recursion for upper bounds: a cut with a hyperplane. -/
theorem BoxBound.succ {p q r : ℕ} (hk : BoxBound k (d + 1) p) (hl : BoxBound l (d + 1) q)
    (hd : BoxBound (k + l + 1) d r) : BoxBound (k + l + 1) (d + 1) (p + q + r) := by
  classical
  refine boxBound_of_piercedOn fun N F hF hν => ?_
  obtain ⟨t, s₁, s₂, s₃, h₁, h₂, -, -, hs, h₃⟩ := exists_hyperplane_cut hF hν 0
  refine (hk.piercedOn hF h₁).of_cover (hl.piercedOn hF h₂) ?_ hs
  -- the images of the boxes under the projection along the first coordinate
  let G : Fin N → Set (Fin d → ℝ) := fun i => Fin.tail '' F i
  have hG : ∀ i, IsClosedBox (G i) := by
    intro i
    obtain ⟨a, b, hab, h⟩ := hF i
    refine ⟨Fin.tail a, Fin.tail b, fun c => hab c.succ, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ c -
      rw [h] at hy
      exact hy c.succ trivial
    · refine ⟨Fin.cons (a 0) x, ?_, Fin.tail_cons _ _⟩
      rw [h]
      intro c _
      refine Fin.cases ?_ (fun c => ?_) c
      · simpa using hab 0
      · simpa [Fin.tail] using hx c trivial
  obtain ⟨P, hP, hPG⟩ := hd.piercedOn hG (s := s₃) fun u _ hu => hν u (subset_univ u) <|
    hu.imp_on fun i _ i' _ _ hd => Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 hd (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx')
  refine ⟨P.image (Fin.cons t), card_image_le.trans hP, fun i hi => ?_⟩
  obtain ⟨p, hp, y, hy, rfl⟩ := hPG i hi
  refine ⟨_, mem_image_of_mem _ hp, h₃ i hi _ (Fin.cons_zero _ _) fun c hc => ⟨y, hy, ?_⟩⟩
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc
  rfl

theorem boxBound_zero (d : ℕ) : BoxBound 0 d 0 :=
  boxBound_of_piercedOn fun _ _ _ hν => ⟨∅, le_rfl, by simp [hν.eq_empty]⟩

theorem boxBound_dim_zero (n : ℕ) : BoxBound n 0 1 :=
  boxBound_of_piercedOn fun _ F hF _ => ⟨{0}, by simp, fun i _ => by
    obtain ⟨x, hx⟩ := (hF i).nonempty
    exact ⟨0, mem_singleton_self _, Subsingleton.elim x 0 ▸ hx⟩⟩

/-- Pairwise intersecting boxes have a common point. -/
theorem boxBound_one : ∀ d, BoxBound 1 d 1
  | 0 => boxBound_dim_zero 1
  | d + 1 => (boxBound_zero _).succ (boxBound_zero _) (boxBound_one d)

theorem exists_boxBound (n d : ℕ) : ∃ m, BoxBound n d m := by
  induction d generalizing n with
  | zero => exact ⟨1, boxBound_dim_zero n⟩
  | succ d ihd =>
    induction n with
    | zero => exact ⟨0, boxBound_zero _⟩
    | succ n ihn =>
      obtain ⟨q, hq⟩ := ihn
      obtain ⟨r, hr⟩ := ihd (n + 1)
      refine ⟨q + 0 + r, hq.succ (boxBound_zero _) hr⟩

/-! ### The largest piercing number -/

/-- The number `f(n, d)`: the largest piercing number of a finite family of closed axis-parallel
boxes in `ℝ^d` with at most `n` pairwise disjoint members. -/
def maxBoxPiercingNumber (n d : ℕ) : ℕ :=
  sSup {m | ∃ (N : ℕ) (F : Fin N → Set (Fin d → ℝ)), (∀ i, IsClosedBox (F i)) ∧
    matchingNumber F ≤ n ∧ piercingNumber F = m}

/-- The number `f(n, d)` is finite. -/
theorem bddAbove_piercingNumber (n d : ℕ) :
    BddAbove {m | ∃ (N : ℕ) (F : Fin N → Set (Fin d → ℝ)), (∀ i, IsClosedBox (F i)) ∧
      matchingNumber F ≤ n ∧ piercingNumber F = m} := by
  obtain ⟨m, hm⟩ := exists_boxBound n d
  refine ⟨m, ?_⟩
  rintro _ ⟨N, F, hF, hν, rfl⟩
  exact hm N F hF hν

theorem maxBoxPiercingNumber_le_iff : maxBoxPiercingNumber n d ≤ m ↔ BoxBound n d m := by
  refine ⟨fun h N F hF hν => (le_csSup (bddAbove_piercingNumber n d) ⟨N, F, hF, hν, rfl⟩).trans h,
    fun h => csSup_le' ?_⟩
  rintro _ ⟨N, F, hF, hν, rfl⟩
  exact h N F hF hν

theorem boxBound_maxBoxPiercingNumber (n d : ℕ) : BoxBound n d (maxBoxPiercingNumber n d) :=
  maxBoxPiercingNumber_le_iff.1 le_rfl

/-- `τ(F) ≤ f(n, d)` for every finite family `F` of boxes in `ℝ^d` with `ν(F) ≤ n`. -/
theorem piercingNumber_le_maxBoxPiercingNumber [Fintype ι] {F : ι → Set (Fin d → ℝ)}
    (hF : ∀ i, IsClosedBox (F i)) (hν : matchingNumber F ≤ n) :
    piercingNumber F ≤ maxBoxPiercingNumber n d := by
  obtain ⟨P, hP, h⟩ := (boxBound_maxBoxPiercingNumber n d).piercedOn hF (s := univ)
    fun u _ => matchingLE_iff.2 hν u
  exact (piercingNumber_le_card fun i => h i (mem_univ i)).trans hP

/-- The number `f(n, d)` is attained. -/
theorem exists_piercingNumber_eq (n d : ℕ) :
    ∃ (N : ℕ) (F : Fin N → Set (Fin d → ℝ)), (∀ i, IsClosedBox (F i)) ∧ matchingNumber F ≤ n ∧
      piercingNumber F = maxBoxPiercingNumber n d := by
  refine Nat.sSup_mem ?_ (bddAbove_piercingNumber n d)
  exact ⟨_, 0, Fin.elim0, fun i => i.elim0, matchingLE_iff.1 fun u _ =>
    (card_le_univ u).trans (by simp), rfl⟩

@[gcongr]
theorem maxBoxPiercingNumber_mono (h : m ≤ n) :
    maxBoxPiercingNumber m d ≤ maxBoxPiercingNumber n d :=
  maxBoxPiercingNumber_le_iff.2 fun N F hF hν =>
    boxBound_maxBoxPiercingNumber n d N F hF (hν.trans h)

@[simp]
theorem maxBoxPiercingNumber_zero (d : ℕ) : maxBoxPiercingNumber 0 d = 0 :=
  Nat.le_zero.1 (maxBoxPiercingNumber_le_iff.2 (boxBound_zero d))

/-- `f(1, d) = 1`: pairwise intersecting boxes have a common point. -/
@[simp]
theorem maxBoxPiercingNumber_one_left (d : ℕ) : maxBoxPiercingNumber 1 d = 1 := by
  refine (maxBoxPiercingNumber_le_iff.2 (boxBound_one d)).antisymm ?_
  let F : Fin 1 → Set (Fin d → ℝ) := fun _ => Set.univ.pi fun _ => Set.Icc 0 0
  have hF : ∀ i, IsClosedBox (F i) := fun _ => ⟨0, 0, fun _ => le_rfl, rfl⟩
  have h := piercingNumber_le_maxBoxPiercingNumber (n := 1) hF
    (matchingLE_iff.1 fun u _ => by simpa using card_le_univ u)
  obtain ⟨S, hS, hSF⟩ := exists_card_eq_piercingNumber fun i => (hF i).nonempty
  obtain ⟨x, hx, -⟩ := hSF 0
  have := card_pos.2 ⟨x, hx⟩
  lia

/-- **The recursion of Fon-Der-Flaass and Kostochka**:
`f(n, d) ≤ min {f(k, d) + f(n - k - 1, d)} + f(n, d - 1)`, where `0 ≤ k ≤ n - 1`. The first
proposition of arXiv:0706.3405, with `n = k + l + 1` and with `d + 1` in place of `d`. -/
theorem maxBoxPiercingNumber_succ_le (k l d : ℕ) :
    maxBoxPiercingNumber (k + l + 1) (d + 1) ≤
      maxBoxPiercingNumber k (d + 1) + maxBoxPiercingNumber l (d + 1) +
        maxBoxPiercingNumber (k + l + 1) d :=
  maxBoxPiercingNumber_le_iff.2 <| (boxBound_maxBoxPiercingNumber _ _).succ
    (boxBound_maxBoxPiercingNumber _ _) (boxBound_maxBoxPiercingNumber _ _)

/-- `f(k, d) + f(l, d) ≤ f(k + l, d)` for `d ≥ 1`: put two families side by side. -/
theorem add_maxBoxPiercingNumber_le (k l d : ℕ) :
    maxBoxPiercingNumber k (d + 1) + maxBoxPiercingNumber l (d + 1) ≤
      maxBoxPiercingNumber (k + l) (d + 1) := by
  classical
  obtain ⟨N, F, hF, hνF, hτF⟩ := exists_piercingNumber_eq k (d + 1)
  obtain ⟨M, G, hG, hνG, hτG⟩ := exists_piercingNumber_eq l (d + 1)
  choose a b hab hF' using hF
  choose a' b' hab' hG' using hG
  -- translate the second family to the right of the first one
  obtain ⟨t, ht⟩ := (univ.image fun i => b i 0).exists_le
  obtain ⟨t', ht'⟩ := (univ.image fun i => a' i 0).exists_ge
  let v : Fin (d + 1) → ℝ := fun _ => t - t' + 1
  let H : Fin N ⊕ Fin M → Set (Fin (d + 1) → ℝ) := Sum.elim F fun i => {x | x - v ∈ G i}
  have hl : ∀ i, ∀ x ∈ F i, x 0 ≤ t := fun i x hx => by
    rw [hF'] at hx
    exact (hx 0 trivial).2.trans (ht _ (mem_image_of_mem _ (mem_univ i)))
  have hr : ∀ i, ∀ x, x - v ∈ G i → t < x 0 := fun i x hx => by
    rw [hG'] at hx
    have h1 := (hx 0 trivial).1
    have h2 := ht' _ (mem_image_of_mem _ (mem_univ i))
    simp only [Pi.sub_apply, v] at h1
    linarith
  have hH : ∀ i, IsClosedBox (H i) := by
    rintro (i | i)
    · exact ⟨a i, b i, hab i, hF' i⟩
    · refine ⟨a' i + v, b' i + v, fun c => by simpa using hab' i c, Set.ext fun x => ?_⟩
      simp only [H, hG', Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc,
        Pi.sub_apply, Pi.add_apply, le_sub_iff_add_le, sub_le_iff_le_add]
  have hν : matchingNumber H ≤ k + l := matchingLE_iff.1 fun u hu => by
    have h1 := matchingLE_iff.2 hνF u.toLeft fun i hi j hj hij =>
      hu (mem_toLeft.1 hi) (mem_toLeft.1 hj) (Sum.inl_injective.ne hij)
    have h2 := matchingLE_iff.2 hνG u.toRight fun i hi j hj hij => by
      have h3 := hu (mem_toRight.1 hi) (mem_toRight.1 hj) (Sum.inr_injective.ne hij)
      refine Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h3 (?_ : x + v ∈ _) ?_
      · simpa [H] using hx
      · simpa [H] using hx'
    rw [← card_toLeft_add_card_toRight (u := u)]
    lia
  refine le_trans ?_ (piercingNumber_le_maxBoxPiercingNumber hH hν)
  obtain ⟨S, hS, hSH⟩ := exists_card_eq_piercingNumber fun i => (hH i).nonempty
  rw [← hS, ← hτF, ← hτG, ← card_filter_add_card_filter_not (s := S) fun x => x 0 ≤ t]
  refine Nat.add_le_add (piercingNumber_le_card fun i => ?_)
    (le_trans (piercingNumber_le_card fun i => ?_) (card_image_le (f := (· - v))))
  · obtain ⟨x, hx, hxi⟩ := hSH (.inl i)
    exact ⟨x, mem_filter.2 ⟨hx, hl i x hxi⟩, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := hSH (.inr i)
    exact ⟨x - v, mem_image_of_mem _ (mem_filter.2 ⟨hx, (hr i x hxi).not_ge⟩), hxi⟩

/-- For `d ≥ 1` the number `f(n, d)` is attained by a family with exactly `n` pairwise disjoint
members, so that the condition `ν(F) ≤ n` can be replaced by `ν(F) = n`. -/
theorem exists_matchingNumber_eq_and_piercingNumber_eq (n d : ℕ) :
    ∃ (N : ℕ) (F : Fin N → Set (Fin (d + 1) → ℝ)), (∀ i, IsClosedBox (F i)) ∧
      matchingNumber F = n ∧ piercingNumber F = maxBoxPiercingNumber n (d + 1) := by
  obtain ⟨N, F, hF, hν, hτ⟩ := exists_piercingNumber_eq n (d + 1)
  refine ⟨N, F, hF, hν.antisymm (not_lt.1 fun hlt => ?_), hτ⟩
  have h1 := piercingNumber_le_maxBoxPiercingNumber hF le_rfl
  have h2 := add_maxBoxPiercingNumber_le (matchingNumber F) 1 d
  have h3 : maxBoxPiercingNumber (matchingNumber F + 1) (d + 1) ≤ _ :=
    maxBoxPiercingNumber_mono hlt
  rw [maxBoxPiercingNumber_one_left] at h2
  lia

/-- `f(n, 1) = n`: a family of intervals is pierced by as many points as there are pairwise disjoint
members. -/
@[simp]
theorem maxBoxPiercingNumber_one (n : ℕ) : maxBoxPiercingNumber n 1 = n := by
  induction n with
  | zero => exact maxBoxPiercingNumber_zero 1
  | succ n ih =>
    have h1 := maxBoxPiercingNumber_succ_le n 0 0
    have h2 := maxBoxPiercingNumber_le_iff.2 (boxBound_dim_zero (n + 0 + 1))
    have h3 := add_maxBoxPiercingNumber_le n 1 0
    rw [zero_add, ih, maxBoxPiercingNumber_zero] at h1
    rw [zero_add, ih, maxBoxPiercingNumber_one_left] at h3
    simp only [add_zero] at h1 h2
    lia

end TopComb.Piercing
