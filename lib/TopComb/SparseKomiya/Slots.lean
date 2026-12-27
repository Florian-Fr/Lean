module

public import TopComb.SparseKomiya.ProductOfSimplices

/-!
# Divisions of intervals and sets that avoid the cut points

A point `x` of the standard simplex with coordinates `x 0, …, x (m - 1)` divides the interval
`(α, α + β)` into `m` consecutive intervals of lengths `β x j`.

* `cut x j = x 0 + ⋯ + x (j - 1)` and `slot α β x j`, the open interval between the cut points
  `α + β cut x j` and `α + β cut x (j + 1)`.
* `exists_subset_biUnion_slot`: a union of `r ≥ 1` closed intervals in `(α, α + β)` that contains no
  cut point is contained in the union of at most `r` nonempty slots.
* `isOpen_subset_biUnion_slot`: the points `x` such that a given compact set is contained in the
  union of given slots form an open set.
* `exists_injective_balanced_slots`: the sparse colorful covering theorem for families of sets on
  `e` intervals `(α t, α t + β)`, whose members meet each of these intervals in a union of `r`
  closed intervals.

These are the constructions in the proof of Theorem 1.8 of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.SparseKomiya

variable {m : ℕ}

/-- The partial sums `x 0 + ⋯ + x (j - 1)`, denoted `p_x(j)` in arXiv:2112.14421. -/
def cut (x : Fin m → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin m => (i : ℕ) < j, x i

/-- The open interval between the cut points `α + β cut x j` and `α + β cut x (j + 1)`. -/
def slot (α β : ℝ) (x : Fin m → ℝ) (j : Fin m) : Set ℝ :=
  Ioo (α + β * cut x j) (α + β * cut x (j + 1))

theorem cut_zero (x : Fin m → ℝ) : cut x 0 = 0 := by simp [cut]

theorem cut_self (x : Fin m → ℝ) : cut x m = ∑ i, x i := by simp [cut]

theorem cut_succ (x : Fin m → ℝ) (j : Fin m) : cut x (j + 1) = cut x j + x j := by
  have : (Finset.univ.filter fun i : Fin m => (i : ℕ) < j + 1) =
      insert j (Finset.univ.filter fun i : Fin m => (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cut, this, Finset.sum_insert (by simp), add_comm, cut]

theorem cut_mono {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) : Monotone (cut x) := fun _ _ hjl =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hjl) fun i _ _ => hx i

theorem continuous_cut (j : ℕ) : Continuous fun x : Fin m → ℝ => cut x j :=
  continuous_finsetSum _ fun i _ => continuous_apply i

/-- Different slots are disjoint. -/
theorem disjoint_slot {α β : ℝ} (hβ : 0 ≤ β) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) {j l : Fin m}
    (hjl : j ≠ l) : Disjoint (slot α β x j) (slot α β x l) := by
  wlog h : j < l generalizing j l
  · exact (this hjl.symm (lt_of_le_of_ne (not_lt.1 h) hjl.symm)).symm
  refine disjoint_left.2 fun y hy hy' => (hy.2.trans_le ?_).not_gt hy'.1
  have := mul_le_mul_of_nonneg_left (cut_mono hx (show (j : ℕ) + 1 ≤ l from h)) hβ
  linarith

/-- A closed interval in `(α, α + β)` that contains no cut point is contained in a nonempty
slot. -/
theorem exists_Icc_subset_slot {α β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ}
    (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) {a b : ℝ} (hab : Icc a b ⊆ Ioo α (α + β))
    (hcut : ∀ j : ℕ, 0 < j → j < m → α + β * cut x j ∉ Icc a b) :
    ∃ j, 0 < x j ∧ Icc a b ⊆ slot α β x j := by
  rcases lt_or_ge b a with hba | hba
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
    exact ⟨j, lt_of_le_of_ne (hx.1 j) hj.symm, by simp [Icc_eq_empty_of_lt hba]⟩
  have ha := hab (left_mem_Icc.2 hba)
  -- the last slot that begins before `a`
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h
    simp at hx
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j : Fin m => α + β * cut x j < a) id
    ⟨⟨0, hm⟩, by simpa [cut_zero] using ha.1⟩
  have hja := (Finset.mem_filter.1 hj).2
  have hsub : Icc a b ⊆ slot α β x j := fun y hy => by
    refine ⟨hja.trans_le hy.1, ?_⟩
    rcases Nat.lt_or_ge (j + 1) m with hjm | hjm
    · by_contra hle
      refine hcut (j + 1) j.val.succ_pos hjm ⟨?_, (not_lt.1 hle).trans hy.2⟩
      by_contra hlt
      have := hmax ⟨j + 1, hjm⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩)
      simp [Fin.le_def] at this
    · rw [show (j : ℕ) + 1 = m by omega, cut_self, hx.2, mul_one]
      exact (hab hy).2
  refine ⟨j, ?_, hsub⟩
  have := (hsub (left_mem_Icc.2 hba)).1.trans (hsub (left_mem_Icc.2 hba)).2
  rw [cut_succ] at this
  by_contra hj0
  nlinarith

/-- A union of `r ≥ 1` closed intervals in `(α, α + β)` that contains no cut point is contained in
the union of at most `r` nonempty slots. -/
theorem exists_subset_biUnion_slot {α β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ}
    (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) {r : ℕ} (hr : 1 ≤ r) {a b : Fin r → ℝ}
    (hab : ⋃ s, Icc (a s) (b s) ⊆ Ioo α (α + β))
    (hcut : ∀ j : ℕ, 0 < j → j < m → α + β * cut x j ∉ ⋃ s, Icc (a s) (b s)) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ S.card ≤ r ∧ (∀ j ∈ S, 0 < x j) ∧
      ⋃ s, Icc (a s) (b s) ⊆ ⋃ j ∈ S, slot α β x j := by
  classical
  choose c hc hcs using fun s => exists_Icc_subset_slot hβ hx (iUnion_subset_iff.1 hab s)
    fun j h0 hj h => hcut j h0 hj (mem_iUnion.2 ⟨s, h⟩)
  refine ⟨Finset.univ.image c, ⟨c ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans (by simp), ?_, iUnion_subset fun s y hy => ?_⟩
  · intro j hj
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
    exact hc s
  · exact mem_iUnion₂.2 ⟨c s, Finset.mem_image_of_mem _ (Finset.mem_univ _), hcs s hy⟩

/-- For a compact set `K`, the points `x` for which `K` is contained in the union of given slots
form an open set. -/
theorem isOpen_subset_biUnion_slot {α β : ℝ} {K : Set ℝ} (hK : IsCompact K) (S : Finset (Fin m)) :
    IsOpen {x : Fin m → ℝ | K ⊆ ⋃ j ∈ S, slot α β x j} := by
  refine isOpen_iff_eventually.2 fun x₀ hx₀ => ?_
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hx₀ hy)
  have h : IsOpen {z : (Fin m → ℝ) × ℝ | z.2 ∈ slot α β z.1 j} := by
    have h1 := (continuous_cut (m := m) j).comp (continuous_fst (Y := ℝ))
    have h2 := (continuous_cut (m := m) (j + 1)).comp (continuous_fst (Y := ℝ))
    exact (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))
  have h' : ∀ᶠ z in nhds (x₀, y), z.2 ∈ slot α β z.1 j := h.mem_nhds hyj
  exact h'.mono fun z hz => mem_iUnion₂.2 ⟨j, hj, hz⟩

/-- **The covering step for families of sets on several intervals** (proof of Theorem 1.8 of
arXiv:2112.14421). Let `F i`, for `n > e (m - 1)` colors `i`, be families of sets in the union of
the intervals `(α t, α t + β)`, `t < e`, that meet each of these intervals in a
union of `r ≥ 1` closed intervals. Suppose that at least `e (m - 1) + 1` points are necessary to
pierce the families of any `n - e (m - 1)` colors. Then there are finitely many distinct colors
`π a`, members `f a ∈ F (π a)`, nonempty sets `S a t ⊆ [m]` with at most `r` elements, and weights
`μ a ≥ 0` that write the center of the product of `e` simplices as a convex combination of the
barycenters of the faces of the families `S a`, such that `f a` and `f b` are disjoint if `S a t`
and `S b t` are disjoint for all `t`. -/
theorem exists_injective_balanced_slots {ι : Type*} [Fintype ι] {e r : ℕ} (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hn : e * (m - 1) < Fintype.card ι) {α : Fin e → ℝ} {β : ℝ} (hβ : 0 < β)
    {F : ι → Set (Set ℝ)} (hF : ∀ i, ∀ f ∈ F i, f ⊆ ⋃ t, Ioo (α t) (α t + β))
    (hFr : ∀ i, ∀ f ∈ F i, ∀ t, ∃ a b : Fin r → ℝ,
      f ∩ Ioo (α t) (α t + β) = ⋃ s, Icc (a s) (b s))
    (hτ : ∀ I : Finset ι, I.card = Fintype.card ι - e * (m - 1) → ∀ T : Finset ℝ,
      (∀ i ∈ I, ∀ f ∈ F i, ∃ s ∈ T, s ∈ f) → e * (m - 1) < T.card) :
    ∃ (N : ℕ) (π : Fin N → ι) (f : Fin N → Set ℝ) (S : Fin N → Fin e → Finset (Fin m))
      (μ : Fin N → ℝ),
      Function.Injective π ∧ (∀ a, f a ∈ F (π a)) ∧ (∀ a t, (S a t).Nonempty ∧ (S a t).card ≤ r) ∧
        (∀ a, 0 ≤ μ a) ∧ (∀ t j, ∑ a with j ∈ S a t, μ a / (S a t).card = 1 / m) ∧
          ∀ a b, (∀ t, Disjoint (S a t) (S b t)) → Disjoint (f a) (f b) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A : ι → (Fin e → Finset (Fin m)) → Set (Fin e → Fin m → ℝ) := fun i S =>
    ⋃ f ∈ F i, ⋂ t, {x | (S t).card ≤ r ∧
      f ∩ Ioo (α t) (α t + β) ⊆ ⋃ j ∈ S t, slot (α t) β (x t) j}
  have hA : ∀ i S, IsOpen (A i S) := fun i S => by
    refine isOpen_biUnion fun f hf => isOpen_iInter_of_finite fun t => isOpen_const.and ?_
    obtain ⟨a, b, hab⟩ := hFr i f hf t
    have hK : IsCompact (f ∩ Ioo (α t) (α t + β)) := by
      rw [hab]
      exact isCompact_iUnion fun _ => isCompact_Icc
    exact (isOpen_subset_biUnion_slot hK (S t)).preimage
      (continuous_apply (A := fun _ : Fin e => Fin m → ℝ) t)
  obtain ⟨π, S, x, μ, hπ, hS, hx, hxA, hμ, hbal⟩ := exists_injective_balanced (ι := ι)
    (R := Fin e) (J := Fin m) (by simpa using hn) (Or.inr hA) fun I hI x hx => by
      -- the cut points do not pierce the families of the colors in `I`
      let T : Finset ℝ := (Finset.univ ×ˢ Finset.range (m - 1)).image fun q : Fin e × ℕ =>
        α q.1 + β * cut (x q.1) (q.2 + 1)
      have hT : T.card ≤ e * (m - 1) := Finset.card_image_le.trans (by simp)
      obtain ⟨i, hi, f, hf, hfT⟩ : ∃ i ∈ I, ∃ f ∈ F i, ∀ s ∈ T, s ∉ f := by
        by_contra! h
        exact (hτ I (by simpa using hI) T h).not_ge hT
      have hrow : ∀ t, ∃ S : Finset (Fin m), S.Nonempty ∧ S.card ≤ r ∧ (∀ j ∈ S, 0 < x t j) ∧
          f ∩ Ioo (α t) (α t + β) ⊆ ⋃ j ∈ S, slot (α t) β (x t) j := fun t => by
        obtain ⟨a, b, hab⟩ := hFr i f hf t
        rw [hab]
        refine exists_subset_biUnion_slot hβ (hx t) hr (hab ▸ inter_subset_right)
          fun j h0 hj h => ?_
        rw [← hab] at h
        refine hfT _ (Finset.mem_image.2 ⟨(t, j - 1), ?_, ?_⟩) h.1
        · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
          omega
        · simp only [Nat.sub_add_cancel h0]
      choose S hS using hrow
      exact ⟨i, hi, S, mem_iUnion₂.2 ⟨f, hf, mem_iInter.2 fun t => ⟨(hS t).2.1, (hS t).2.2.2⟩⟩,
        fun t => ⟨(hS t).1, (hS t).2.2.1⟩⟩
  choose f hf hfS using fun a => mem_iUnion₂.1 (hxA a)
  have hfS' := fun a t => mem_iInter.1 (hfS a) t
  refine ⟨_, π, f, S, μ, hπ, hf, fun a t => ⟨hS a t, (hfS' a t).1⟩, hμ,
    fun t j => ?_, fun a b hab => disjoint_left.2 fun y hya hyb => ?_⟩
  · have h := hbal t j
    rw [show (Fintype.card (Fin m) : ℝ) = m by simp] at h
    rw [← h]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hF _ _ (hf a) hya)
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 ((hfS' a t).2 ⟨hya, ht⟩)
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 ((hfS' b t).2 ⟨hyb, ht⟩)
  have hjl : j ≠ l := fun h => Finset.disjoint_left.1 (hab t) hj (h ▸ hl)
  exact disjoint_left.1 (disjoint_slot hβ.le (hx t).1 hjl) hyj hyl

end TopComb.SparseKomiya
