module

public import TopComb.FairDivision.KKM

/-!
# Weak KKM covers and absent guests

P. Soberón, *Fair distributions for more participants than allocations*
(arXiv:2110.03600), Definition 2.3, Lemma 3.2 and Theorems 4.1 and 1.3.

For `k ≤ r ≤ n`, an `r`-weak KKM cover of the simplex of `k` piece lengths
gives one partition accommodating any `⌈(r-k)/k⌉` absences among `n` guests.
The assignment of the pieces to guests can depend on the absentees.

Weight the preference for each piece by its length and a continuous bump near
the preference set. Divide each guest's weights by the larger of their sum and
the `r`-th largest sum among all guests. Each guest contributes at most one,
and at least `r` guests contribute one. The normalized totals for the pieces
give a face-preserving map of the simplex. A preimage of its barycenter gives
a matrix to which Hall's theorem applies. Letting the bump radius tend to zero
gives membership in the closed preference sets.
-/

@[expose] public section

-- Use the set of barycentric coordinates as in `TopComb.FairDivision.KKM`.
set_option linter.deprecated false

noncomputable section

open Set Metric Filter
open scoped Topology BigOperators Classical

namespace TopComb.FairDivision

section Matrix

variable {k n r : ℕ}

/-- A version of Lemma 3.2 of arXiv:2110.03600 using only lower bounds on the
row sums. Every nonempty set of rows has at least `⌈(r-k)/k⌉` more neighbors
than its cardinality. -/
theorem matching_after_deletions_of_row_bound (hk : 0 < k) (hkr : k ≤ r)
    (a : Fin k → Fin n → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (hrow : ∀ j, (r : ℝ) / k ≤ ∑ i, a j i) (hcol : ∀ i, ∑ j, a j i ≤ 1)
    (C : Finset (Fin n)) (hC : C.card ≤ ⌈((r : ℝ) - k) / k⌉₊) :
    ∃ π : Fin k ↪ Fin n, ∀ j, π j ∉ C ∧ 0 < a j (π j) := by
  let N (j) := Finset.univ.filter fun i => 0 < a j i
  let t (j) := N j \ C
  have hHall (s : Finset (Fin k)) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let L := s.biUnion N
    have hmass : (s.card : ℝ) * (r / (k : ℝ)) ≤ L.card := by
      calc
        _ = ∑ _j ∈ s, (r : ℝ) / k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ s, ∑ i ∈ L, a j i := by
          refine Finset.sum_le_sum fun j hj => (hrow j).trans (le_of_eq ?_)
          refine (Finset.sum_subset (Finset.subset_univ L) fun i hi hiL => ?_).symm
          refine le_antisymm (le_of_not_gt fun h => hiL ?_) (ha j i)
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hi, h⟩⟩
        _ = ∑ i ∈ L, ∑ j ∈ s, a j i := Finset.sum_comm
        _ ≤ ∑ _i ∈ L, (1 : ℝ) := by
          exact Finset.sum_le_sum fun i _ =>
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
              (fun j _ _ => ha j i)).trans (hcol i)
        _ = _ := by simp
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hr' : 0 ≤ (r : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkr)
    have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr hs
    have hgap : ((r : ℝ) - k) / k ≤ L.card - (s.card : ℝ) := by
      rw [div_le_iff₀ hk']
      rw [← mul_div_assoc, div_le_iff₀ hk'] at hmass
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hr']
    have hle : s.card ≤ L.card := by
      exact_mod_cast sub_nonneg.mp ((div_nonneg hr' hk'.le).trans hgap)
    have hd : C.card ≤ L.card - s.card := hC.trans (Nat.ceil_le.mpr (by
      rw [Nat.cast_sub hle]
      exact hgap))
    have hsub : L \ C ⊆ s.biUnion t := by
      intro i hi
      obtain ⟨hil, hic⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hil
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨hij, hic⟩⟩
    have hrem := Finset.card_le_card_sdiff_add_card (s := L) (t := C)
    exact le_trans (by omega : s.card ≤ (L \ C).card) (Finset.card_le_card hsub)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨⟨f, hf⟩, fun j =>
    ⟨(Finset.mem_sdiff.mp (hft j)).2, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hft j)).1).2⟩⟩

/-- Lemma 3.2 of arXiv:2110.03600. Equal row sums and at least `r` columns of
sum one suffice for a positive matching avoiding any `⌈(r-k)/k⌉` columns. -/
theorem matching_after_deletions (hk : 0 < k) (hkr : k ≤ r)
    (a : Fin k → Fin n → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (hrow : ∀ j j', ∑ i, a j i = ∑ i, a j' i) (hcol : ∀ i, ∑ j, a j i ≤ 1)
    (hfull : r ≤ (Finset.univ.filter fun i => ∑ j, a j i = 1).card)
    (C : Finset (Fin n)) (hC : C.card ≤ ⌈((r : ℝ) - k) / k⌉₊) :
    ∃ π : Fin k ↪ Fin n, ∀ j, π j ∉ C ∧ 0 < a j (π j) := by
  refine matching_after_deletions_of_row_bound hk hkr a ha (fun j => ?_) hcol C hC
  rw [div_le_iff₀ (by exact_mod_cast hk : 0 < (k : ℝ))]
  let S := Finset.univ.filter fun i => ∑ j, a j i = 1
  calc
    (r : ℝ) ≤ S.card := by exact_mod_cast hfull
    _ = ∑ _i ∈ S, (1 : ℝ) := by simp
    _ = ∑ i ∈ S, ∑ b, a b i :=
      Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2.symm
    _ ≤ ∑ i, ∑ b, a b i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun i _ _ => Finset.sum_nonneg fun b _ => ha b i
    _ = ∑ b, ∑ i, a b i := Finset.sum_comm
    _ = ∑ _b : Fin k, ∑ i, a j i := Finset.sum_congr rfl fun b _ => hrow b j
    _ = _ := by simp [mul_comm]

end Matrix

section Covers

variable {n d r : ℕ}

/-- Definition 2.3 of arXiv:2110.03600. The union over any `n-r+1` guests is
a KKM cover. The number of pieces is `d + 1`. -/
structure IsWeakKKMCover (r : ℕ) (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) :
    Prop where
  isClosed : ∀ i j, IsClosed (A i j)
  cover : ∀ S : Finset (Fin n), S.card = n - r + 1 → IsKKMCover (fun j => ⋃ i ∈ S, A i j)

private theorem card_ge_iff_meets (hrn : r ≤ n) (p : Fin n → Prop) [DecidablePred p] :
    r ≤ (Finset.univ.filter p).card ↔
      ∀ S : Finset (Fin n), S.card = n - r + 1 → ∃ i ∈ S, p i := by
  let U := Finset.univ.filter p
  have hc : Uᶜ.card + U.card = n := (Finset.card_compl_add_card U).trans (Fintype.card_fin _)
  change r ≤ U.card ↔ _
  constructor
  · intro h S hS
    by_contra! hbad
    have hsub : S ⊆ Uᶜ := fun i hi => Finset.mem_compl.mpr fun hU =>
      hbad i hi (Finset.mem_filter.mp hU).2
    have := Finset.card_le_card hsub
    omega
  · intro h
    by_contra! hbad
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show n - r + 1 ≤ Uᶜ.card by omega)
    obtain ⟨i, hi, hp⟩ := h S hcard
    exact (Finset.mem_compl.mp (hS hi)) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)

/-- The weak covering condition in Definition 2.3 of arXiv:2110.03600 means
that at least `r` guests prefer some piece of positive length at every partition. -/
theorem isWeakKKMCover_iff (hrn : r ≤ n)
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) :
    IsWeakKKMCover r A ↔ (∀ i j, IsClosed (A i j)) ∧
      ∀ x ∈ stdSimplex ℝ (Fin (d + 1)),
        r ≤ (Finset.univ.filter fun i => ∃ j, x ∈ A i j ∧ 0 < x j).card := by
  constructor
  · intro h
    refine ⟨h.isClosed, fun x hx => (card_ge_iff_meets hrn _).mpr ?_⟩
    intro S hS
    obtain ⟨j, hj, hp⟩ := (h.cover S hS).exists_pos hx
    obtain ⟨i, hi, hij⟩ := mem_iUnion₂.mp hj
    exact ⟨i, hi, j, hij, hp⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun S hS => (isKKMCover_iff _).mpr ⟨fun j =>
      isClosed_biUnion_finset fun i _ => hc i j, fun x hx => ?_⟩⟩
    obtain ⟨i, hi, j, hij, hp⟩ := (card_ge_iff_meets hrn _).mp (h x hx) S hS
    exact ⟨j, mem_iUnion₂.mpr ⟨i, hi, hij⟩, hp⟩

/-- A continuous positive threshold below at least `r` of the given functions.
It is the minimum over all `n-r+1` element sets of the maximum on that set. -/
private theorem exists_guest_threshold {X : Type*} [TopologicalSpace X] {P : Set X}
    (hr : 0 < r) (hrn : r ≤ n) (f : Fin n → X → ℝ) (hf : ∀ i, ContinuousOn (f i) P)
    (hpos : ∀ x ∈ P, ∀ S : Finset (Fin n), S.card = n - r + 1 → ∃ i ∈ S, 0 < f i x) :
    ∃ b : X → ℝ, ContinuousOn b P ∧ (∀ x ∈ P, 0 < b x) ∧
      ∀ x ∈ P, ∀ S : Finset (Fin n), S.card = n - r + 1 → ∃ i ∈ S, b x ≤ f i x := by
  let B := {S : Finset (Fin n) // S.card = n - r + 1}
  have hne (S : B) : S.val.Nonempty := Finset.card_pos.mp (S.property.symm ▸ Nat.succ_pos _)
  have : Nonempty B := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (show n - r + 1 ≤ (Finset.univ : Finset (Fin n)).card by
        rw [Finset.card_univ, Fintype.card_fin]
        omega)
    exact ⟨S, hS⟩
  let g : B → X → ℝ := fun S => S.val.sup' (hne S) f
  let b := Finset.univ.inf' Finset.univ_nonempty g
  refine ⟨b, ContinuousOn.finset_inf' Finset.univ_nonempty fun S _ =>
    ContinuousOn.finset_sup' (hne S) fun i _ => hf i, fun x hx => ?_, fun x _ S hS => ?_⟩
  · unfold b
    rw [Finset.inf'_apply, Finset.lt_inf'_iff]
    intro S _
    unfold g
    rw [Finset.sup'_apply, Finset.lt_sup'_iff]
    exact hpos x hx S.val S.property
  · let T : B := ⟨S, hS⟩
    have h : b x ≤ g T x := Finset.inf'_le g (Finset.mem_univ T) x
    unfold g at h
    rw [Finset.sup'_apply] at h
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (hne T) (fun i => f i x)
    exact ⟨i, hi, h.trans_eq he⟩

/-- Continuous weights form the approximation used for Theorem 1.3 of
arXiv:2110.03600. The weak covering assumption concerns positive weights
on pieces of positive length. The resulting partition works for every
allowed set of absences. -/
theorem weighted_matching_after_deletions (hkr : d + 1 ≤ r) (hrn : r ≤ n)
    (w : Fin n → Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ)
    (hcont : ∀ i j, ContinuousOn (w i j) (stdSimplex ℝ (Fin (d + 1))))
    (hw : ∀ i j x, x ∈ stdSimplex ℝ (Fin (d + 1)) → 0 ≤ w i j x)
    (hadm : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - r + 1 →
      ∃ i ∈ S, ∃ j, 0 < w i j x ∧ 0 < x j) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ C : Finset (Fin n),
      C.card ≤ ⌈((r : ℝ) - (d + 1 : ℕ)) / (d + 1 : ℕ)⌉₊ →
        ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, π j ∉ C ∧ 0 < w (π j) j x := by
  let P := stdSimplex ℝ (Fin (d + 1))
  let a (i j) (x : Fin (d + 1) → ℝ) := w i j x * x j
  let f (i) (x : Fin (d + 1) → ℝ) := ∑ j, a i j x
  have ha (i j x) (hx : x ∈ P) : 0 ≤ a i j x := mul_nonneg (hw i j x hx) (hx.1 j)
  have hca (i j) : ContinuousOn (a i j) P :=
    (hcont i j).mul (continuous_apply j).continuousOn
  have hcf (i) : ContinuousOn (f i) P :=
    continuousOn_finsetSum _ fun j _ => hca i j
  have hr : 0 < r := (Nat.succ_pos d).trans_le hkr
  have hpos (x) (hx : x ∈ P) (S : Finset (Fin n)) (hS : S.card = n - r + 1) :
      ∃ i ∈ S, 0 < f i x := by
    obtain ⟨i, hi, j, hwj, hxj⟩ := hadm x hx S hS
    exact ⟨i, hi, Finset.sum_pos' (fun b _ => ha i b x hx)
      ⟨j, Finset.mem_univ j, mul_pos hwj hxj⟩⟩
  obtain ⟨b, hb, hbpos, hbfull⟩ := exists_guest_threshold hr hrn f hcf hpos
  let den (i x) := max (f i x) (b x)
  have hd (i x) (hx : x ∈ P) : 0 < den i x := (hbpos x hx).trans_le (le_max_right _ _)
  let q (j i x) := a i j x / den i x
  have hq (j i x) (hx : x ∈ P) : 0 ≤ q j i x := div_nonneg (ha i j x hx) (hd i x hx).le
  have hcq (j i) : ContinuousOn (q j i) P :=
    (hca i j).div ((hcf i).sup hb) (fun x hx => (hd i x hx).ne')
  have hcol (x) (hx : x ∈ P) (i) : ∑ j, q j i x ≤ 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ (le_max_left (f i x) (b x)) (hd i x hx).le
  have hfull (x) (hx : x ∈ P) :
      r ≤ (Finset.univ.filter fun i => ∑ j, q j i x = 1).card := by
    apply (card_ge_iff_meets hrn _).mpr
    intro S hS
    obtain ⟨i, hi, hbi⟩ := hbfull x hx S hS
    refine ⟨i, hi, ?_⟩
    unfold q
    rw [← Finset.sum_div]
    change f i x / max (f i x) (b x) = 1
    rw [max_eq_left hbi, div_self ((hbpos x hx).trans_le hbi).ne']
  let u (j x) := ∑ i, q j i x
  let z (x) := ∑ j, u j x
  have hu (j x) (hx : x ∈ P) : 0 ≤ u j x := Finset.sum_nonneg fun i _ => hq j i x hx
  have hcu (j) : ContinuousOn (u j) P := continuousOn_finsetSum _ fun i _ => hcq j i
  have hcz : ContinuousOn z P := continuousOn_finsetSum _ fun j _ => hcu j
  have hz (x) (hx : x ∈ P) : 0 < z x := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hr.trans_le (hfull x hx))
    unfold z u
    rw [Finset.sum_comm]
    exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun j _ => hq j a x hx)
      ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2.symm ▸ one_pos⟩
  let g (x j) := u j x / z x
  have hcg : ContinuousOn g P := continuousOn_pi.mpr fun j =>
    (hcu j).div hcz fun x hx => (hz x hx).ne'
  have hg : MapsTo g P P := by
    intro x hx
    refine ⟨fun j => div_nonneg (hu j x hx) (hz x hx).le, ?_⟩
    unfold g
    rw [← Finset.sum_div]
    exact div_self (hz x hx).ne'
  have hface (x) (_hx : x ∈ P) (j) (hj : x j = 0) : g x j = 0 := by
    simp [g, u, q, a, hj]
  obtain ⟨x, hx, hbar⟩ := simplex_surjective hcg hg hface barycenter_mem
  have hrow (j l) : ∑ i, q j i x = ∑ i, q l i x :=
    (div_left_inj₀ (hz x hx).ne').mp ((congrFun hbar j).trans (congrFun hbar l).symm)
  refine ⟨x, hx, fun C hC => ?_⟩
  obtain ⟨π, hπ⟩ := matching_after_deletions (Nat.succ_pos d) hkr
    (fun j i => q j i x) (fun j i => hq j i x hx) hrow (hcol x hx) (hfull x hx) C hC
  refine ⟨π, fun j => ⟨(hπ j).1, ?_⟩⟩
  have hp := (div_pos_iff_of_pos_right (hd (π j) x hx)).mp (hπ j).2
  exact pos_of_mul_pos_left hp (hx.1 j)

/-- The weak KKM theorem with guest deletion (arXiv:2110.03600, Theorem 1.3).
The point `x` is independent of the set `C` of absent guests. The injection
`π` assigns piece `j` to a guest outside `C` who prefers that piece at `x`. -/
theorem weak_kkm_after_deletions (hkr : d + 1 ≤ r) (hrn : r ≤ n)
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hA : IsWeakKKMCover r A) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ C : Finset (Fin n),
      C.card ≤ ⌈((r : ℝ) - (d + 1 : ℕ)) / (d + 1 : ℕ)⌉₊ →
        ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, π j ∉ C ∧ x ∈ A (π j) j := by
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (m : ℕ) : ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ C : Finset (Fin n),
      C.card ≤ ⌈((r : ℝ) - (d + 1 : ℕ)) / (d + 1 : ℕ)⌉₊ →
        ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, π j ∉ C ∧ 0 < preferenceWeight (A (π j) j) (δ m) x := by
    apply weighted_matching_after_deletions hkr hrn (fun i j => preferenceWeight (A i j) (δ m))
    · exact fun i j => (continuous_preferenceWeight _ _).continuousOn
    · exact fun i j x _ => preferenceWeight_nonneg _ _ x
    · intro x hx S hS
      obtain ⟨j, hj, hp⟩ := (hA.cover S hS).exists_pos hx
      obtain ⟨i, hi, hij⟩ := mem_iUnion₂.mp hj
      exact ⟨i, hi, j, preferenceWeight_pos_of_mem (by unfold δ; positivity) hij, hp⟩
  choose x hx hmatch using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (isCompact_stdSimplex ℝ (Fin (d + 1))).tendsto_subseq hx
  refine ⟨p, hp, fun C hC => ?_⟩
  have hfre : ∃ᶠ m in atTop, ∃ π : Fin (d + 1) ↪ Fin n, ∀ j,
      π j ∉ C ∧ 0 < preferenceWeight (A (π j) j) (δ (φ m)) (x (φ m)) :=
    Frequently.of_forall fun m => hmatch (φ m) C hC
  obtain ⟨π, hπ⟩ := Filter.frequently_exists.mp hfre
  refine ⟨π, fun j => ?_⟩
  obtain ⟨m, hm⟩ := hπ.exists
  refine ⟨(hm j).1, ?_⟩
  have hne : (A (π j) j).Nonempty := (preferenceWeight_pos_iff.mp (hm j).2).1
  have hbound : ∃ᶠ m in atTop, infDist (x (φ m)) (A (π j) j) ≤ δ (φ m) :=
    hπ.mono (fun _ h => (preferenceWeight_pos_iff.mp (h j).2).2.le)
  have ht : Tendsto (fun m => infDist (x (φ m)) (A (π j) j)) atTop (𝓝 (infDist p (A (π j) j))) :=
    (continuous_infDist_pt _).continuousAt.tendsto.comp hlim
  have hle : infDist p (A (π j) j) ≤ 0 :=
    le_of_tendsto_of_tendsto_of_frequently ht (hδlim.comp hφ.tendsto_atTop) hbound
  exact ((hA.isClosed (π j) j).mem_iff_infDist_zero hne).mpr (le_antisymm hle infDist_nonneg)

/-- Theorem 4.1 of arXiv:2110.03600. For a `k`-weak KKM cover with `k = d + 1`,
choose a different guest for each piece so the corresponding sets intersect. -/
theorem weak_kkm (hkn : d + 1 ≤ n) (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hA : IsWeakKKMCover (d + 1) A) :
    ∃ π : Fin (d + 1) ↪ Fin n, (stdSimplex ℝ (Fin (d + 1)) ∩ ⋂ j, A (π j) j).Nonempty := by
  obtain ⟨x, hx, hmatch⟩ := weak_kkm_after_deletions le_rfl hkn A hA
  obtain ⟨π, hπ⟩ := hmatch ∅ (by simp)
  exact ⟨π, x, hx, mem_iInter.mpr fun j => (hπ j).2⟩

end Covers

section Cake

variable {n k d r : ℕ}

/-- Cumulative endpoints of a partition of the unit interval, from left to right. -/
def cakeCuts (x : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ j ∈ Finset.range i.val, if h : j < k then x ⟨j, h⟩ else 0

/-- The endpoints of the consecutive pieces corresponding to a point of the
simplex, as in arXiv:2110.03600, Section 2. Zero lengths give coincident cuts. -/
theorem cakeCuts_spec {x : Fin k → ℝ} (hx : x ∈ stdSimplex ℝ (Fin k)) :
    cakeCuts x 0 = 0 ∧ cakeCuts x (Fin.last k) = 1 ∧ Monotone (cakeCuts x) ∧
      ∀ j : Fin k, cakeCuts x j.succ - cakeCuts x j.castSucc = x j := by
  refine ⟨by simp [cakeCuts], ?_, ?_, fun j => ?_⟩
  · exact (Finset.sum_fin_eq_sum_range x).symm.trans hx.2
  · intro i j hij
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Fin.val_le_of_le hij))
      fun l _ _ => ?_
    split_ifs
    exacts [hx.1 _, le_rfl]
  · simp [cakeCuts, Finset.sum_range_succ, j.isLt]

/-- Theorem 1.3 of arXiv:2110.03600, with the cut positions on `[0,1]`.
Guest `i` prefers piece `j` if the vector of lengths belongs to `A i j`.
At each partition, any `n-r+1` guests include one who prefers a piece
of positive length. The chosen partition precedes the choice of absentees. -/
theorem fair_partition_after_deletions (hkr : d + 1 ≤ r) (hrn : r ≤ n)
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hh : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - r + 1 →
      ∃ i ∈ S, ∃ j, x ∈ A i j ∧ 0 < x j) :
    ∃ u : Fin (d + 2) → ℝ, u 0 = 0 ∧ u (Fin.last (d + 1)) = 1 ∧ Monotone u ∧
      ∀ C : Finset (Fin n), C.card ≤ ⌈((r : ℝ) - (d + 1 : ℕ)) / (d + 1 : ℕ)⌉₊ →
        ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, π j ∉ C ∧
          (fun i : Fin (d + 1) => u i.succ - u i.castSucc) ∈ A (π j) j := by
  have hA : IsWeakKKMCover r A :=
    (isWeakKKMCover_iff hrn A).mpr ⟨hc, fun x hx => (card_ge_iff_meets hrn _).mpr (hh x hx)⟩
  obtain ⟨x, hx, hm⟩ := weak_kkm_after_deletions hkr hrn A hA
  obtain ⟨hz, hone, hmono, hlen⟩ := cakeCuts_spec hx
  refine ⟨cakeCuts x, hz, hone, hmono, ?_⟩
  rw [funext hlen]
  exact hm

end Cake

end TopComb.FairDivision
