module

public import TopComb.ColoredTverberg.Core
public import TopComb.Necklace.ColoredReduction
public import TopComb.Necklace.JoinModel

/-!
# Colored necklace splitting for a prime number of classes

The special case of Theorem 4.1 of arXiv:1806.02484 singled out by Lemma 4.4, for every prime
`r`. Restricting a point of the deleted product of the BMZ rainbow complex to the vertices off one
color block and normalizing gives an equivariant map to the rainbow deleted join of the necklace
coloring. An equivariant map from that join to `W_r^{⊕m}` without zeros would therefore contradict
the optimal colored Tverberg obstruction `TopComb.not_exists_srMap_bmz`. The deleted-join test map
of the necklace is such a map; its zeros are colored splittings.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Necklace

variable {r : ℕ}

/-- The rainbow deleted join of a coloring: points of the deleted join whose components have
supports on which the coloring is injective. -/
def rainbowJoin (r : ℕ) {N : ℕ} {κ : Type*} (C : Fin (N + 1) → κ) :
    Set (Fin r → Fin (N + 1) → ℝ) :=
  {z | z ∈ J r N ∧ ∀ i, Set.InjOn C (supp (z i) : Set (Fin (N + 1)))}

theorem rainbowJoin_subset_J {N : ℕ} {κ : Type*} (C : Fin (N + 1) → κ) :
    rainbowJoin r C ⊆ J r N := fun _ hz ↦ hz.1

/-! ### From the deleted product to the deleted join -/

section Bridge

variable {n N : ℕ}

/-- Components of a deleted-product point with pairwise disjoint supports put mass at most one on
each vertex. -/
theorem sum_apply_le_one {y : Fin r → Fin (N + 1) → ℝ} (hs : ∀ i, y i ∈ Simplex N)
    (hd : ∀ i j, i ≠ j → Disjoint (supp (y i)) (supp (y j))) (v : Fin (N + 1)) :
    ∑ i, y i v ≤ 1 := by
  by_cases h : ∃ i, y i v ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact Simplex_le_one (hs i) v
    · intro j _ hji
      by_contra hj
      exact Finset.disjoint_left.mp (hd i j (Ne.symm hji)) (mem_supp.mpr hi) (mem_supp.mpr hj)
    · simp
  · push Not at h
    simp [h]

/-- The mass of a deleted-product point on the image of `e`. -/
def bridgeMass (e : Fin (n + 1) → Fin (N + 1)) (y : Fin r → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i, ∑ w, y i (e w)

/-- Restriction of a deleted-product point to the image of `e`, normalized to total mass one. -/
def bridge (e : Fin (n + 1) → Fin (N + 1)) (y : Fin r → Fin (N + 1) → ℝ) :
    Fin r → Fin (n + 1) → ℝ :=
  fun i w ↦ y i (e w) / bridgeMass e y

/-- If `e` misses at most `r − 1` vertices, a deleted-product point has mass at least one on the
image of `e`. -/
theorem one_le_bridgeMass {e : Fin (n + 1) → Fin (N + 1)} (he : Function.Injective e)
    (hN : N ≤ n + (r - 1)) (hr : 1 ≤ r) {y : Fin r → Fin (N + 1) → ℝ}
    (hs : ∀ i, y i ∈ Simplex N) (hd : ∀ i j, i ≠ j → Disjoint (supp (y i)) (supp (y j))) :
    1 ≤ bridgeMass e y := by
  classical
  have htot : ∑ i, ∑ v, y i v = r := by simp [(hs _).2]
  have hsplit (i : Fin r) :
      ∑ v, y i v = ∑ w, y i (e w) + ∑ v ∈ (Finset.univ.image e)ᶜ, y i v := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.image e),
      Finset.sum_image (fun a _ b _ h ↦ he h)]
  have hrest : ∑ i, ∑ v ∈ (Finset.univ.image e)ᶜ, y i v ≤ ((N - n : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ v ∈ (Finset.univ.image e)ᶜ, ∑ i, y i v ≤ ∑ v ∈ (Finset.univ.image e)ᶜ, (1 : ℝ) :=
          Finset.sum_le_sum (fun v _ ↦ sum_apply_le_one hs hd v)
      _ = (((Finset.univ.image e)ᶜ).card : ℝ) := by simp
      _ = ((N - n : ℕ) : ℝ) := by
          rw [Finset.card_compl, Finset.card_image_of_injective _ he]
          simp
  have hmass : bridgeMass e y = r - ∑ i, ∑ v ∈ (Finset.univ.image e)ᶜ, y i v := by
    rw [← htot, bridgeMass, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ (hsplit i).symm)
  have hcast : ((N - n : ℕ) : ℝ) + 1 ≤ r := by
    have : N - n + 1 ≤ r := by omega
    exact_mod_cast this
  rw [hmass]
  linarith

theorem bridgeMass_tupAct (e : Fin (n + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin r))
    (y : Fin r → Fin (N + 1) → ℝ) : bridgeMass e (tupAct π y) = bridgeMass e y := by
  unfold bridgeMass
  exact Equiv.sum_comp π.symm (fun i ↦ ∑ w, y i (e w))

/-- The bridge commutes with the action of the symmetric group. -/
theorem bridge_tupAct (e : Fin (n + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin r))
    (y : Fin r → Fin (N + 1) → ℝ) : bridge e (tupAct π y) = tupAct π (bridge e y) := by
  funext i w
  simp only [bridge, bridgeMass_tupAct, tupAct_apply]

variable {κ κ' : Type*} {C : Fin (n + 1) → κ} {D : Fin (N + 1) → κ'}
  {e : Fin (n + 1) → Fin (N + 1)} {dd : Fin r → ℕ}

/-- The bridge maps the rainbow deleted product of `D` into the rainbow deleted join of `C`, if
`e` misses at most `r − 1` vertices and maps color classes of `C` into color classes of `D`. -/
theorem mapsTo_bridge (he : Function.Injective e) (hN : N ≤ n + (r - 1)) (hr : 1 ≤ r)
    (hC : ∀ v w, C v = C w → D (e v) = D (e w)) :
    Set.MapsTo (bridge e) (PiK (Cx.rainbow D) dd) (rainbowJoin r C) := by
  intro y hy
  have hs := hy.1.1
  have hd := hy.1.2.1
  have hM := one_le_bridgeMass he hN hr hs hd
  have hM0 : bridgeMass e y ≠ 0 := by linarith
  have hsupp (i : Fin r) (w : Fin (n + 1)) (hw : bridge e y i w ≠ 0) : y i (e w) ≠ 0 := by
    intro h
    exact hw (by simp [bridge, h])
  refine ⟨⟨fun i w ↦ div_nonneg ((hs i).1 _) (by linarith), ?_, ?_⟩, ?_⟩
  · simp only [bridge, ← Finset.sum_div]
    exact div_self hM0
  · intro i j hij
    refine Finset.disjoint_left.mpr fun w hwi hwj ↦ ?_
    exact Finset.disjoint_left.mp (hd i j hij) (mem_supp.mpr (hsupp i w (mem_supp.mp hwi)))
      (mem_supp.mpr (hsupp j w (mem_supp.mp hwj)))
  · intro i v hv w hw hvw
    have hinj := (hy.2 i).2
    apply he
    exact hinj (by simpa using mem_supp.mpr (hsupp i v (mem_supp.mp hv)))
      (by simpa using mem_supp.mpr (hsupp i w (mem_supp.mp hw))) (hC v w hvw)

theorem continuousOn_bridge (he : Function.Injective e) (hN : N ≤ n + (r - 1)) (hr : 1 ≤ r) :
    ContinuousOn (bridge (r := r) e) (PiK (Cx.rainbow D) dd) := by
  have hmass : Continuous (bridgeMass (r := r) e) := by
    unfold bridgeMass
    fun_prop
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro w
  refine ContinuousOn.div (by fun_prop) hmass.continuousOn (fun y hy ↦ ?_)
  have := one_le_bridgeMass he hN hr hy.1.1 hy.1.2.1
  linarith

end Bridge

/-! ### The equivariant obstruction on the rainbow deleted join -/

/-- Every symmetric-group equivariant map from the rainbow deleted join of `C` to `W_r^{⊕m}` has a
zero, for prime `r`, if an injection `e` maps the color classes of `C` into those of the BMZ
coloring. The bridge turns a map without zeros into one forbidden by
`TopComb.not_exists_srMap_bmz`. -/
theorem exists_zero_of_isSrMap_rainbowJoin (hr : r.Prime) {m : ℕ} (hm : 1 ≤ m) {κ : Type*}
    (C : Fin ((r - 1) * m + 1) → κ) (e : Fin ((r - 1) * m + 1) → Fin ((r - 1) * (m + 1) + 1))
    (he : Function.Injective e) (hC : ∀ v w, C v = C w → bmzCol r m (e v) = bmzCol r m (e w))
    (g : (Fin r → Fin ((r - 1) * m + 1) → ℝ) → Fin r → Fin m → ℝ)
    (hg : IsSrMap tupAct tupAct (rainbowJoin r C) (W r m) g) :
    ∃ z ∈ rainbowJoin r C, g z = 0 := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hN : (r - 1) * (m + 1) ≤ (r - 1) * m + (r - 1) := by rw [Nat.mul_succ]
  have hmaps : Set.MapsTo (bridge e)
      (PiK (bmzCx r m) (fun _ : Fin r ↦ (r - 1) * (m + 1))) (rainbowJoin r C) :=
    mapsTo_bridge he hN hr1 hC
  by_contra h
  push Not at h
  apply not_exists_srMap_bmz hr hm
  apply exists_srMap_SW_iff.mpr
  refine ⟨fun y ↦ g (bridge e y), hg.1.comp (continuousOn_bridge he hN hr1) hmaps,
    fun y hy ↦ ⟨hg.2.1 (hmaps hy), h _ (hmaps hy)⟩, fun π y hy ↦ ?_⟩
  simp only
  rw [bridge_tupAct, hg.2.2 π _ (hmaps hy)]

/-- A coloring with `m` classes of size `r − 1` and one singleton class maps injectively into
the BMZ coloring with `m + 1` blocks, missing one block: the `k`th vertex of a class goes to the
`k`th vertex of the corresponding block. -/
theorem exists_bmz_embedding {m : ℕ} (C : Fin ((r - 1) * m + 1) → Fin (m + 1))
    (hC : ∀ a, a ≠ Fin.last m → (univ.filter fun v ↦ C v = a).card = r - 1)
    (hlast : (univ.filter fun v ↦ C v = Fin.last m).card = 1) :
    ∃ e : Fin ((r - 1) * m + 1) → Fin ((r - 1) * (m + 1) + 1), Function.Injective e ∧
      ∀ v w, C v = C w → bmzCol r m (e v) = bmzCol r m (e w) := by
  classical
  let rk : Fin ((r - 1) * m + 1) → ℕ := fun v ↦ (univ.filter fun w ↦ w < v ∧ C w = C v).card
  have hrk_lt (v) (hv : C v ≠ Fin.last m) : rk v < r - 1 := by
    rw [← hC (C v) hv]
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (fun w hw ↦ ?_)).mpr ⟨v, by simp, by simp⟩
    simp only [mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  have hrk_mono (v w) (hvw : C v = C w) (hlt : v < w) : rk v < rk w := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (fun u hu ↦ ?_)).mpr ⟨v, by simp [hlt, hvw], by simp⟩
    simp only [mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.1.trans hlt, hu.2.trans hvw⟩
  let e : Fin ((r - 1) * m + 1) → Fin ((r - 1) * (m + 1) + 1) := fun v ↦
    if h : C v = Fin.last m then Fin.last _ else bmzVertex r m (C v) ⟨rk v, hrk_lt v h⟩
  refine ⟨e, fun v w hvw ↦ ?_, fun v w hvw ↦ ?_⟩
  · by_cases hv : C v = Fin.last m <;> by_cases hw : C w = Fin.last m
    · exact Finset.card_le_one.mp hlast.le v (by simp [hv]) w (by simp [hw])
    · simp only [e, hv, hw, dite_true, dite_false] at hvw
      exact absurd hvw.symm (bmzVertex_lt_last r m _ _).ne
    · simp only [e, hv, hw, dite_true, dite_false] at hvw
      exact absurd hvw (bmzVertex_lt_last r m _ _).ne
    · simp only [e, hv, hw, dite_false] at hvw
      have hc : C v = C w := by
        have := congrArg (bmzCol r m) hvw
        simp only [bmzCol_bmzVertex] at this
        exact Fin.castSucc_injective _ this
      have hk : rk v = rk w := by
        have := congrArg Fin.val hvw
        simp only [bmzVertex_val, hc] at this
        omega
      rcases lt_trichotomy v w with h | h | h
      · exact absurd hk (hrk_mono v w hc h).ne
      · exact h
      · exact absurd hk (hrk_mono w v hc.symm h).ne'
  · by_cases hv : C v = Fin.last m
    · have hw : C w = Fin.last m := hvw ▸ hv
      simp [e, hv, hw]
    · have hw : C w ≠ Fin.last m := hvw ▸ hv
      simp [e, hw, hvw]

/-! ### The necklace -/

/-- The test-map coordinates are the class increments for every labeling that gives each
interval of positive length its active join component. -/
theorem classIncr_eq_joinTestMap {n m : ℕ} {z : Fin r → Fin (n + 1) → ℝ}
    (f : Fin m → ℝ → ℝ) (T : Fin (n + 1) → Fin r) (hT : ∀ i v, z i v ≠ 0 → T v = i)
    (k : Fin m) (i : Fin r) :
    classIncr (f k) (joinCuts z) T i = joinTestMap f z i k := by
  classical
  rw [classIncr, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have hcoord : z i v = if T v = i then joinWeights z v else 0 := by
    split_ifs with h
    · symm
      apply Finset.sum_eq_single i
      · intro j _ hji
        by_contra hj
        exact hji ((hT j v hj).symm.trans h)
      · simp
    · by_contra hi
      exact h (hT i v hi)
  rw [hcoord]
  split_ifs with h
  · rw [← joinCuts_succ]
  · simp

/-- A colored necklace splitting exists for prime `r` whenever an injection maps the color
classes into the blocks of the BMZ coloring with `m + 1` blocks. -/
theorem hasColoredSplitting_of_embedding (hr : r.Prime) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) {κ : Type*} [DecidableEq κ]
    (C : Fin ((r - 1) * m + 1) → κ) (hCr : ∀ v, (univ.filter fun w ↦ C w = C v).card ≤ r)
    (e : Fin ((r - 1) * m + 1) → Fin ((r - 1) * (m + 1) + 1)) (he : Function.Injective e)
    (hC : ∀ v w, C v = C w → bmzCol r m (e v) = bmzCol r m (e w)) :
    HasColoredSplitting r f C := by
  classical
  have hr1 : 1 ≤ r := hr.one_lt.le
  cases m with
  | zero =>
    refine ⟨![0, 1], ?_, fun _ ↦ ⟨0, hr1⟩, fun v w _ _ ↦ ?_, fun k ↦ k.elim0⟩
    · refine ⟨?_, rfl, rfl⟩
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      norm_num
    · apply Fin.ext
      have := v.isLt
      have := w.isLt
      simp only [Nat.mul_zero, Nat.zero_add] at *
      omega
  | succ d =>
    obtain ⟨z, hz, hzero⟩ := exists_zero_of_isSrMap_rainbowJoin hr (Nat.succ_pos d) C e he hC
      (fun z ↦ pr (joinTestMap f z))
      ⟨continuous_pr.comp_continuousOn ((continuousOn_joinTestMap hf).mono
        (rainbowJoin_subset_J C)), fun z _ ↦ pr_mem_W _, fun π z _ ↦ by
          change pr (joinTestMap f (tupAct π z)) = tupAct π (pr (joinTestMap f z))
          rw [joinTestMap_tupAct, pr_tupAct]⟩
    obtain ⟨T, hT, hinj⟩ := exists_classInjective_extension C hCr {v | ∃ i, z i v ≠ 0}
      (joinLabel hr1 z) (by
        rintro v ⟨i, hi⟩ w ⟨j, hj⟩ hvw hl
        rw [joinLabel_eq_of_ne hr1 hz.1 hi, joinLabel_eq_of_ne hr1 hz.1 hj] at hl
        subst hl
        exact hz.2 i (by simpa using mem_supp.mpr hi) (by simpa using mem_supp.mpr hj) hvw)
    have hTz (i : Fin r) (v) (hv : z i v ≠ 0) : T v = i := by
      rw [hT v ⟨i, hv⟩, joinLabel_eq_of_ne hr1 hz.1 hv]
    refine ⟨joinCuts z, joinCuts_isCutSeq hz.1, T, hinj, fun k i i' ↦ ?_⟩
    rw [classIncr_eq_joinTestMap f T hTz, classIncr_eq_joinTestMap f T hTz]
    exact congrFun (pr_eq_zero_iff.mp hzero i i') k

/-- The special case of Theorem 4.1 of arXiv:1806.02484 singled out by Lemma 4.4: colored
necklace splitting for `m + 1` color classes, the last a singleton and the others of size
`r − 1`, for every prime `r`. -/
theorem stdColoredSplits (hr : r.Prime) : StdColoredSplits r := by
  classical
  intro m f hf C hC hlast
  obtain ⟨e, he, heC⟩ := exists_bmz_embedding C hC hlast
  refine hasColoredSplitting_of_embedding hr f hf C (fun v ↦ ?_) e he heC
  by_cases hv : C v = Fin.last m
  · rw [hv, hlast]
    exact hr.one_lt.le
  · rw [hC _ hv]
    omega

/-- The BMZ coloring with `d + 1` blocks has blocks of size `r − 1` and one singleton. -/
theorem card_bmzCol_fiber_eq (hr : 2 ≤ r) {d : ℕ} (a : Fin (d + 2)) (ha : a ≠ Fin.last (d + 1)) :
    (univ.filter fun v ↦ bmzCol r d v = a).card = r - 1 := by
  obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
  exact card_bmzCol_fiber hr c

theorem card_bmzCol_fiber_last (hr : 2 ≤ r) (d : ℕ) :
    (univ.filter fun v ↦ bmzCol r d v = Fin.last (d + 1)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Fin.last _, ?_⟩
  ext v
  simp [bmzCol_eq_last_iff hr]

/-- The equivariant form of Lemma 4.3 of arXiv:1806.02484 for the symmetric group: every
`𝔖_r`-map from the rainbow deleted join of the necklace coloring with `m = d + 1` blocks of size
`r − 1` and one singleton to `W_r^{⊕m}` has a zero, for prime `r`. -/
theorem exists_zero_of_isSrMap_bmzJoin (hr : r.Prime) (d : ℕ)
    (g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ)
    (hg : IsSrMap tupAct tupAct (rainbowJoin r (bmzCol r d)) (W r (d + 1)) g) :
    ∃ z ∈ rainbowJoin r (bmzCol r d), g z = 0 := by
  obtain ⟨e, he, heC⟩ := exists_bmz_embedding (bmzCol r d)
    (card_bmzCol_fiber_eq hr.two_le) (card_bmzCol_fiber_last hr.two_le d)
  exact exists_zero_of_isSrMap_rainbowJoin hr (Nat.succ_pos d) _ e he heC g hg

/-- Theorem 4.1 of arXiv:1806.02484: colored necklace splitting for every prime number `r` of
classes and all color classes of size at most `r − 1`. -/
theorem coloredSplits (hr : r.Prime) : ColoredSplits r :=
  coloredSplits_of_std hr.two_le (stdColoredSplits hr)

end TopComb.Necklace
