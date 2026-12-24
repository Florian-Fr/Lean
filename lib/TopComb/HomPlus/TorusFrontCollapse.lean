module

public import TopComb.HomPlus.TorusFrontWidth
public import TopComb.Morse.CollapseRealization

/-!
# Grinding: the collapse of the complex of torus fronts onto the thin flips

* `nwExtreme`, `seExtreme`: the extreme corners of a front, the vertices on the two millstones. They
  are sharp corners (`isNW_of_mem_nwExtreme`, `isSE_of_mem_seExtreme`).
* `Flip.raise`, `Flip.core`: the flips that arise from `F` if all northwestern extreme corners are
  added to the corners of `F` or removed from them. For a flip of width greater than `√2` this does
  not change the width (`Flip.span_raise`, `Flip.span_core`).
* `thinComplex m n g`: the subcomplex of the thin flips.
* `cellCollapsesTo_thinComplex`: **the complex of torus fronts collapses onto the subcomplex of the
  thin flips**, for all `m, n ≥ 1` and all `g`.
* `exists_homotopyEquiv_thinComplex`: the inclusion of the subcomplex is a homotopy equivalence.

The collapse removes the intervals from `core F` to `raise F`, in the order of decreasing width. For
`m + n ≤ m g` all flips in the complex are thin (`isThin_of_mem_frontComplex`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.3,
  pp. 362–364, and Theorem 20.19, p. 365.
-/

@[expose] public section

open Finset
open scoped ContinuousMap

namespace TopComb.TorusFront

variable {m n g : ℕ} [NeZero (m + n)]

/-! ### Extreme corners -/

section Extreme

variable {S : Finset (ZMod (m + n))} {b : ℤ → ℤ}

/-- **The northwestern extreme corners** of a front: the vertices on the northwestern millstone. -/
noncomputable def nwExtreme (S : Finset (ZMod (m + n))) : Finset (ZMod (m + n)) :=
  classes fun i => level m n (height S) i = top m n (height S)

/-- **The southeastern extreme corners** of a front: the vertices on the southeastern
millstone. -/
noncomputable def seExtreme (S : Finset (ZMod (m + n))) : Finset (ZMod (m + n)) :=
  classes fun i => level m n (height S) i = bot m n (height S)

theorem IsHeight.mem_nwExtreme (h : IsHeight S b) (hS : #S = m) (i : ℤ) :
    (i : ZMod (m + n)) ∈ nwExtreme S ↔ level m n b i = top m n b := by
  have h₁ : b = fun i => height S i + (b 0 - height S 0) :=
    funext ((isHeight_height S).eq_add h)
  rw [nwExtreme, intCast_mem_classes fun i => by
    rw [level_add_period ((isHeight_height S).add_period' hS i)], h₁, top_add_const,
    level_add_const, add_left_inj]

theorem IsHeight.mem_seExtreme (h : IsHeight S b) (hS : #S = m) (i : ℤ) :
    (i : ZMod (m + n)) ∈ seExtreme S ↔ level m n b i = bot m n b := by
  have h₁ : b = fun i => height S i + (b 0 - height S 0) :=
    funext ((isHeight_height S).eq_add h)
  rw [seExtreme, intCast_mem_classes fun i => by
    rw [level_add_period ((isHeight_height S).add_period' hS i)], h₁, bot_add_const,
    level_add_const, add_left_inj]

theorem nwExtreme_nonempty (S : Finset (ZMod (m + n))) (hS : #S = m) : (nwExtreme S).Nonempty := by
  obtain ⟨i, hi⟩ := exists_level_eq_top m n (height S)
  exact ⟨_, ((isHeight_height S).mem_nwExtreme hS i).2 hi⟩

theorem seExtreme_nonempty (S : Finset (ZMod (m + n))) (hS : #S = m) : (seExtreme S).Nonempty := by
  obtain ⟨i, hi⟩ := exists_level_eq_bot m n (height S)
  exact ⟨_, ((isHeight_height S).mem_seExtreme hS i).2 hi⟩

/-- Northwestern extreme corners are northwestern sharp corners. -/
theorem isNW_of_mem_nwExtreme (hm : 0 < m) (hn : 0 < n) (hS : #S = m) {z : ZMod (m + n)}
    (hz : z ∈ nwExtreme S) : IsNW S z := by
  obtain ⟨i, rfl⟩ := exists_int z
  have h := isHeight_height S
  rw [h.mem_nwExtreme hS] at hz
  have h₁ := level_le_top (h.add_period' hS) (i - 1)
  have h₂ := level_le_top (h.add_period' hS) (i + 1)
  have h₃ := h.level_succ (i - 1)
  rw [h.level_succ] at h₂
  rw [sub_add_cancel] at h₃
  constructor
  · by_contra h'
    rw [ite_eq_right (by simpa using h')] at h₃
    omega
  · intro h'
    rw [ite_eq_left h'] at h₂
    omega

/-- Southeastern extreme corners are southeastern sharp corners. -/
theorem isSE_of_mem_seExtreme (hm : 0 < m) (hn : 0 < n) (hS : #S = m) {z : ZMod (m + n)}
    (hz : z ∈ seExtreme S) : IsSE S z := by
  obtain ⟨i, rfl⟩ := exists_int z
  have h := isHeight_height S
  rw [h.mem_seExtreme hS] at hz
  have h₁ := bot_le_level (h.add_period' hS) (i - 1)
  have h₂ := bot_le_level (h.add_period' hS) (i + 1)
  have h₃ := h.level_succ (i - 1)
  rw [h.level_succ] at h₂
  rw [sub_add_cancel] at h₃
  constructor
  · intro h'
    rw [ite_eq_left (by simpa using h')] at h₃
    omega
  · by_contra h'
    rw [ite_eq_right h'] at h₂
    omega

end Extreme

namespace Flip

variable {F G : Flip m n} {a b a' b' : ℤ → ℤ}

/-! ### The distance of the millstones of a flip -/

/-- The difference of the levels of the millstones of a flip. The millstones of a flip touch the
northwestern position of its corners from the northwest and the southeastern position from the
southeast. -/
noncomputable def span (F : Flip m n) : ℤ :=
  top m n F.exists_isLift.choose_spec.choose - bot m n F.exists_isLift.choose

theorem IsLift.span_eq (h : F.IsLift a b) : F.span = top m n b - bot m n a := by
  obtain ⟨k, h₁, h₂⟩ := h.eq_add F.exists_isLift.choose_spec.choose_spec
  rw [span, h₂, top_add_const, h₁, bot_add_const]
  ring

theorem span_mono (h : F ≤ G) : F.span ≤ G.span := by
  obtain ⟨a, b, hG⟩ := G.exists_isLift
  obtain ⟨a', b', hF, h₁, h₂⟩ := hG.exists_below h
  rw [hF.span_eq, hG.span_eq]
  exact sub_le_sub (top_mono h₂) (bot_mono h₁)

/-- A flip is thin if and only if the distance of its millstones is at most `√2`. -/
theorem isThin_iff_span : F.IsThin ↔ F.span ≤ (m + n : ℕ) := by
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  rw [hF.isThin_iff, hF.span_eq]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_level_eq_top m n b
    obtain ⟨j, hj⟩ := exists_level_eq_bot m n a
    rw [← hi, ← hj]
    exact h i j
  · intro h i j
    linarith [level_le_top hF.high_add i, bot_le_level hF.low_add j]

/-! ### Extreme corners of flips -/

/-- The flip `F` together with the flips of all northwestern extreme corners. -/
noncomputable def raise (hm : 0 < m) (hn : 0 < n) (F : Flip m n) : Flip m n where
  north := F.north
  card_north := F.card_north
  corners := F.corners ∪ nwExtreme F.north
  isNW i hi := (mem_union.1 hi).elim (F.isNW i) (isNW_of_mem_nwExtreme hm hn F.card_north)

/-- The flip `F` without the flips of the northwestern extreme corners. These corners keep the
northwestern position. -/
noncomputable def core (F : Flip m n) : Flip m n where
  north := F.north
  card_north := F.card_north
  corners := F.corners \ nwExtreme F.north
  isNW i hi := F.isNW i (mem_sdiff.1 hi).1

variable {hm : 0 < m} {hn : 0 < n}

omit [NeZero (m + n)] in
theorem le_of_corners (h : F.north = G.north) (h' : F.corners ⊆ G.corners) : F ≤ G :=
  ⟨h', ∅, empty_subset _, disjoint_empty_left _, by rw [flipAt_empty, h]⟩

theorem core_le : F.core ≤ F := le_of_corners rfl sdiff_subset

theorem le_raise : F ≤ F.raise hm hn := le_of_corners rfl subset_union_left

theorem core_lt_raise : F.core < F.raise hm hn := by
  refine lt_of_le_of_ne (core_le.trans le_raise) fun h => ?_
  obtain ⟨z, hz⟩ := nwExtreme_nonempty F.north F.card_north
  have h₁ := congrArg Flip.corners h
  have : z ∈ F.core.corners := h₁ ▸ mem_union_right _ hz
  exact (mem_sdiff.1 this).2 hz

theorem raise_raise : (F.raise hm hn).raise hm hn = F.raise hm hn :=
  Flip.ext rfl (by simp [raise])

theorem core_raise : (F.raise hm hn).core = F.core := by
  refine Flip.ext rfl ?_
  simp [raise, core]

theorem IsLift.raise (h : F.IsLift a b) : (F.raise hm hn).IsLift
    (fun i => b i - if (i : ZMod (m + n)) ∈ F.corners ∪ nwExtreme F.north then 1 else 0) b :=
  ⟨h.height, fun _ => rfl⟩

theorem IsLift.core (h : F.IsLift a b) : F.core.IsLift
    (fun i => b i - if (i : ZMod (m + n)) ∈ F.corners \ nwExtreme F.north then 1 else 0) b :=
  ⟨h.height, fun _ => rfl⟩

omit [NeZero (m + n)] in
theorem level_sub_one (b : ℤ → ℤ) (i : ℤ) {c : ℤ → ℤ} (h : c i = b i - 1) :
    level m n c i = level m n b i - (m + n : ℕ) := by
  rw [level, level, h]; ring

/-- The flips of the extreme corners do not change the distance of the millstones of a flip that is
not thin. -/
theorem span_raise (h : ¬ F.IsThin) : (F.raise hm hn).span = F.span := by
  refine le_antisymm ?_ (span_mono le_raise)
  rw [isThin_iff_span, not_le] at h
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  rw [(hF.raise (hm := hm) (hn := hn)).span_eq]
  rw [hF.span_eq] at h ⊢
  obtain ⟨j, hj⟩ := exists_level_eq_bot m n
    fun i => b i - if (i : ZMod (m + n)) ∈ F.corners ∪ nwExtreme F.north then 1 else 0
  rw [← hj]
  by_cases hj' : (j : ZMod (m + n)) ∈ nwExtreme F.north
  · rw [level_sub_one b j (by rw [ite_eq_left (mem_union_right _ hj')])]
    rw [hF.height.mem_nwExtreme F.card_north] at hj'
    omega
  · have : level m n (fun i => b i - if (i : ZMod (m + n)) ∈ F.corners ∪ nwExtreme F.north
        then 1 else 0) j = level m n a j := by
      simp only [level, mem_union, hj', or_false, hF.low]
    rw [this]
    linarith [bot_le_level hF.low_add j]

/-- In a flip that is not thin, no vertex on the southeastern millstone is a northwestern extreme
corner. -/
theorem IsLift.exists_bot (hF : F.IsLift a b) (h : ¬ F.IsThin) :
    ∃ j : ℤ, level m n a j = bot m n a ∧ (j : ZMod (m + n)) ∉ nwExtreme F.north := by
  rw [isThin_iff_span, not_le, hF.span_eq] at h
  obtain ⟨j, hj⟩ := exists_level_eq_bot m n a
  refine ⟨j, hj, fun hj' => ?_⟩
  rw [hF.height.mem_nwExtreme F.card_north] at hj'
  have h₃ : b j - 1 ≤ a j := by linarith [hF.le_add_one j]
  have h₄ := level_mono (m := m) (n := n) (a := fun i => b i - 1) (b := a) h₃
  rw [level_sub_one b j rfl] at h₄
  omega

theorem span_core (h : ¬ F.IsThin) : F.core.span = F.span := by
  refine le_antisymm (span_mono core_le) ?_
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  obtain ⟨j, hj, hj'⟩ := hF.exists_bot h
  rw [hF.span_eq, hF.core.span_eq, ← hj]
  refine sub_le_sub_left ((bot_le_level hF.core.low_add j).trans_eq ?_) _
  simp only [level, mem_sdiff, hj', not_false_iff, and_true, hF.low]

/-- The key step: if `G` contains the core of a flip `F` that is not thin, and the millstones of `G`
do not have a larger distance, then the flip `G` with all northwestern extreme corners contains the
flip `F` with all northwestern extreme corners. -/
theorem raise_le_raise (h : ¬ F.IsThin) (hle : F.core ≤ G) (hs : G.span ≤ F.span) :
    F.raise hm hn ≤ G.raise hm hn := by
  obtain ⟨a, b, hF⟩ := F.exists_isLift
  obtain ⟨a', b', hG, h₁, h₂⟩ := hF.core.exists_above hle
  rw [hF.span_eq] at hs
  rw [hG.span_eq] at hs
  -- the southeastern millstones of `F` and of its core agree
  obtain ⟨j, hj, hj'⟩ := hF.exists_bot h
  rw [isThin_iff_span, not_le, hF.span_eq] at h
  have h₃ : a' j ≤ a j := by
    have := h₁ j
    simp only [mem_sdiff, hj', not_false_iff, and_true, ← hF.low] at this
    exact this
  have h₄ := bot_le_level hG.low_add j
  have h₅ := level_mono (m := m) (n := n) h₃
  have h₆ := top_mono (m := m) (n := n) h₂
  refine hF.raise.le_of hG.raise (fun i => ?_) h₂
  have h₇ := h₁ i
  by_cases hi : (i : ZMod (m + n)) ∈ nwExtreme F.north
  · have h₈ := (hF.height.mem_nwExtreme F.card_north i).1 hi
    have h₉ := level_le_top hG.high_add i
    have h₁₀ : b' i = b i := by
      refine le_antisymm ?_ (h₂ i)
      by_contra! hlt
      have := level_mono (m := m) (n := n) (a := fun i => b i + 1) (b := b') (i := i) hlt
      rw [level_add_const] at this
      have := Nat.pos_of_neZero (m + n)
      omega
    have h₁₁ : (i : ZMod (m + n)) ∈ nwExtreme G.north := by
      rw [hG.height.mem_nwExtreme G.card_north]
      have := level_mono (m := m) (n := n) (h₂ i)
      omega
    rw [ite_eq_left (mem_union_right _ hi), ite_eq_left (mem_union_right _ h₁₁), h₁₀]
  · simp only [mem_sdiff, hi, not_false_iff, and_true] at h₇
    simp only [mem_union, hi, or_false]
    refine le_trans ?_ h₇
    rw [hG.low]
    refine sub_le_sub_left ?_ _
    split_ifs with h₈ h₉ <;> first | omega | exact (h₉ (Or.inl h₈)).elim

/-- **The flips of the extreme corners preserve the condition on the legs**, if
`n > m (g - 1)`. -/
theorem raise_mem_frontComplex (hg : m * g < m + n) (hF : F ∈ frontComplex m n g) :
    F.raise hm hn ∈ frontComplex m n g := by
  obtain ⟨a, b, h⟩ := F.exists_isLift
  rw [h.mem_frontComplex_iff] at hF
  rw [h.raise.mem_frontComplex_iff]
  intro c hc hac hcb i
  have hE := h.height.mem_nwExtreme F.card_north
  -- put the extreme corners in the northwestern position
  let d : ℤ → ℤ := fun i => if (i : ZMod (m + n)) ∈ nwExtreme F.north then b i else c i
  have hd : ∀ i, d i = if (i : ZMod (m + n)) ∈ nwExtreme F.north then b i else c i := fun _ => rfl
  have h₁ := hF d (fun i => by
    rw [hd, hd, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, hc, h.high_add]
    split_ifs <;> rfl) (fun i => by
      rw [hd]
      split_ifs with hi
      · exact h.le i
      · have := hac i
        simp only [mem_union, hi, or_false, ← h.low] at this
        exact this) (fun i => by
      rw [hd]
      split_ifs
      exacts [le_rfl, hcb i]) i
  rw [hd, hd] at h₁
  have h₂ := hcb (i + g)
  have h₃ := hcb i
  have h₄ := level_le_top h.high_add (i + g)
  by_cases hi : (i : ZMod (m + n)) ∈ nwExtreme F.north
  · rw [ite_eq_left hi] at h₁
    have h₅ := hac i
    rw [ite_eq_left (mem_union_right _ hi)] at h₅
    rw [hE] at hi
    by_contra! h₆
    have h₇ : b i + 1 ≤ b (i + g) := by omega
    have h₈ := mul_le_mul_of_nonneg_left h₇ (Int.natCast_nonneg (m + n))
    have h₉ : ((m * g : ℕ) : ℤ) < (m + n : ℕ) := by exact_mod_cast hg
    rw [← hi, level, level] at h₄
    push_cast at h₄ h₈ h₉
    linarith
  · rw [ite_eq_right hi] at h₁
    split_ifs at h₁ <;> omega

end Flip

/-! ### Grinding -/

/-- The complex of the **thin flips**. -/
def thinComplex (m n g : ℕ) [NeZero (m + n)] : Set (Flip m n) :=
  {F | F ∈ frontComplex m n g ∧ F.IsThin}

theorem thinComplex_subset : thinComplex m n g ⊆ frontComplex m n g := fun _ h => h.1

theorem isLowerSet_thinComplex : IsLowerSet (thinComplex m n g) := fun _ _ h hF =>
  ⟨isLowerSet_frontComplex h hF.1, (Flip.width_mono h).trans hF.2⟩

open Flip in
/-- **Grinding.** Let `C` be a complex of flips such that with each flip that is not thin also the
flip with all northwestern extreme corners belongs to `C`. Then `C` collapses to the subcomplex of
its thin flips. -/
theorem cellCollapsesTo_thin (hm : 0 < m) (hn : 0 < n) (C : Set (Flip m n)) (hC : IsLowerSet C)
    (hr : ∀ F ∈ C, ¬ F.IsThin → F.raise hm hn ∈ C) : CellCollapsesTo C {F | F ∈ C ∧ F.IsThin} := by
  induction hk : {F | F ∈ C ∧ ¬ F.IsThin}.ncard using Nat.strong_induction_on generalizing C with
  | _ k ih =>
    by_cases hne : {F | F ∈ C ∧ ¬ F.IsThin}.Nonempty
    swap
    · have : {F | F ∈ C ∧ F.IsThin} = C := Set.ext fun F => and_iff_left_of_imp fun hF => by
        by_contra h
        exact hne ⟨F, hF, h⟩
      rw [this]
      exact .refl
    -- a maximal flip among the flips of the largest width
    obtain ⟨F₀, hF₀, hmax⟩ := Set.exists_max_image _ Flip.span (Set.toFinite _) hne
    obtain ⟨F, hF, hmax'⟩ :=
      (Set.toFinite {F | (F ∈ C ∧ ¬ F.IsThin) ∧ F.span = F₀.span}).exists_maximal
      ⟨F₀, hF₀, rfl⟩
    obtain ⟨⟨hFC, hFt⟩, hFs⟩ := hF
    have hthin : ∀ {G : Flip m n}, F.span ≤ G.span → ¬ G.IsThin := fun {G} h => by
      rw [isThin_iff_span, not_le] at hFt ⊢
      omega
    have hrF : F.raise hm hn = F := le_antisymm (hmax' ⟨⟨hr F hFC hFt, hthin (span_raise hFt).ge⟩,
      (span_raise hFt).trans hFs⟩ le_raise) le_raise
    have hcore : F.core.span = F.span := span_core hFt
    have key : ∀ G ∈ C, F.core ≤ G → G.raise hm hn = F := fun G hG hle => by
      have h₁ : F.span ≤ G.span := hcore ▸ span_mono hle
      have h₂ : G.span ≤ F.span := hFs ▸ hmax G ⟨hG, hthin h₁⟩
      have h₃ := raise_le_raise (hm := hm) (hn := hn) hFt hle h₂
      rw [hrF] at h₃
      have h₄ := span_raise (hm := hm) (hn := hn) (hthin h₁)
      exact le_antisymm (hmax' ⟨⟨hr G hG (hthin h₁), hthin (h₁.trans h₄.ge)⟩, by omega⟩ h₃) h₃
    have hfree : IsFreeCellPair C F.core F := ⟨hC core_le hFC, hFC, by
      have := core_lt_raise (F := F) (hm := hm) (hn := hn)
      rwa [hrF] at this, fun G hG hle => key G hG hle ▸ le_raise⟩
    have hset : {G | G ∈ {G | G ∈ C ∧ ¬ F.core ≤ G} ∧ G.IsThin} = {G | G ∈ C ∧ G.IsThin} :=
      Set.ext fun G => ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, fun hle => hthin (hcore ▸ span_mono hle) h.2⟩, h.2⟩⟩
    refine Relation.ReflTransGen.head ⟨F.core, F, hfree, rfl⟩ ?_
    rw [← hset]
    refine ih _ ?_ _ (fun G H hle hG => ⟨hC hle hG.1, fun h => hG.2 (h.trans hle)⟩) ?_ rfl
    · rw [← hk]
      refine Set.ncard_lt_ncard ⟨fun G hG => ⟨hG.1.1, hG.2⟩, fun h => ?_⟩ (Set.toFinite _)
      exact (h ⟨hC core_le hFC, hthin hcore.ge⟩).1.2 le_rfl
    · rintro G ⟨hG, hG'⟩ hGt
      refine ⟨hr G hG hGt, fun hle => hG' ?_⟩
      have h₁ := key _ (hr G hG hGt) hle
      rw [raise_raise] at h₁
      rw [← h₁, core_raise]
      exact core_le

/-! ### Theorem 20.19 -/

/-- If `n ≤ m (g - 1)`, all flips in the complex of torus fronts are thin: for `n < m (g - 1)` there
are no flips, and for `n = m (g - 1)` all horizontal legs have length `g`. -/
theorem isThin_of_mem_frontComplex (hm : 0 < m) (hg : m + n ≤ m * g) {F : Flip m n}
    (hF : F ∈ frontComplex m n g) : F.IsThin := by
  rw [Flip.isThin_iff_members]
  intro S hS
  have hcard := Flip.card_of_mem_members hS
  have h := isHeight_height S
  have hb := h.add_period' hcard
  have hstep := h.hasLegs_iff.1 (hF S hS)
  have hiter : ∀ (i : ℤ) (k : ℕ), height S (i + k * g) ≤ height S i + k := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (i + k * g)
      rw [show i + ((k + 1 : ℕ) : ℤ) * g = i + k * g + g by push_cast; ring]
      push_cast
      omega
  have hle : ∀ i, height S (i + (m * g : ℕ)) = height S (i + (m + n : ℕ)) := fun i => by
    refine le_antisymm ?_ (h.mono (by simpa using (by exact_mod_cast hg : ((m + n : ℕ) : ℤ) ≤ _)))
    rw [hb]
    exact_mod_cast hiter i m
  have hgm : m * g = m + n := by
    by_contra hne
    have hconst : ∀ i, height S (i + 1) = height S i := fun i => by
      refine le_antisymm ?_ (h.le_succ i)
      have h₁ := hle (i - (m + n : ℕ))
      rw [sub_add_cancel] at h₁
      rw [← h₁]
      have : ((m + n : ℕ) : ℤ) + 1 ≤ (m * g : ℕ) := by exact_mod_cast (by omega : m + n + 1 ≤ m * g)
      exact h.mono (by omega)
    obtain ⟨z, hz⟩ := card_pos.1 (hcard ▸ hm)
    obtain ⟨i, rfl⟩ := exists_int z
    exact (h.notMem_iff i).2 (hconst i) hz
  have hone : ∀ i, height S (i + g) = height S i + 1 := fun i => by
    refine le_antisymm (hstep i) ?_
    have h₁ := hiter (i + g) (m - 1)
    have h₂ := hb i
    rw [show i + g + ((m - 1 : ℕ) : ℤ) * g = i + (m + n : ℕ) by
      rw [← hgm, Nat.cast_sub hm]; push_cast; ring, h₂, Nat.cast_sub hm] at h₁
    push_cast at h₁
    omega
  refine (frontWidth_le_sqrt_two_iff h hcard).2 fun i j => ?_
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hgm
    omega
  have hper : ∀ i, level m n (height S) (i + g) = level m n (height S) i := fun i => by
    have h₁ : (m : ℤ) * g = (m + n : ℕ) := by exact_mod_cast hgm
    rw [level, level, hone]
    linarith
  have h₁ : level m n (height S) i = level m n (height S) (j + (i - j) % g) := by
    refine eq_of_intCast_eq hper ?_
    rw [Int.cast_add, ZMod.intCast_mod]
    simp
  have h₂ := Int.emod_nonneg (i - j) (show (g : ℤ) ≠ 0 by omega)
  have h₃ := Int.emod_lt_of_pos (i - j) (show (0 : ℤ) < g by omega)
  have h₄ : height S (j + (i - j) % g) ≤ height S j + 1 := (h.mono (by omega)).trans (hstep j)
  rw [h₁, level, level]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg (m + n))
  have h₆ := mul_nonneg (Int.natCast_nonneg m) h₂
  linarith

/-- **The complex of torus fronts collapses to the complex of the thin flips**
(Kozlov, Theorem 20.19). There is no condition on the parameters except that `m` and `n` are
positive. -/
theorem cellCollapsesTo_thinComplex (hm : 0 < m) (hn : 0 < n) (g : ℕ) :
    CellCollapsesTo (frontComplex m n g) (thinComplex m n g) := by
  by_cases hg : m * g < m + n
  · exact cellCollapsesTo_thin hm hn _ isLowerSet_frontComplex
      fun F hF _ => Flip.raise_mem_frontComplex hg hF
  · have : thinComplex m n g = frontComplex m n g :=
      Set.ext fun F => and_iff_left_of_imp (isThin_of_mem_frontComplex hm (not_lt.1 hg))
    rw [this]
    exact .refl

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

/-- The barycentric subdivision of the complex of torus fronts collapses to that of the complex of
the thin flips. -/
theorem collapsesTo_thinComplex (hm : 0 < m) (hn : 0 < n) (g : ℕ) :
    CollapsesTo (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (frontComplex m n g))
      (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (thinComplex m n g)) :=
  collapsesTo_fullSub_of_cellCollapsesTo isLowerSet_frontComplex
    (cellCollapsesTo_thinComplex hm hn g)

/-- The inclusion of the complex of the thin flips in the complex of torus fronts is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_thinComplex (hm : 0 < m) (hn : 0 < n) (g : ℕ) :
    ∃ e : Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
        (thinComplex m n g)) ≃ₕ
      Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
          (frontComplex m n g)),
      e.toFun = polyInclusion (collapsesTo_thinComplex hm hn g).le :=
  exists_homotopyEquiv_polyInclusion_of_collapsesTo (collapsesTo_thinComplex hm hn g)

end TopComb.TorusFront
