module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Finset.Sort

/-!
# Product structures along an interval

Tools for Theorem II.7.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972): a space `W` with maps `q : W → Y` and `τ : W → ℝ` (in the book, the two
coordinates of the orbit map `W → W/G ≅ Y × I`) and the problem of writing the part of `W` over
`V × J` as a product `(part over V × {a}) × J`.

Such a product structure is encoded by a single function `m : ℝ → W → W`: `m t w` is the point
of level `t` lying on the same "vertical line" as `w` (`IsLevelMove`). This avoids subtypes: the
product structure is `w ↦ (m a w, τ w)` with inverse `(x, t) ↦ m t x`
(`IsLevelMove.homeomorph`).

* `IsLevelMove.glueInterval`: structures over `V × [a, b]` and `V × [b, c]` give one over
  `V × [a, c]` (Part B of the book's proof);
* `exists_isLevelMove_of_forall_mem_Icc`: structures over `U × J`, for neighbourhoods `U` of a
  point `y` and intervals `J` covering `[0, 1]`, give one over `U × [0, 1]` for a smaller
  neighbourhood `U` of `y` (Part B);
* `exists_isLevelMove_of_partition`: structures over the members of an open family, with a
  locally finite partition of unity subordinate to it, give one over the union (Part C). The
  structures are composed in the order of the index set over the levels cut out by the partial
  sums of the partition of unity, a locally finite composition in place of the book's
  transfinite induction with Urysohn functions;
* `exists_isLevelMove_of_forall_nhds`: structures over neighbourhoods of the points of an open
  paracompact subspace `O` of a Hausdorff space give one over `O × [0, 1]` (Part C);
* `IsLevelMove.homeomorph`, `isLevelMove_of_homeomorph`, `levelMoveCommutes_of_homeomorph`: product
  structures as homeomorphisms `W ≅ (part over V × {a}) × [a, b]`, and back.

Equivariance under an action preserving `q` and `τ` is carried through every construction.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb

variable {W Y : Type*} [TopologicalSpace W]

/-- **Product structure along an interval.** `m t w` is the point at level `t` on the vertical
line through `w`, for `w` over `V × J` and `t ∈ J`: `m` is continuous in both variables, keeps
the base point `q w`, lands at level `t`, only depends on the vertical line through its argument,
and fixes `w` at its own level `τ w`. -/
structure IsLevelMove (q : W → Y) (τ : W → ℝ) (V : Set Y) (J : Set ℝ) (m : ℝ → W → W) :
    Prop where
  continuousOn : ContinuousOn (fun p : ℝ × W => m p.1 p.2) (J ×ˢ {w | q w ∈ V ∧ τ w ∈ J})
  base_eq : ∀ t ∈ J, ∀ w, q w ∈ V → τ w ∈ J → q (m t w) = q w
  level_eq : ∀ t ∈ J, ∀ w, q w ∈ V → τ w ∈ J → τ (m t w) = t
  move_move : ∀ t ∈ J, ∀ s ∈ J, ∀ w, q w ∈ V → τ w ∈ J → m t (m s w) = m t w
  move_self : ∀ w, q w ∈ V → τ w ∈ J → m (τ w) w = w

/-- **Equivariant product structure.** `m t` commutes with the action of `G` over `V × J`. -/
def LevelMoveCommutes (G : Type*) [SMul G W] (q : W → Y) (τ : W → ℝ) (V : Set Y)
    (J : Set ℝ) (m : ℝ → W → W) : Prop :=
  ∀ (g : G), ∀ t ∈ J, ∀ w, q w ∈ V → τ w ∈ J → m t (g • w) = g • m t w

variable {q : W → Y} {τ : W → ℝ} {V V' : Set Y} {J J' : Set ℝ} {m : ℝ → W → W}

namespace IsLevelMove

theorem mono (h : IsLevelMove q τ V J m) (hV : V' ⊆ V) (hJ : J' ⊆ J) :
    IsLevelMove q τ V' J' m where
  continuousOn := h.continuousOn.mono (prod_mono hJ fun _ hw => ⟨hV hw.1, hJ hw.2⟩)
  base_eq t ht w hw hτ := h.base_eq t (hJ ht) w (hV hw) (hJ hτ)
  level_eq t ht w hw hτ := h.level_eq t (hJ ht) w (hV hw) (hJ hτ)
  move_move t ht s hs w hw hτ := h.move_move t (hJ ht) s (hJ hs) w (hV hw) (hJ hτ)
  move_self w hw hτ := h.move_self w (hV hw) (hJ hτ)

theorem move_eq_self (h : IsLevelMove q τ V J m) {t : ℝ} {w : W} (hw : q w ∈ V) (hτ : τ w ∈ J)
    (ht : τ w = t) : m t w = w :=
  ht ▸ h.move_self w hw hτ

/-- The vertical line through `m s w` is the one through `w`. -/
theorem move_move' (h : IsLevelMove q τ V J m) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) {w : W}
    (hw : q w ∈ V) (hτ : τ w ∈ J) : m t (m s w) = m t w :=
  h.move_move t ht s hs w hw hτ

end IsLevelMove

omit [TopologicalSpace W] in
theorem LevelMoveCommutes.mono {G : Type*} [SMul G W] (h : LevelMoveCommutes G q τ V J m)
    (hV : V' ⊆ V) (hJ : J' ⊆ J) : LevelMoveCommutes G q τ V' J' m :=
  fun g t ht w hw hτ => h g t (hJ ht) w (hV hw) (hJ hτ)

/-! ### Piecewise continuity -/

/-- A function defined by cases along `φ x ≤ b`, continuous on both closed pieces and agreeing
where `φ x = b`, is continuous. -/
theorem continuousOn_if_le {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {φ : α → ℝ}
    (hφ : Continuous φ) {b : ℝ} {s : Set α} {f g : α → β}
    (hf : ContinuousOn f (s ∩ {x | φ x ≤ b})) (hg : ContinuousOn g (s ∩ {x | b ≤ φ x}))
    (hfg : ∀ x ∈ s, φ x = b → f x = g x) :
    ContinuousOn (fun x => if φ x ≤ b then f x else g x) s := by
  refine ContinuousOn.if (fun x hx => hfg x hx.1 (frontier_le_subset_eq hφ continuous_const hx.2))
    (hf.mono (inter_subset_inter_right s (closure_le_eq hφ continuous_const).le))
    (hg.mono (inter_subset_inter_right s ?_))
  simp_rw [not_le]
  exact closure_lt_subset_le continuous_const hφ

/-! ### Gluing along the interval -/

/-- The point at level `b` on the vertical line through `w`, along `m₁` below `b` and along
`m₂` above `b`. -/
def glueMid (τ : W → ℝ) (b : ℝ) (m₁ m₂ : ℝ → W → W) (w : W) : W :=
  if τ w ≤ b then m₁ b w else m₂ b w

/-- The structure over `[a, c]` glued from `m₁` over `[a, b]` and `m₂` over `[b, c]`: move to
level `b` first, then along `m₁` or `m₂`. -/
def glueInterval (τ : W → ℝ) (b : ℝ) (m₁ m₂ : ℝ → W → W) (t : ℝ) (w : W) : W :=
  if t ≤ b then m₁ t (glueMid τ b m₁ m₂ w) else m₂ t (glueMid τ b m₁ m₂ w)

section GlueInterval

variable {a b c : ℝ} {m₁ m₂ : ℝ → W → W}

private theorem glueMid_spec (h₁ : IsLevelMove q τ V (Icc a b) m₁)
    (h₂ : IsLevelMove q τ V (Icc b c) m₂) (hab : a ≤ b) (hbc : b ≤ c) {w : W} (hw : q w ∈ V)
    (hτ : τ w ∈ Icc a c) :
    q (glueMid τ b m₁ m₂ w) = q w ∧ τ (glueMid τ b m₁ m₂ w) = b := by
  unfold glueMid
  split_ifs with hwb
  · exact ⟨h₁.base_eq b ⟨hab, le_rfl⟩ w hw ⟨hτ.1, hwb⟩,
      h₁.level_eq b ⟨hab, le_rfl⟩ w hw ⟨hτ.1, hwb⟩⟩
  · exact ⟨h₂.base_eq b ⟨le_rfl, hbc⟩ w hw ⟨(not_le.1 hwb).le, hτ.2⟩,
      h₂.level_eq b ⟨le_rfl, hbc⟩ w hw ⟨(not_le.1 hwb).le, hτ.2⟩⟩

/-- Moving along the glued structure does not change the point at level `b`. -/
private theorem glueMid_glueInterval (h₁ : IsLevelMove q τ V (Icc a b) m₁)
    (h₂ : IsLevelMove q τ V (Icc b c) m₂) (hab : a ≤ b) (hbc : b ≤ c) {t : ℝ}
    (ht : t ∈ Icc a c) {w : W} (hw : q w ∈ V) (hτ : τ w ∈ Icc a c) :
    glueMid τ b m₁ m₂ (glueInterval τ b m₁ m₂ t w) = glueMid τ b m₁ m₂ w ∧
      q (glueInterval τ b m₁ m₂ t w) = q w ∧ τ (glueInterval τ b m₁ m₂ t w) = t := by
  have hb₁ : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hb₂ : b ∈ Icc b c := ⟨le_rfl, hbc⟩
  obtain ⟨hqB, hτB⟩ := glueMid_spec h₁ h₂ hab hbc hw hτ
  have hwB : q (glueMid τ b m₁ m₂ w) ∈ V := hqB ▸ hw
  unfold glueInterval
  split_ifs with htb
  · have ht₁ : t ∈ Icc a b := ⟨ht.1, htb⟩
    have hlev := h₁.level_eq t ht₁ _ hwB (by rw [hτB]; exact hb₁)
    refine ⟨?_, by rw [h₁.base_eq t ht₁ _ hwB (by rw [hτB]; exact hb₁), hqB], hlev⟩
    rw [glueMid, hlev, ite_eq_left_of_eq_true _ _ (eq_true htb),
      h₁.move_move b hb₁ t ht₁ _ hwB (by rw [hτB]; exact hb₁)]
    exact h₁.move_eq_self hwB (by rw [hτB]; exact hb₁) hτB
  · have ht₂ : t ∈ Icc b c := ⟨(not_le.1 htb).le, ht.2⟩
    have hlev := h₂.level_eq t ht₂ _ hwB (by rw [hτB]; exact hb₂)
    refine ⟨?_, by rw [h₂.base_eq t ht₂ _ hwB (by rw [hτB]; exact hb₂), hqB], hlev⟩
    rw [glueMid, hlev, ite_eq_right_of_eq_false _ _ (eq_false htb),
      h₂.move_move b hb₂ t ht₂ _ hwB (by rw [hτB]; exact hb₂)]
    exact h₂.move_eq_self hwB (by rw [hτB]; exact hb₂) hτB

/-- **Gluing along the interval** (Part B of the proof of Theorem II.7.1 in Bredon,
*Introduction to Compact Transformation Groups*). Product structures over `V × [a, b]` and
`V × [b, c]` give one over `V × [a, c]`. -/
theorem IsLevelMove.glueInterval (hτc : Continuous τ) (h₁ : IsLevelMove q τ V (Icc a b) m₁)
    (h₂ : IsLevelMove q τ V (Icc b c) m₂) (hab : a ≤ b) (hbc : b ≤ c) :
    IsLevelMove q τ V (Icc a c) (TopComb.glueInterval τ b m₁ m₂) := by
  have hb₁ : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hb₂ : b ∈ Icc b c := ⟨le_rfl, hbc⟩
  have key := fun {t} ht {w} hw hτ => glueMid_glueInterval (t := t) (w := w) h₁ h₂ hab hbc ht hw hτ
  refine ⟨?_, fun t ht w hw hτ => (key ht hw hτ).2.1, fun t ht w hw hτ => (key ht hw hτ).2.2,
    fun t ht s hs w hw hτ => ?_, fun w hw hτ => ?_⟩
  · -- continuity
    set D : Set W := {w | q w ∈ V ∧ τ w ∈ Icc a c}
    have hBc : ContinuousOn (glueMid τ b m₁ m₂) D := by
      refine continuousOn_if_le hτc ?_ ?_ ?_
      · refine (h₁.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) ?_)
        exact fun w hw => ⟨hb₁, hw.1.1, hw.1.2.1, hw.2⟩
      · refine (h₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) ?_)
        exact fun w hw => ⟨hb₂, hw.1.1, hw.2, hw.1.2.2⟩
      · intro w hw hwb
        rw [h₁.move_eq_self hw.1 ⟨hw.2.1, hwb.le⟩ hwb,
          h₂.move_eq_self hw.1 ⟨hwb.ge, hw.2.2⟩ hwb]
    have hBD : ∀ p ∈ Icc a c ×ˢ D, q (glueMid τ b m₁ m₂ p.2) ∈ V ∧
        τ (glueMid τ b m₁ m₂ p.2) = b := fun p hp => by
      obtain ⟨h1, h2⟩ := glueMid_spec h₁ h₂ hab hbc hp.2.1 hp.2.2
      exact ⟨h1 ▸ hp.2.1, h2⟩
    have hBc' : ContinuousOn (fun p : ℝ × W => glueMid τ b m₁ m₂ p.2) (Icc a c ×ˢ D) :=
      hBc.comp continuousOn_snd fun p hp => hp.2
    refine continuousOn_if_le continuous_fst ?_ ?_ ?_
    · refine h₁.continuousOn.comp (continuousOn_fst.prodMk (hBc'.mono inter_subset_left)) ?_
      intro p hp
      obtain ⟨h1, h2⟩ := hBD p hp.1
      exact ⟨⟨hp.1.1.1, hp.2⟩, h1, by rw [h2]; exact hb₁⟩
    · refine h₂.continuousOn.comp (continuousOn_fst.prodMk (hBc'.mono inter_subset_left)) ?_
      intro p hp
      obtain ⟨h1, h2⟩ := hBD p hp.1
      exact ⟨⟨hp.2, hp.1.1.2⟩, h1, by rw [h2]; exact hb₂⟩
    · intro p hp hpb
      obtain ⟨h1, h2⟩ := hBD p hp
      rw [hpb, h₁.move_eq_self h1 (by rw [h2]; exact hb₁) h2,
        h₂.move_eq_self h1 (by rw [h2]; exact hb₂) h2]
  · -- `move_move`
    change (if t ≤ b then m₁ t (glueMid τ b m₁ m₂ (TopComb.glueInterval τ b m₁ m₂ s w))
      else m₂ t (glueMid τ b m₁ m₂ (TopComb.glueInterval τ b m₁ m₂ s w))) =
        TopComb.glueInterval τ b m₁ m₂ t w
    rw [(key hs hw hτ).1]
    rfl
  · -- `move_self`
    unfold TopComb.glueInterval glueMid
    split_ifs with hwb
    · rw [h₁.move_move (τ w) ⟨hτ.1, hwb⟩ b hb₁ w hw ⟨hτ.1, hwb⟩]
      exact h₁.move_self w hw ⟨hτ.1, hwb⟩
    · have hwb' : b ≤ τ w := (not_le.1 hwb).le
      rw [h₂.move_move (τ w) ⟨hwb', hτ.2⟩ b hb₂ w hw ⟨hwb', hτ.2⟩]
      exact h₂.move_self w hw ⟨hwb', hτ.2⟩

/-- `glueInterval` of equivariant structures is equivariant. -/
theorem LevelMoveCommutes.glueInterval {G : Type*} [SMul G W] (hτG : ∀ (g : G) w, τ (g • w) = τ w)
    (h₁ : IsLevelMove q τ V (Icc a b) m₁) (h₂ : IsLevelMove q τ V (Icc b c) m₂) (hab : a ≤ b)
    (hbc : b ≤ c) (e₁ : LevelMoveCommutes G q τ V (Icc a b) m₁)
    (e₂ : LevelMoveCommutes G q τ V (Icc b c) m₂) :
    LevelMoveCommutes G q τ V (Icc a c) (TopComb.glueInterval τ b m₁ m₂) := by
  intro g t ht w hw hτ
  have hb₁ : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hb₂ : b ∈ Icc b c := ⟨le_rfl, hbc⟩
  obtain ⟨hqB, hτB⟩ := glueMid_spec h₁ h₂ hab hbc hw hτ
  have hB : glueMid τ b m₁ m₂ (g • w) = g • glueMid τ b m₁ m₂ w := by
    unfold glueMid
    rw [hτG]
    split_ifs with hwb
    · exact e₁ g b hb₁ w hw ⟨hτ.1, hwb⟩
    · exact e₂ g b hb₂ w hw ⟨(not_le.1 hwb).le, hτ.2⟩
  unfold TopComb.glueInterval
  rw [hB]
  split_ifs with htb
  · exact e₁ g t ⟨ht.1, htb⟩ _ (hqB ▸ hw) (by rw [hτB]; exact hb₁)
  · exact e₂ g t ⟨(not_le.1 htb).le, ht.2⟩ _ (hqB ▸ hw) (by rw [hτB]; exact hb₂)

end GlueInterval

/-! ### Finitely many subintervals -/

section Subdivision

/-- The identity is a product structure over a single level. -/
theorem isLevelMove_Icc_self (q : W → Y) (τ : W → ℝ) (V : Set Y) (a : ℝ) :
    IsLevelMove q τ V (Icc a a) fun _ w => w where
  continuousOn := continuous_snd.continuousOn
  base_eq _ _ _ _ _ := rfl
  level_eq _ ht _ _ hτ := (le_antisymm hτ.2 hτ.1).trans (le_antisymm ht.2 ht.1).symm
  move_move _ _ _ _ _ _ _ := rfl
  move_self _ _ _ := rfl

variable [TopologicalSpace Y]

/-- **Product structure over `U × [0, 1]` from local ones** (Part B of the proof of Theorem II.7.1
in Bredon, *Introduction to Compact Transformation Groups*). If every level `t ∈ [0, 1]` has an
interval neighbourhood `[t - ε, t + ε] ∩ [0, 1]` with an equivariant product structure over
`U × [t - ε, t + ε] ∩ [0, 1]` for a neighbourhood `U` of `y`, then there is one over
`U × [0, 1]` for a neighbourhood `U` of `y`. -/
theorem exists_isLevelMove_of_forall_mem_Icc {G : Type*} [SMul G W] (hτc : Continuous τ)
    (hτG : ∀ (g : G) w, τ (g • w) = τ w) {y : Y}
    (h : ∀ t : unitInterval, ∃ U ∈ 𝓝 y, ∃ ε > 0, ∃ m : ℝ → W → W,
      IsLevelMove q τ U (Icc ((t : ℝ) - ε) (t + ε) ∩ Icc 0 1) m ∧
        LevelMoveCommutes G q τ U (Icc ((t : ℝ) - ε) (t + ε) ∩ Icc 0 1) m) :
    ∃ U ∈ 𝓝 y, ∃ m : ℝ → W → W, IsLevelMove q τ U (Icc 0 1) m ∧
      LevelMoveCommutes G q τ U (Icc 0 1) m := by
  choose U hU ε hε m hm hmG using h
  let c : unitInterval → Set unitInterval := fun t =>
    {s | (s : ℝ) ∈ Ioo ((t : ℝ) - ε t) (t + ε t)}
  have hc₁ : ∀ t, IsOpen (c t) := fun t => isOpen_Ioo.preimage continuous_subtype_val
  have hc₂ : univ ⊆ ⋃ t, c t := fun s _ => mem_iUnion.2
    ⟨s, sub_lt_self _ (hε s), lt_add_of_pos_right _ (hε s)⟩
  obtain ⟨T, hT0, hTm, ⟨n, hn⟩, hTc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  choose i hi using hTc
  -- the pieces over `[T k, T (k + 1)]`
  have hpiece : ∀ k, Icc ((T k : ℝ)) (T (k + 1)) ⊆ Icc (((i k : unitInterval) : ℝ) - ε (i k))
      ((i k : ℝ) + ε (i k)) ∩ Icc 0 1 := by
    intro k s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(T k).2.1.trans hs.1, hs.2.trans (T (k + 1)).2.2⟩
    have := hi k (show (⟨s, hs01⟩ : unitInterval) ∈ Icc (T k) (T (k + 1)) from hs)
    exact ⟨Ioo_subset_Icc_self this, hs01⟩
  have key : ∀ k, ∃ U' ∈ 𝓝 y, ∃ m' : ℝ → W → W, IsLevelMove q τ U' (Icc 0 (T k)) m' ∧
      LevelMoveCommutes G q τ U' (Icc 0 (T k)) m' := by
    intro k
    induction k with
    | zero =>
      refine ⟨univ, univ_mem, fun _ w => w, ?_, fun _ _ _ _ _ _ => rfl⟩
      rw [hT0]
      exact isLevelMove_Icc_self q τ univ 0
    | succ k ih =>
      obtain ⟨U', hU', m', hm', hm'G⟩ := ih
      have hk : (T k : ℝ) ≤ T (k + 1) := hTm (Nat.le_succ k)
      refine ⟨U' ∩ U (i k), inter_mem hU' (hU (i k)), glueInterval τ (T k) m' (m (i k)), ?_,
        ?_⟩
      · exact (hm'.mono inter_subset_left le_rfl).glueInterval hτc
          ((hm (i k)).mono inter_subset_right (hpiece k)) (T k).2.1 hk
      · exact LevelMoveCommutes.glueInterval hτG (hm'.mono inter_subset_left le_rfl)
          ((hm (i k)).mono inter_subset_right (hpiece k)) (T k).2.1 hk
          (hm'G.mono inter_subset_left le_rfl) ((hmG (i k)).mono inter_subset_right (hpiece k))
  obtain ⟨U', hU', m', hm', hm'G⟩ := key n
  rw [hn n le_rfl] at hm' hm'G
  exact ⟨U', hU', m', hm', hm'G⟩

end Subdivision

/-! ### Gluing over a locally finite family -/

section Partition

variable {ι : Type*}

open scoped Classical in
/-- One step of the composition: along `m i`, to level `min t c`, over `V i`. -/
def partStep (q : W → Y) (V : ι → Set Y) (m : ι → ℝ → W → W) (i : ι) (c t : ℝ) (w : W) : W :=
  if q w ∈ V i then m i (min t c) w else w

/-- Upwards along the list: the step of `i` moves from level `min t a` to `min t (a + ρ i y)`. -/
def partUp (q : W → Y) (V : ι → Set Y) (m : ι → ℝ → W → W) (ρ : ι → Y → ℝ) :
    List ι → ℝ → ℝ → W → W
  | [], _, _, w => w
  | i :: l, a, t, w => partUp q V m ρ l (a + ρ i (q w)) t (partStep q V m i (a + ρ i (q w)) t w)

/-- Downwards along the list, the inverse of `partUp`. -/
def partDown (q : W → Y) (V : ι → Set Y) (m : ι → ℝ → W → W) (ρ : ι → Y → ℝ) :
    List ι → ℝ → ℝ → W → W
  | [], _, _, w => w
  | i :: l, a, s, w => partStep q V m i a s (partDown q V m ρ l (a + ρ i (q w)) s w)

/-- The sum of the weights along a list. -/
def partSum (ρ : ι → Y → ℝ) (l : List ι) (y : Y) : ℝ :=
  (l.map fun i => ρ i y).sum

variable {V : ι → Set Y} {m : ι → ℝ → W → W} {ρ : ι → Y → ℝ}

omit [TopologicalSpace W] in
theorem partStep_of_mem {i : ι} {c t : ℝ} {w : W} (h : q w ∈ V i) :
    partStep q V m i c t w = m i (min t c) w := by
  simp [partStep, h]

omit [TopologicalSpace W] in
theorem partStep_of_notMem {i : ι} {c t : ℝ} {w : W} (h : q w ∉ V i) :
    partStep q V m i c t w = w := by
  simp [partStep, h]

theorem partSum_cons (i : ι) (l : List ι) (y : Y) :
    partSum ρ (i :: l) y = ρ i y + partSum ρ l y := by
  simp [partSum]

section Pointwise

variable (hm : ∀ i, IsLevelMove q τ (V i) (Icc 0 1) (m i)) (hρ0 : ∀ i y, 0 ≤ ρ i y)
include hm

omit hm in
theorem min_mem_Icc_zero_one {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    min t c ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min ht.1 hc, (min_le_left _ _).trans ht.2⟩

theorem partStep_spec (i : ι) {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) :
    q (partStep q V m i c t w) = q w ∧ τ (partStep q V m i c t w) ∈ Icc (0 : ℝ) 1 ∧
      (q w ∈ V i → τ (partStep q V m i c t w) = min t c) := by
  by_cases hV : q w ∈ V i
  · have hmin := min_mem_Icc_zero_one ht hc
    rw [partStep_of_mem hV]
    have hlev := (hm i).level_eq _ hmin w hV hw
    exact ⟨(hm i).base_eq _ hmin w hV hw, by rw [hlev]; exact hmin, fun _ => hlev⟩
  · rw [partStep_of_notMem hV]
    exact ⟨rfl, hw, fun h => absurd h hV⟩

/-- A step does nothing at its own level, or off its set. -/
theorem partStep_eq_self (i : ι) {c t : ℝ} {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) (hτ : q w ∈ V i → τ w = min t c) : partStep q V m i c t w = w := by
  by_cases hV : q w ∈ V i
  · rw [partStep_of_mem hV]
    exact (hm i).move_eq_self hV hw (hτ hV)
  · exact partStep_of_notMem hV

include hρ0 in
theorem partUp_mem (l : List ι) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) :
    q (partUp q V m ρ l a t w) = q w ∧ τ (partUp q V m ρ l a t w) ∈ Icc (0 : ℝ) 1 := by
  induction l generalizing a w with
  | nil => exact ⟨rfl, hw⟩
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    obtain ⟨h1, h2, -⟩ := partStep_spec hm i ha' ht hw (V := V)
    obtain ⟨h3, h4⟩ := ih ha' h2
    exact ⟨h3.trans h1, h4⟩

include hρ0 in
theorem partDown_mem (l : List ι) {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) :
    q (partDown q V m ρ l a s w) = q w ∧ τ (partDown q V m ρ l a s w) ∈ Icc (0 : ℝ) 1 := by
  induction l generalizing a with
  | nil => exact ⟨rfl, hw⟩
  | cons i l ih =>
    obtain ⟨h3, h4⟩ := ih (add_nonneg ha (hρ0 i (q w)))
    obtain ⟨h1, h2, -⟩ := partStep_spec hm i ha hs h4 (V := V)
    exact ⟨h1.trans h3, h2⟩

include hρ0 in
/-- The level reached by `partUp`. -/
theorem partUp_level (l : List ι) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w = min t a) (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) :
    τ (partUp q V m ρ l a t w) = min t (a + partSum ρ l (q w)) := by
  induction l generalizing a w with
  | nil => simp [partUp, partSum, hw]
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw ▸ min_mem_Icc_zero_one ht ha
    obtain ⟨h1, h2, h3⟩ := partStep_spec hm i ha' ht hwI (V := V)
    have hlev : τ (partStep q V m i (a + ρ i (q w)) t w) = min t (a + ρ i (q w)) := by
      by_cases hV : q w ∈ V i
      · exact h3 hV
      · rw [partStep_of_notMem hV, hw, hρV i hV, add_zero]
    simp only [partUp]
    rw [ih ha' hlev (by rwa [h1]), h1, partSum_cons, add_assoc]

include hρ0 in
/-- The level reached by `partDown`. -/
theorem partDown_level (l : List ι) {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w = min s (a + partSum ρ l (q w))) (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) :
    τ (partDown q V m ρ l a s w) = min s a := by
  induction l generalizing a with
  | nil => simpa [partDown, partSum] using hw
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hz := ih ha' (by rw [hw, partSum_cons, add_assoc])
    have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw ▸ min_mem_Icc_zero_one hs
      (add_nonneg ha (List.sum_nonneg (by simp [hρ0])))
    obtain ⟨hzq, hzI⟩ := partDown_mem hm hρ0 l ha' hs hwI (V := V)
    obtain ⟨-, -, h3⟩ := partStep_spec hm i ha hs hzI (V := V)
    simp only [partDown]
    by_cases hV : q w ∈ V i
    · exact h3 (by rw [hzq]; exact hV)
    · rw [partStep_of_notMem (by rw [hzq]; exact hV), hz, hρV i hV, add_zero]

include hρ0 in
/-- `partDown` undoes `partUp`. -/
theorem partDown_partUp (l : List ι) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w = min t a) (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) :
    partDown q V m ρ l a t (partUp q V m ρ l a t w) = w := by
  induction l generalizing a w with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw ▸ min_mem_Icc_zero_one ht ha
    obtain ⟨h1, h2, h3⟩ := partStep_spec hm i ha' ht hwI (V := V)
    set w' := partStep q V m i (a + ρ i (q w)) t w with hw'
    have hlev : τ w' = min t (a + ρ i (q w)) := by
      by_cases hV : q w ∈ V i
      · exact h3 hV
      · rw [hw', partStep_of_notMem hV, hw, hρV i hV, add_zero]
    have hq := (partUp_mem hm hρ0 l ha' ht h2 (V := V)).1
    simp only [partUp, partDown]
    rw [← hw', hq, h1, ih ha' hlev (by rwa [h1])]
    by_cases hV : q w ∈ V i
    · rw [hw', partStep_of_mem hV, partStep_of_mem (by rwa [(hm i).base_eq _
        (min_mem_Icc_zero_one ht ha') w hV hwI]),
        (hm i).move_move _ (min_mem_Icc_zero_one ht ha) _ (min_mem_Icc_zero_one ht ha') w hV hwI]
      exact (hm i).move_eq_self hV hwI hw
    · rw [hw', partStep_of_notMem hV, partStep_of_notMem hV]

include hρ0 in
/-- `partUp` undoes `partDown`. -/
theorem partUp_partDown (l : List ι) {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) {w : W}
    (hw : τ w = min s (a + partSum ρ l (q w))) (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) :
    partUp q V m ρ l a s (partDown q V m ρ l a s w) = w := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hw' : τ w = min s (a + ρ i (q w) + partSum ρ l (q w)) := by
      rw [hw, partSum_cons, add_assoc]
    have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw ▸ min_mem_Icc_zero_one hs
      (add_nonneg ha (List.sum_nonneg (by simp [hρ0])))
    set z := partDown q V m ρ l (a + ρ i (q w)) s w with hz
    obtain ⟨hzq, hzI⟩ := partDown_mem hm hρ0 l ha' hs hwI (V := V)
    have hzl : τ z = min s (a + ρ i (q w)) := partDown_level hm hρ0 l ha' hs hw' hρV
    obtain ⟨h1, h2, -⟩ := partStep_spec hm i ha hs hzI (V := V)
    simp only [partDown, partUp]
    rw [← hz, h1, hzq]
    have hstep : partStep q V m i (a + ρ i (q w)) s (partStep q V m i a s z) = z := by
      by_cases hV : q w ∈ V i
      · have hV' : q z ∈ V i := by rwa [hzq]
        rw [partStep_of_mem hV', partStep_of_mem (by rwa [(hm i).base_eq _
          (min_mem_Icc_zero_one hs ha) z hV' hzI]),
          (hm i).move_move _ (min_mem_Icc_zero_one hs ha') _ (min_mem_Icc_zero_one hs ha) z hV' hzI]
        exact (hm i).move_eq_self hV' hzI hzl
      · have hV' : q z ∉ V i := by rwa [hzq]
        rw [partStep_of_notMem hV', partStep_of_notMem hV']
    rw [hstep, hz, ih ha' hw']

include hρ0 in
/-- Steps of weight zero at the point can be dropped from `partUp`. -/
theorem partUp_filter (p : ι → Prop) [DecidablePred p] (l : List ι) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Icc (0 : ℝ) 1) {w : W} (hw : τ w = min t a)
    (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) (hp : ∀ i ∈ l, ¬p i → ρ i (q w) = 0) :
    partUp q V m ρ (l.filter p) a t w = partUp q V m ρ l a t w := by
  induction l generalizing a w with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw ▸ min_mem_Icc_zero_one ht ha
    obtain ⟨h1, h2, h3⟩ := partStep_spec hm i ha' ht hwI (V := V)
    have hlev : τ (partStep q V m i (a + ρ i (q w)) t w) = min t (a + ρ i (q w)) := by
      by_cases hV : q w ∈ V i
      · exact h3 hV
      · rw [partStep_of_notMem hV, hw, hρV i hV, add_zero]
    by_cases hpi : p i
    · rw [List.filter_cons_of_pos (by simpa using hpi)]
      simp only [partUp]
      exact ih ha' hlev (by rwa [h1]) (fun j hj hpj => by
        rw [h1]; exact hp j (List.mem_cons_of_mem _ hj) hpj)
    · rw [List.filter_cons_of_neg (by simpa using hpi)]
      have h0 : ρ i (q w) = 0 := hp i List.mem_cons_self hpi
      simp only [partUp]
      rw [h0, add_zero, partStep_eq_self hm i hwI (fun _ => hw)]
      exact ih ha hw hρV fun j hj hpj => hp j (List.mem_cons_of_mem _ hj) hpj

include hρ0 in
/-- Steps of weight zero at the point can be dropped from `partDown`. -/
theorem partDown_filter (p : ι → Prop) [DecidablePred p] (l : List ι) {a s : ℝ} (ha : 0 ≤ a)
    (hs : s ∈ Icc (0 : ℝ) 1) {w : W} (hw : τ w = min s (a + partSum ρ l (q w)))
    (hρV : ∀ i, q w ∉ V i → ρ i (q w) = 0) (hp : ∀ i ∈ l, ¬p i → ρ i (q w) = 0) :
    partDown q V m ρ (l.filter p) a s w = partDown q V m ρ l a s w := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    have hp' : ∀ j ∈ l, ¬p j → ρ j (q w) = 0 := fun j hj hpj =>
      hp j (List.mem_cons_of_mem _ hj) hpj
    by_cases hpi : p i
    · rw [List.filter_cons_of_pos (by simpa using hpi)]
      simp only [partDown]
      rw [ih ha' (by rw [hw, partSum_cons, add_assoc]) hp']
    · rw [List.filter_cons_of_neg (by simpa using hpi)]
      have h0 : ρ i (q w) = 0 := hp i List.mem_cons_self hpi
      have hw' : τ w = min s (a + partSum ρ l (q w)) := by rw [hw, partSum_cons, h0, zero_add]
      have hwI : τ w ∈ Icc (0 : ℝ) 1 := hw' ▸ min_mem_Icc_zero_one hs
        (add_nonneg ha (List.sum_nonneg (by simp [hρ0])))
      simp only [partDown]
      rw [h0, add_zero, ih ha hw' hp']
      obtain ⟨hzq, hzI⟩ := partDown_mem hm hρ0 l ha hs hwI (V := V)
      refine (partStep_eq_self hm i hzI fun _ => ?_).symm
      exact partDown_level hm hρ0 l ha hs hw' hρV

end Pointwise

section Equivariant

variable {G : Type*} [SMul G W] (hm : ∀ i, IsLevelMove q τ (V i) (Icc 0 1) (m i))
  (hmG : ∀ i, LevelMoveCommutes G q τ (V i) (Icc 0 1) (m i)) (hρ0 : ∀ i y, 0 ≤ ρ i y)
  (hqG : ∀ (g : G) w, q (g • w) = q w)
include hmG hqG

omit [TopologicalSpace W] in
theorem partStep_smul (i : ι) {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc (0 : ℝ) 1) (g : G) {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) : partStep q V m i c t (g • w) = g • partStep q V m i c t w := by
  by_cases hV : q w ∈ V i
  · rw [partStep_of_mem (by rwa [hqG]), partStep_of_mem hV]
    exact hmG i g _ (min_mem_Icc_zero_one ht hc) w hV hw
  · rw [partStep_of_notMem (by rwa [hqG]), partStep_of_notMem hV]

include hm hρ0 in
theorem partUp_smul (l : List ι) {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) (g : G) {w : W}
    (hw : τ w ∈ Icc (0 : ℝ) 1) : partUp q V m ρ l a t (g • w) = g • partUp q V m ρ l a t w := by
  induction l generalizing a w with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    simp only [partUp]
    rw [hqG, partStep_smul hmG hqG i ha' ht g hw]
    exact ih ha' (partStep_spec hm i ha' ht hw).2.1

include hm hρ0 in
theorem partDown_smul (l : List ι) {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) (g : G)
    {w : W} (hw : τ w ∈ Icc (0 : ℝ) 1) :
    partDown q V m ρ l a s (g • w) = g • partDown q V m ρ l a s w := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    have ha' : 0 ≤ a + ρ i (q w) := add_nonneg ha (hρ0 _ _)
    simp only [partDown]
    rw [hqG, ih ha']
    exact partStep_smul hmG hqG i ha hs g (partDown_mem hm hρ0 l ha' hs hw).2

end Equivariant

section Continuity

variable {P : Type*} [TopologicalSpace P] [TopologicalSpace Y]
  (hm : ∀ i, IsLevelMove q τ (V i) (Icc 0 1) (m i)) (hρ0 : ∀ i y, 0 ≤ ρ i y)
  (hqc : Continuous q) {N : Set Y} {D : Set P}
include hm hρ0 hqc

theorem continuousOn_partUp (l : List ι) (hl : ∀ i ∈ l, N ⊆ V i)
    (hρc : ∀ i ∈ l, ContinuousOn (ρ i) N) {a T : P → ℝ} {F : P → W} (ha : ContinuousOn a D)
    (hT : ContinuousOn T D) (hF : ContinuousOn F D) (ha0 : ∀ p ∈ D, 0 ≤ a p)
    (hT1 : ∀ p ∈ D, T p ∈ Icc (0 : ℝ) 1) (hFN : ∀ p ∈ D, q (F p) ∈ N)
    (hFI : ∀ p ∈ D, τ (F p) ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p => partUp q V m ρ l (a p) (T p) (F p)) D := by
  induction l generalizing a F with
  | nil => exact hF
  | cons i l ih =>
    have hNi : N ⊆ V i := hl i List.mem_cons_self
    have ha' : ContinuousOn (fun p => a p + ρ i (q (F p))) D :=
      ha.add ((hρc i List.mem_cons_self).comp (hqc.comp_continuousOn hF) fun p hp => hFN p hp)
    have ha0' : ∀ p ∈ D, 0 ≤ a p + ρ i (q (F p)) := fun p hp => add_nonneg (ha0 p hp) (hρ0 _ _)
    have hF' : ContinuousOn (fun p => partStep q V m i (a p + ρ i (q (F p))) (T p) (F p)) D := by
      refine ContinuousOn.congr (f := fun p => m i (min (T p) (a p + ρ i (q (F p)))) (F p)) ?_
        fun p hp => partStep_of_mem (hNi (hFN p hp))
      refine (hm i).continuousOn.comp
        ((continuous_min.comp_continuousOn (hT.prodMk ha')).prodMk hF) fun p hp => ?_
      exact ⟨min_mem_Icc_zero_one (hT1 p hp) (ha0' p hp), hNi (hFN p hp), hFI p hp⟩
    have hspec := fun p (hp : p ∈ D) => partStep_spec hm i (ha0' p hp) (hT1 p hp) (hFI p hp)
      (V := V)
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (fun j hj => hρc j (List.mem_cons_of_mem _ hj)) ha' hF' ha0'
      (fun p hp => by rw [(hspec p hp).1]; exact hFN p hp) fun p hp => (hspec p hp).2.1

theorem continuousOn_partDown (l : List ι) (hl : ∀ i ∈ l, N ⊆ V i)
    (hρc : ∀ i ∈ l, ContinuousOn (ρ i) N) {a S : P → ℝ} {F : P → W} (ha : ContinuousOn a D)
    (hS : ContinuousOn S D) (hF : ContinuousOn F D) (ha0 : ∀ p ∈ D, 0 ≤ a p)
    (hS1 : ∀ p ∈ D, S p ∈ Icc (0 : ℝ) 1) (hFN : ∀ p ∈ D, q (F p) ∈ N)
    (hFI : ∀ p ∈ D, τ (F p) ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p => partDown q V m ρ l (a p) (S p) (F p)) D := by
  induction l generalizing a with
  | nil => exact hF
  | cons i l ih =>
    have hNi : N ⊆ V i := hl i List.mem_cons_self
    have ha' : ContinuousOn (fun p => a p + ρ i (q (F p))) D :=
      ha.add ((hρc i List.mem_cons_self).comp (hqc.comp_continuousOn hF) fun p hp => hFN p hp)
    have ha0' : ∀ p ∈ D, 0 ≤ a p + ρ i (q (F p)) := fun p hp => add_nonneg (ha0 p hp) (hρ0 _ _)
    have hZ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (fun j hj => hρc j (List.mem_cons_of_mem _ hj)) ha' ha0'
    have hmem := fun p (hp : p ∈ D) => partDown_mem hm hρ0 l (ha0' p hp) (hS1 p hp) (hFI p hp)
      (V := V)
    refine ContinuousOn.congr (f := fun p => m i (min (S p) (a p))
      (partDown q V m ρ l (a p + ρ i (q (F p))) (S p) (F p))) ?_ fun p hp => ?_
    · refine (hm i).continuousOn.comp
        ((continuous_min.comp_continuousOn (hS.prodMk ha)).prodMk hZ) fun p hp => ?_
      exact ⟨min_mem_Icc_zero_one (hS1 p hp) (ha0 p hp),
        (by rw [(hmem p hp).1]; exact hNi (hFN p hp)), (hmem p hp).2⟩
    · simp only [partDown]
      exact partStep_of_mem (by rw [(hmem p hp).1]; exact hNi (hFN p hp))

end Continuity

section Global

variable [LinearOrder ι]

open scoped Classical in
/-- The indices of nonzero weight at `y`, in increasing order. -/
def partList (ρ : ι → Y → ℝ) (y : Y) : List ι :=
  if h : {i | ρ i y ≠ 0}.Finite then h.toFinset.sort (· ≤ ·) else []

/-- The glued structure: down to level `0` and up to level `t` along the indices of nonzero
weight at the base point. -/
def partMove (q : W → Y) (τ : W → ℝ) (V : ι → Set Y) (m : ι → ℝ → W → W) (ρ : ι → Y → ℝ)
    (t : ℝ) (w : W) : W :=
  partUp q V m ρ (partList ρ (q w)) 0 t (partDown q V m ρ (partList ρ (q w)) 0 (τ w) w)

omit [TopologicalSpace W] in
theorem partSum_sort (S : Finset ι) {y : Y} (hS : ∀ i, ρ i y ≠ 0 → i ∈ S) :
    partSum ρ (S.sort (· ≤ ·)) y = ∑ᶠ i, ρ i y := by
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun i hi => hS i hi, partSum,
    ((S.sort_perm_toList (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList]

omit [TopologicalSpace W] in
theorem partList_eq_filter (S : Finset ι) {y : Y} (hS : ∀ i, ρ i y ≠ 0 → i ∈ S) :
    partList ρ y = (S.sort (· ≤ ·)).filter fun i => ρ i y ≠ 0 := by
  classical
  have hfin : {i | ρ i y ≠ 0}.Finite := S.finite_toSet.subset fun i hi => hS i hi
  rw [partList, dite_eq_left_of_eq_true (eq_true hfin)]
  set l := (S.sort (· ≤ ·)).filter fun i => ρ i y ≠ 0
  have hl : l.toFinset = hfin.toFinset := by
    ext i
    simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, Set.Finite.mem_toFinset,
      mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS i h, h⟩⟩
  rw [← hl]
  exact (List.toFinset_sort _ ((S.sort_nodup _).filter _)).2 ((S.pairwise_sort _).filter _)

omit [TopologicalSpace W] in
theorem partSum_partList {y : Y} (hfin : {i | ρ i y ≠ 0}.Finite) :
    partSum ρ (partList ρ y) y = ∑ᶠ i, ρ i y := by
  classical
  rw [partList, dite_eq_left_of_eq_true (eq_true hfin)]
  exact partSum_sort _ fun i hi => (hfin.mem_toFinset).2 hi

end Global

/-- **Gluing product structures over a locally finite family** (Part C of the proof of Theorem
II.7.1 in Bredon, *Introduction to Compact Transformation Groups*). Let `O` be open in `Y`, let
`m i` be equivariant product structures over `V i × [0, 1]` for open sets `V i`, and let `ρ` be a
locally finite partition of unity on `O` whose functions vanish near every point of `O` outside
`V i`. Then there is an equivariant product structure over `O × [0, 1]`. -/
theorem exists_isLevelMove_of_partition [TopologicalSpace Y] {G : Type*} [SMul G W]
    (hqc : Continuous q) (hτc : Continuous τ) (hqG : ∀ (g : G) w, q (g • w) = q w)
    (hτG : ∀ (g : G) w, τ (g • w) = τ w) {O : Set Y} (hO : IsOpen O)
    (V : ι → Set Y) (hV : ∀ i, IsOpen (V i)) (m : ι → ℝ → W → W)
    (hm : ∀ i, IsLevelMove q τ (V i) (Icc 0 1) (m i))
    (hmG : ∀ i, LevelMoveCommutes G q τ (V i) (Icc 0 1) (m i)) (ρ : ι → Y → ℝ)
    (hρc : ∀ i, ContinuousOn (ρ i) O) (hρ0 : ∀ i y, 0 ≤ ρ i y)
    (hρV : ∀ i, ∀ y ∈ O, y ∉ V i → ∀ᶠ y' in 𝓝 y, ρ i y' = 0)
    (hlf : ∀ y ∈ O, ∃ N ∈ 𝓝 y, {i | ∃ y' ∈ N, ρ i y' ≠ 0}.Finite)
    (hsum : ∀ y ∈ O, ∑ᶠ i, ρ i y = 1) :
    ∃ M : ℝ → W → W, IsLevelMove q τ O (Icc 0 1) M ∧ LevelMoveCommutes G q τ O (Icc 0 1) M := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hfin : ∀ y ∈ O, {i | ρ i y ≠ 0}.Finite := fun y hy => by
    obtain ⟨N, hN, hNf⟩ := hlf y hy
    exact hNf.subset fun i hi => ⟨y, mem_of_mem_nhds hN, hi⟩
  have hρV' : ∀ y ∈ O, ∀ i, y ∉ V i → ρ i y = 0 := fun y hy i hi =>
    (hρV i y hy hi).self_of_nhds
  have hone : ∀ y ∈ O, partSum ρ (partList ρ y) y = 1 := fun y hy => by
    rw [partSum_partList (hfin y hy), hsum y hy]
  -- the levels of the two halves
  have hdown : ∀ w, q w ∈ O → τ w ∈ Icc (0 : ℝ) 1 →
      q (partDown q V m ρ (partList ρ (q w)) 0 (τ w) w) = q w ∧
        τ (partDown q V m ρ (partList ρ (q w)) 0 (τ w) w) = 0 := fun w hw hτ =>
    ⟨(partDown_mem hm hρ0 _ le_rfl hτ hτ).1, by
      rw [partDown_level hm hρ0 _ le_rfl hτ (by rw [hone _ hw, zero_add, min_eq_left hτ.2])
        (hρV' _ hw), min_eq_right hτ.1]⟩
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, q x ∈ O → τ x = 0 →
      q (partUp q V m ρ (partList ρ (q x)) 0 t x) = q x ∧
        τ (partUp q V m ρ (partList ρ (q x)) 0 t x) = t := fun t ht x hx hτ =>
    ⟨(partUp_mem hm hρ0 _ le_rfl ht (by rw [hτ]; exact ⟨le_rfl, zero_le_one⟩)).1, by
      rw [partUp_level hm hρ0 _ le_rfl ht (by rw [hτ, min_eq_right ht.1]) (hρV' _ hx),
        hone _ hx, zero_add, min_eq_left ht.2]⟩
  refine ⟨partMove q τ V m ρ, ⟨?_, fun t ht w hw hτ => ?_, fun t ht w hw hτ => ?_,
    fun t ht s hs w hw hτ => ?_, fun w hw hτ => ?_⟩, fun g t ht w hw hτ => ?_⟩
  · -- continuity, through a fixed finite list near each point
    refine continuousOn_of_locally_continuousOn fun p hp => ?_
    obtain ⟨ht, hw, hτ⟩ := hp
    set y := q p.2
    obtain ⟨N, hN, hNf⟩ := hlf y hw
    set S := hNf.toFinset
    set S' := S.filter fun i => y ∈ V i
    have hev : ∀ᶠ y' in 𝓝 y, y' ∈ N ∧ y' ∈ O ∧ (∀ i ∈ S', y' ∈ V i) ∧
        ∀ i ∈ S, i ∉ S' → ρ i y' = 0 := by
      refine (show ∀ᶠ y' in 𝓝 y, y' ∈ N from hN).and
        ((show ∀ᶠ y' in 𝓝 y, y' ∈ O from hO.mem_nhds hw).and ((S'.eventually_all.2 fun i hi =>
        (hV i).mem_nhds (Finset.mem_filter.1 hi).2).and (S.eventually_all.2 fun i hi => ?_)))
      by_cases hiS' : i ∈ S'
      · exact Eventually.of_forall fun _ h => absurd hiS' h
      · have : y ∉ V i := fun h => hiS' (Finset.mem_filter.2 ⟨hi, h⟩)
        exact (hρV i y hw this).mono fun _ h _ => h
    obtain ⟨N', hN'sub, hN'o, hyN'⟩ := mem_nhds_iff.1 hev
    have hsupp : ∀ y' ∈ N', ∀ i, ρ i y' ≠ 0 → i ∈ S' := fun y' hy' i hi => by
      obtain ⟨h1, -, -, h4⟩ := hN'sub hy'
      have hiS : i ∈ S := hNf.mem_toFinset.2 ⟨y', h1, hi⟩
      by_contra hiS'
      exact hi (h4 i hiS hiS')
    set L := S'.sort (· ≤ ·)
    refine ⟨univ ×ˢ (q ⁻¹' N'), isOpen_univ.prod (hN'o.preimage hqc), ⟨mem_univ _, hyN'⟩, ?_⟩
    set D := Icc (0 : ℝ) 1 ×ˢ {w | q w ∈ O ∧ τ w ∈ Icc (0 : ℝ) 1} ∩ univ ×ˢ (q ⁻¹' N')
    have hDN : ∀ p ∈ D, q p.2 ∈ N' := fun p hp => hp.2.2
    have hDO : ∀ p ∈ D, q p.2 ∈ O := fun p hp => hp.1.2.1
    have hL : ∀ i ∈ L, N' ⊆ V i := fun i hi y' hy' =>
      (hN'sub hy').2.2.1 i (Finset.mem_sort _ |>.1 hi)
    have hρL : ∀ i ∈ L, ContinuousOn (ρ i) N' := fun i _ =>
      (hρc i).mono fun y' hy' => (hN'sub hy').2.1
    have hsumL : ∀ p ∈ D, partSum ρ L (q p.2) = 1 := fun p hp => by
      rw [partSum_sort _ (hsupp _ (hDN p hp)), hsum _ (hDO p hp)]
    have hV'' : ∀ p ∈ D, ∀ i, q p.2 ∉ V i → ρ i (q p.2) = 0 := fun p hp => hρV' _ (hDO p hp)
    -- on `D`, `partMove` is the composition along `L`
    have hdownD : ∀ p ∈ D, partDown q V m ρ (partList ρ (q p.2)) 0 (τ p.2) p.2 =
        partDown q V m ρ L 0 (τ p.2) p.2 := fun p hp => by
      rw [partList_eq_filter S' (hsupp _ (hDN p hp))]
      exact partDown_filter hm hρ0 _ L le_rfl hp.1.2.2
        (by rw [hsumL p hp, zero_add, min_eq_left hp.1.2.2.2]) (hV'' p hp)
        fun i _ hi => not_not.1 hi
    have heq : ∀ p ∈ D, partMove q τ V m ρ p.1 p.2 =
        partUp q V m ρ L 0 p.1 (partDown q V m ρ L 0 (τ p.2) p.2) := fun p hp => by
      obtain ⟨hzq, hzτ⟩ := hdown p.2 (hDO p hp) hp.1.2.2
      rw [hdownD p hp] at hzq hzτ
      rw [partMove, hdownD p hp, partList_eq_filter S' (hsupp _ (hDN p hp))]
      rw [← hzq]
      refine partUp_filter hm hρ0 _ L le_rfl hp.1.1
        (by rw [hzτ, min_eq_right hp.1.1.1]) (by rw [hzq]; exact hV'' p hp)
        fun i _ hi => not_not.1 hi
    refine ContinuousOn.congr ?_ heq
    have hdc : ContinuousOn (fun p : ℝ × W => partDown q V m ρ L 0 (τ p.2) p.2) D :=
      continuousOn_partDown hm hρ0 hqc L hL hρL continuousOn_const
        (hτc.comp_continuousOn continuousOn_snd) continuousOn_snd (fun _ _ => le_rfl)
        (fun p hp => hp.1.2.2) (fun p hp => hDN p hp) fun p hp => hp.1.2.2
    have hdm := fun p (hp : p ∈ D) =>
      partDown_mem hm hρ0 L le_rfl hp.1.2.2 hp.1.2.2 (w := p.2) (V := V) (m := m)
    exact continuousOn_partUp hm hρ0 hqc L hL hρL continuousOn_const continuousOn_fst hdc
      (fun _ _ => le_rfl) (fun p hp => hp.1.1) (fun p hp => by rw [(hdm p hp).1]; exact hDN p hp)
      fun p hp => (hdm p hp).2
  · obtain ⟨h1, h2⟩ := hdown w hw hτ
    set x := partDown q V m ρ (partList ρ (q w)) 0 (τ w) w
    have := (hup t ht x (by rwa [h1]) h2).1
    rw [h1] at this
    exact this
  · obtain ⟨h1, h2⟩ := hdown w hw hτ
    set x := partDown q V m ρ (partList ρ (q w)) 0 (τ w) w
    have := (hup t ht x (by rwa [h1]) h2).2
    rw [h1] at this
    exact this
  · obtain ⟨h1, h2⟩ := hdown w hw hτ
    set x := partDown q V m ρ (partList ρ (q w)) 0 (τ w) w with hx
    obtain ⟨h3, h4⟩ := hup s hs x (by rwa [h1]) h2
    rw [h1] at h3 h4
    have h5 := partDown_partUp hm hρ0 (partList ρ (q w)) le_rfl hs (V := V) (m := m) (w := x)
      (by rw [h2, min_eq_right hs.1]) (by rw [h1]; exact hρV' _ hw)
    simp only [partMove]
    rw [← hx, h3, h4, h5]
  · exact partUp_partDown hm hρ0 _ le_rfl hτ (by rw [hone _ hw, zero_add, min_eq_left hτ.2])
      (hρV' _ hw)
  · simp only [partMove]
    rw [hqG, hτG, partDown_smul hm hmG hρ0 hqG _ le_rfl hτ g hτ]
    exact partUp_smul hm hmG hρ0 hqG _ le_rfl ht g (by rw [(hdown w hw hτ).2]; exact
      ⟨le_rfl, zero_le_one⟩)

end Partition

end TopComb

/-! ### Product structures and homeomorphisms -/

namespace TopComb

variable {W Y : Type*} [TopologicalSpace W] {q : W → Y} {τ : W → ℝ} {V : Set Y}
  {m : ℝ → W → W} {a b : ℝ}

/-- **The product structure as a homeomorphism**: a product structure over all of `W`, all of
whose levels lie in `[a, b]`, gives `W ≅ W_a × [a, b]` with `W_a` the level `a`,
`w ↦ (m a w, τ w)`. -/
def IsLevelMove.homeomorph (hab : a ≤ b) (h : IsLevelMove q τ univ (Icc a b) m)
    (hτc : Continuous τ) (hτ : ∀ w, τ w ∈ Icc a b) : W ≃ₜ {w // τ w = a} × Icc a b where
  toFun w := (⟨m a w, h.level_eq a ⟨le_rfl, hab⟩ w trivial (hτ w)⟩, ⟨τ w, hτ w⟩)
  invFun p := m p.2 p.1
  left_inv w := by
    simp only
    rw [h.move_move _ (hτ w) _ ⟨le_rfl, hab⟩ w trivial (hτ w)]
    exact h.move_self w trivial (hτ w)
  right_inv p := by
    obtain ⟨⟨x, hx⟩, t, ht⟩ := p
    have hxI : τ x ∈ Icc a b := by rw [hx]; exact ⟨le_rfl, hab⟩
    ext
    · simp only
      rw [h.move_move _ ⟨le_rfl, hab⟩ _ ht x trivial hxI]
      exact h.move_eq_self trivial hxI hx
    · exact h.level_eq t ht x trivial hxI
  continuous_toFun := by
    have hc : Continuous fun w => m a w := by
      refine continuousOn_univ.1 ((h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun w _ => ?_))
      exact ⟨⟨le_rfl, hab⟩, trivial, hτ w⟩
    exact (hc.subtype_mk _).prodMk (hτc.subtype_mk _)
  continuous_invFun := by
    refine continuousOn_univ.1 (h.continuousOn.comp
      (f := fun p : {w // τ w = a} × Icc a b => ((p.2 : ℝ), (p.1 : W))) ?_ fun p _ => ?_)
    · exact (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst) |>.continuousOn
    · have hxI : τ (p.1 : W) ∈ Icc a b := by rw [p.1.2]; exact ⟨le_rfl, hab⟩
      exact ⟨p.2.2, trivial, hxI⟩

@[simp]
theorem IsLevelMove.homeomorph_apply (hab : a ≤ b) (h : IsLevelMove q τ univ (Icc a b) m)
    (hτc : Continuous τ) (hτ : ∀ w, τ w ∈ Icc a b) (w : W) :
    h.homeomorph hab hτc hτ w = (⟨m a w, h.level_eq a ⟨le_rfl, hab⟩ w trivial (hτ w)⟩,
      ⟨τ w, hτ w⟩) :=
  rfl

@[simp]
theorem IsLevelMove.homeomorph_symm_apply (hab : a ≤ b) (h : IsLevelMove q τ univ (Icc a b) m)
    (hτc : Continuous τ) (hτ : ∀ w, τ w ∈ Icc a b) (p : {w // τ w = a} × Icc a b) :
    (h.homeomorph hab hτc hτ).symm p = m p.2 p.1 :=
  rfl

/-- The product structure of a homeomorphism `Ψ : D ≅ Z × [a, b]` whose second coordinate is
`τ`: move along `Ψ` with the first coordinate fixed. -/
def levelMoveOfHomeomorph {Z : Type*} [TopologicalSpace Z] (hab : a ≤ b) {D : Set W}
    (Ψ : D ≃ₜ Z × Icc a b) (t : ℝ) (w : W) : W :=
  open scoped Classical in
  if hw : w ∈ D then (Ψ.symm ((Ψ ⟨w, hw⟩).1, projIcc a b hab t) : W) else w

theorem levelMoveOfHomeomorph_of_mem {Z : Type*} [TopologicalSpace Z] (hab : a ≤ b) {D : Set W}
    (Ψ : D ≃ₜ Z × Icc a b) {t : ℝ} {w : W} (hw : w ∈ D) :
    levelMoveOfHomeomorph hab Ψ t w = Ψ.symm ((Ψ ⟨w, hw⟩).1, projIcc a b hab t) := by
  simp [levelMoveOfHomeomorph, hw]

/-- **Product structures from homeomorphisms.** A homeomorphism `Ψ : D ≅ Z × [a, b]` of the part
`D` of `W` over `V × [a, b]`, whose second coordinate is `τ` and whose inverse keeps `q` along
each `{z} × [a, b]`, is a product structure over `V × [a, b]`. -/
theorem isLevelMove_of_homeomorph {Z : Type*} [TopologicalSpace Z] (hab : a ≤ b) {D : Set W}
    (hD : ∀ w, w ∈ D ↔ q w ∈ V ∧ τ w ∈ Icc a b) (Ψ : D ≃ₜ Z × Icc a b)
    (hτ : ∀ w, ((Ψ w).2 : ℝ) = τ w)
    (hq : ∀ z t t', q (Ψ.symm (z, t) : W) = q (Ψ.symm (z, t') : W)) :
    IsLevelMove q τ V (Icc a b) (levelMoveOfHomeomorph hab Ψ) := by
  have hlev : ∀ z t, τ (Ψ.symm (z, t) : W) = t := fun z t => by
    rw [← hτ, Ψ.apply_symm_apply]
  have hproj : ∀ w : D, projIcc a b hab (τ w) = (Ψ w).2 := fun w => by
    rw [← hτ, projIcc_val]
  have hself : ∀ w : D, (Ψ.symm ((Ψ w).1, projIcc a b hab (τ w)) : W) = w := fun w => by
    rw [hproj, Prod.mk.eta, Ψ.symm_apply_apply]
  have hbase : ∀ w : D, ∀ t, q (Ψ.symm ((Ψ w).1, t) : W) = q w := fun w t => by
    conv_rhs => rw [← hself w]
    exact hq _ _ _
  refine ⟨?_, fun t ht w hw hτw => ?_, fun t ht w hw hτw => ?_,
    fun t ht s hs w hw hτw => ?_, fun w hw hτw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : ((Icc a b ×ˢ {w | q w ∈ V ∧ τ w ∈ Icc a b}).domRestrict
        fun p : ℝ × W => levelMoveOfHomeomorph hab Ψ p.1 p.2) =
        fun p => (Ψ.symm ((Ψ ⟨p.1.2, (hD _).2 p.2.2⟩).1, projIcc a b hab p.1.1) : W) := by
      funext p
      exact levelMoveOfHomeomorph_of_mem hab Ψ _
    rw [this]
    refine continuous_subtype_val.comp (Ψ.symm.continuous.comp ?_)
    refine (continuous_fst.comp (Ψ.continuous.comp ?_)).prodMk
      (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val))
    exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  · rw [levelMoveOfHomeomorph_of_mem hab Ψ ((hD w).2 ⟨hw, hτw⟩)]
    exact hbase _ _
  · rw [levelMoveOfHomeomorph_of_mem hab Ψ ((hD w).2 ⟨hw, hτw⟩), hlev, projIcc_of_mem _ ht]
  · have hwD := (hD w).2 ⟨hw, hτw⟩
    rw [levelMoveOfHomeomorph_of_mem hab Ψ hwD, levelMoveOfHomeomorph_of_mem hab Ψ (Subtype.prop _),
      levelMoveOfHomeomorph_of_mem hab Ψ hwD, Subtype.coe_eta, Ψ.apply_symm_apply]
  · rw [levelMoveOfHomeomorph_of_mem hab Ψ ((hD w).2 ⟨hw, hτw⟩)]
    exact hself ⟨w, _⟩

/-- `levelMoveOfHomeomorph` commutes with an action for which `Ψ` is equivariant on the first
factor. -/
theorem levelMoveCommutes_of_homeomorph {G Z : Type*} [SMul G W] [SMul G Z] [TopologicalSpace Z]
    (hab : a ≤ b) {D : Set W} (hD : ∀ w, w ∈ D ↔ q w ∈ V ∧ τ w ∈ Icc a b)
    (Ψ : D ≃ₜ Z × Icc a b) (hDG : ∀ (g : G) w, w ∈ D → g • w ∈ D)
    (hΨ : ∀ (g : G) (w : D), Ψ ⟨g • (w : W), hDG g w w.2⟩ = (g • (Ψ w).1, (Ψ w).2)) :
    LevelMoveCommutes G q τ V (Icc a b) (levelMoveOfHomeomorph hab Ψ) := by
  intro g t _ w hw hτw
  have hwD := (hD w).2 ⟨hw, hτw⟩
  rw [levelMoveOfHomeomorph_of_mem hab Ψ (hDG g w hwD), levelMoveOfHomeomorph_of_mem hab Ψ hwD]
  set x := Ψ.symm ((Ψ ⟨w, hwD⟩).1, projIcc a b hab t)
  have h1 := hΨ g x
  rw [Ψ.apply_symm_apply] at h1
  have h2 := hΨ g ⟨w, hwD⟩
  rw [h2, ← h1, Ψ.symm_apply_apply]

end TopComb

namespace TopComb

variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] {q : W → Y} {τ : W → ℝ}

/-- **Product structure over a paracompact open set from local ones** (Part C of the proof of
Theorem II.7.1 in Bredon, *Introduction to Compact Transformation Groups*). If every point of an
open paracompact subspace `O` of a Hausdorff space `Y` has a neighbourhood `U` with an
equivariant product structure over `U × [0, 1]`, there is one over `O × [0, 1]`. -/
theorem exists_isLevelMove_of_forall_nhds [T2Space Y] {G : Type*} [SMul G W] (hqc : Continuous q)
    (hτc : Continuous τ) (hqG : ∀ (g : G) w, q (g • w) = q w) (hτG : ∀ (g : G) w, τ (g • w) = τ w)
    {O : Set Y} (hO : IsOpen O) [ParacompactSpace O]
    (h : ∀ y ∈ O, ∃ U ∈ 𝓝 y, ∃ m : ℝ → W → W, IsLevelMove q τ U (Icc 0 1) m ∧
      LevelMoveCommutes G q τ U (Icc 0 1) m) :
    ∃ M : ℝ → W → W, IsLevelMove q τ O (Icc 0 1) M ∧ LevelMoveCommutes G q τ O (Icc 0 1) M := by
  classical
  choose U hU m hm hmG using fun y : O => h y y.2
  let V : O → Set Y := fun y => interior (U y)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : O => (Subtype.val ⁻¹' V i : Set O))
    (fun i => isOpen_interior.preimage continuous_subtype_val)
    (fun y _ => mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hU y)⟩)
  let ρ : O → Y → ℝ := fun i y => if hy : y ∈ O then f i ⟨y, hy⟩ else 0
  have hρ : ∀ i (p : O), ρ i p = f i p := fun i p => dite_eq_left_of_eq_true (eq_true p.2)
  have hmap : ∀ p : O, Filter.map Subtype.val (𝓝 p) = 𝓝 (p : Y) := fun p =>
    hO.isOpenEmbedding_subtypeVal.map_nhds_eq p
  refine exists_isLevelMove_of_partition hqc hτc hqG hτG hO V (fun _ => isOpen_interior) m
    (fun i => (hm i).mono interior_subset le_rfl) (fun i => (hmG i).mono interior_subset le_rfl)
    ρ (fun i => ?_) (fun i y => ?_) (fun i y hy hyV => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : O.domRestrict (ρ i) = f i := funext fun p => hρ i p
    rw [this]
    exact (f i).continuous
  · by_cases hy : y ∈ O
    · exact (hρ i ⟨y, hy⟩).symm ▸ f.nonneg i _
    · simp [ρ, hy]
  · have hnot : (⟨y, hy⟩ : O) ∉ tsupport (f i) := fun h' => hyV (hf i h')
    have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
    rw [← hmap ⟨y, hy⟩, Filter.eventually_map]
    exact hev.mono fun p hp => (hρ i p).trans hp
  · obtain ⟨N', hN', hN'f⟩ := f.locallyFinite ⟨y, hy⟩
    refine ⟨Subtype.val '' N', by rw [← hmap ⟨y, hy⟩]; exact Filter.image_mem_map hN', ?_⟩
    refine hN'f.subset ?_
    rintro i ⟨_, ⟨p, hp, rfl⟩, hpi⟩
    exact ⟨p, show f i p ≠ 0 by rw [← hρ]; exact hpi, hp⟩
  · have := f.sum_eq_one (mem_univ (⟨y, hy⟩ : O))
    rw [← this]
    exact finsum_congr fun i => hρ i ⟨y, hy⟩

end TopComb
