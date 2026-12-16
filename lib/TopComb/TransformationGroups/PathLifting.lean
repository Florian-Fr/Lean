module

public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.SliceRestrict
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.Pullback

/-!
# Path lifting

Sections of orbit maps over intervals and the lifting of paths in orbit spaces, from Section II.6
of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972) (a result
of Montgomery and Yang).

* `IsSectionOn p A s`: for a map `p : X → ℝ`, the function `s : ℝ → X` is continuous on `A ⊆ ℝ`
  and `p (s t) = t` for `t ∈ A`. In the applications `p` is the orbit map followed by an
  embedding of the orbit space into `ℝ`, and the fibres of `p` are orbits.
* `exists_isSectionOn_Icc`, `exists_isSectionOn_of_ordConnected`,
  `exists_isSectionOn_of_isOpen_inter`: local sections near every point of an interval, or of a
  relatively open subset of an interval, glue to a section over all of it. Sections over adjacent
  compact intervals are glued after translating one of them by a group element; general
  intervals are exhausted by compact ones, and relatively open sets are treated componentwise.
* `exists_section_of_isEmbedding`: for a compact Lie group `G` acting on a completely regular
  Hausdorff space `X` whose orbit space embeds into `ℝ` as an interval, the orbit map has a
  continuous section. This is the inductive statement behind Lemma II.6.1;
  `exists_section_of_homeomorph_unitInterval` is the lemma as printed (`X/G ≅ [0, 1]`).
* `exists_lift_path`, `exists_lift_path_of_mk_eq`: every path in `X/G` lifts to `X`
  (Theorem II.6.2), also from any prescribed point over its starting point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function

namespace TopComb

/-! ### Sections over subsets of `ℝ` -/

section Gluing

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- A **section of `p : X → ℝ` over `A ⊆ ℝ`**: a function `s : ℝ → X`, continuous on `A`, with
`p (s t) = t` for every `t ∈ A`. -/
def IsSectionOn (p : X → ℝ) (A : Set ℝ) (s : ℝ → X) : Prop :=
  ContinuousOn s A ∧ ∀ t ∈ A, p (s t) = t

variable {p : X → ℝ}

theorem IsSectionOn.mono {A B : Set ℝ} {s : ℝ → X} (h : IsSectionOn p A s) (hBA : B ⊆ A) :
    IsSectionOn p B s :=
  ⟨h.1.mono hBA, fun t ht => h.2 t (hBA ht)⟩

theorem IsSectionOn.congr {A : Set ℝ} {s s' : ℝ → X} (h : IsSectionOn p A s) (hs : EqOn s' s A) :
    IsSectionOn p A s' :=
  ⟨h.1.congr hs, fun t ht => by rw [hs ht]; exact h.2 t ht⟩

/-- A translate of a section of an invariant map is a section. -/
theorem IsSectionOn.smul [ContinuousConstSMul G X] (hinv : ∀ (g : G) x, p (g • x) = p x)
    {A : Set ℝ} {s : ℝ → X} (h : IsSectionOn p A s) (g : G) :
    IsSectionOn p A fun t => g • s t :=
  ⟨h.1.const_smul g, fun t ht => by rw [hinv]; exact h.2 t ht⟩

/-- Sections over `[a, c]` and `[c, b]` agreeing at `c` paste to a section over `[a, b]`. -/
theorem isSectionOn_piecewise {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {s₁ s₂ : ℝ → X}
    (h₁ : IsSectionOn p (Icc a c) s₁) (h₂ : IsSectionOn p (Icc c b) s₂) (hc : s₁ c = s₂ c) :
    IsSectionOn p (Icc a b) (fun t => if t ≤ c then s₁ t else s₂ t) ∧
      EqOn (fun t => if t ≤ c then s₁ t else s₂ t) s₁ (Icc a c) ∧
      EqOn (fun t => if t ≤ c then s₁ t else s₂ t) s₂ (Icc c b) := by
  have e₁ : EqOn (fun t => if t ≤ c then s₁ t else s₂ t) s₁ (Icc a c) := fun t ht =>
    ite_eq_left ht.2
  have e₂ : EqOn (fun t => if t ≤ c then s₁ t else s₂ t) s₂ (Icc c b) := fun t ht => by
    by_cases htc : t ≤ c
    · rw [show t = c from le_antisymm htc ht.1]
      simp only [le_refl, ite_true, hc]
    · exact ite_eq_right htc
  refine ⟨⟨?_, fun t ht => ?_⟩, e₁, e₂⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (h₁.1.congr e₁).union_of_isClosed (h₂.1.congr e₂) isClosed_Icc isClosed_Icc
  · by_cases htc : t ≤ c
    · exact (h₁.congr e₁).2 t ⟨ht.1, htc⟩
    · exact (h₂.congr e₂).2 t ⟨(not_le.mp htc).le, ht.2⟩

variable [ContinuousConstSMul G X] (hp : ∀ x y, p x = p y → ∃ g : G, g • y = x)
  (hinv : ∀ (g : G) x, p (g • x) = p x)
include hp hinv

/-- **Gluing to the right**: sections over `[a, c]` and `[c, b]` give a section over `[a, b]`
that agrees with the first one on `[a, c]` (the second one is translated by a group element). -/
theorem IsSectionOn.glue_right {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {s₁ s₂ : ℝ → X}
    (h₁ : IsSectionOn p (Icc a c) s₁) (h₂ : IsSectionOn p (Icc c b) s₂) :
    ∃ s, IsSectionOn p (Icc a b) s ∧ EqOn s s₁ (Icc a c) := by
  obtain ⟨g, hg⟩ := hp (s₁ c) (s₂ c)
    (by rw [h₁.2 c ⟨hac, le_rfl⟩, h₂.2 c ⟨le_rfl, hcb⟩])
  obtain ⟨h, e₁, -⟩ := isSectionOn_piecewise hac hcb h₁ (h₂.smul hinv g) hg.symm
  exact ⟨_, h, e₁⟩

/-- **Gluing to the left**: sections over `[a, c]` and `[c, b]` give a section over `[a, b]`
that agrees with the second one on `[c, b]`. -/
theorem IsSectionOn.glue_left {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {s₁ s₂ : ℝ → X}
    (h₁ : IsSectionOn p (Icc a c) s₁) (h₂ : IsSectionOn p (Icc c b) s₂) :
    ∃ s, IsSectionOn p (Icc a b) s ∧ EqOn s s₂ (Icc c b) := by
  obtain ⟨g, hg⟩ := hp (s₂ c) (s₁ c)
    (by rw [h₁.2 c ⟨hac, le_rfl⟩, h₂.2 c ⟨le_rfl, hcb⟩])
  obtain ⟨h, -, e₂⟩ := isSectionOn_piecewise hac hcb (h₁.smul hinv g) h₂ hg
  exact ⟨_, h, e₂⟩

omit hp hinv in
/-- **Induction along a compact interval**: a property `Q` of the points of `[b, b']` that holds
at `b` and propagates from the left of every point `t` to a neighbourhood of `t` to its right
holds at `b'`. -/
theorem real_induction_Icc {b b' : ℝ} (hbb' : b ≤ b') {Q : ℝ → Prop} (hb : Q b)
    (step : ∀ t ∈ Icc b b', ∃ ε > 0, ∀ r ∈ Icc b b', t - ε < r → r ≤ t → Q r →
      ∀ r' ∈ Icc b b', t ≤ r' → r' < t + ε → Q r') : Q b' := by
  set S := {r | r ∈ Icc b b' ∧ Q r}
  have hne : S.Nonempty := ⟨b, ⟨le_rfl, hbb'⟩, hb⟩
  have hbdd : BddAbove S := ⟨b', fun r hr => hr.1.2⟩
  set m := sSup S
  have hm : m ∈ Icc b b' := ⟨le_csSup hbdd ⟨⟨le_rfl, hbb'⟩, hb⟩, csSup_le hne fun r hr => hr.1.2⟩
  obtain ⟨ε, hε, hstep⟩ := step m hm
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self m hε)
  have key := hstep r hrS.1 hr (le_csSup hbdd hrS) hrS.2
  rcases hm.2.lt_or_eq with hlt | heq
  · exfalso
    set r' := min (m + ε / 2) b'
    have hmr' : m < r' := lt_min (by linarith) hlt
    have hr' : r' ∈ Icc b b' := ⟨hm.1.trans hmr'.le, min_le_right _ _⟩
    have := le_csSup hbdd ⟨hr', key r' hr' hmr'.le ((min_le_left _ _).trans_lt (by linarith))⟩
    exact hmr'.not_ge this
  · rw [← heq]
    exact key m hm le_rfl (by linarith)

variable {C : Set ℝ} (hloc : ∀ t ∈ C, ∃ N ∈ 𝓝[C] t, ∃ s, IsSectionOn p N s)
include hloc

/-- **Extension to the right**: a section over `[a, b]` extends to a section over `[a, b']`
when `[a, b'] ⊆ C` and `C` has local sections near each of its points. -/
theorem exists_extend_right {a b b' : ℝ} (hab : a ≤ b) (hbb' : b ≤ b') (hC : Icc a b' ⊆ C)
    {s : ℝ → X} (hs : IsSectionOn p (Icc a b) s) :
    ∃ s', IsSectionOn p (Icc a b') s' ∧ EqOn s' s (Icc a b) := by
  refine real_induction_Icc (Q := fun r => ∃ s', IsSectionOn p (Icc a r) s' ∧
    EqOn s' s (Icc a b)) hbb' ⟨s, hs, fun _ _ => rfl⟩ fun t ht => ?_
  obtain ⟨N, hN, ρ, hρ⟩ := hloc t (hC ⟨hab.trans ht.1, ht.2⟩)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.mp hN
  refine ⟨ε, hε, fun r hr htr hrt ⟨s₁, hs₁, hs₁s⟩ r' hr' htr' hr't => ?_⟩
  have hsub : Icc r r' ⊆ N := fun u hu => hεN ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2], hC ⟨hab.trans (hr.1.trans hu.1), hu.2.trans hr'.2⟩⟩
  obtain ⟨s', hs', hs's₁⟩ := hs₁.glue_right hp hinv (hab.trans hr.1) (hrt.trans htr')
    (hρ.mono hsub)
  exact ⟨s', hs', fun u hu => (hs's₁ ⟨hu.1, hu.2.trans hr.1⟩).trans (hs₁s hu)⟩

/-- **Sections over compact intervals**: if `C` has local sections near each of its points, there
is a section over every compact interval `[a, b] ⊆ C`. -/
theorem exists_isSectionOn_Icc {a b : ℝ} (hab : a ≤ b) (hC : Icc a b ⊆ C) :
    ∃ s, IsSectionOn p (Icc a b) s := by
  obtain ⟨N, hN, ρ, hρ⟩ := hloc a (hC ⟨le_rfl, hab⟩)
  have hpt : IsSectionOn p (Icc a a) fun _ => ρ a := by
    refine ⟨continuousOn_const, fun t ht => ?_⟩
    rw [show t = a from le_antisymm ht.2 ht.1]
    exact hρ.2 a (mem_of_mem_nhdsWithin (hC ⟨le_rfl, hab⟩) hN)
  obtain ⟨s, hs, -⟩ := exists_extend_right hp hinv hloc le_rfl hab hC hpt
  exact ⟨s, hs⟩

/-- **Extension on both sides**: a section over `[a, b]` extends to a section over every compact
interval `[a', b'] ⊆ C` containing `[a, b]`. -/
theorem exists_extend {a' a b b' : ℝ} (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b')
    (hC : Icc a' b' ⊆ C) {s : ℝ → X} (hs : IsSectionOn p (Icc a b) s) :
    ∃ s', IsSectionOn p (Icc a' b') s' ∧ EqOn s' s (Icc a b) := by
  obtain ⟨s₁, hs₁, hs₁s⟩ := exists_extend_right hp hinv hloc hab hb
    ((Icc_subset_Icc_left ha).trans hC) hs
  obtain ⟨τ, hτ⟩ := exists_isSectionOn_Icc hp hinv hloc ha
    ((Icc_subset_Icc_right (hab.trans hb)).trans hC)
  obtain ⟨s', hs', hs's₁⟩ := hτ.glue_left hp hinv ha (hab.trans hb) hs₁
  exact ⟨s', hs', fun u hu => (hs's₁ ⟨hu.1, hu.2.trans hb⟩).trans (hs₁s hu)⟩

omit [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X] hp hinv hloc in
/-- An interval `C ⊆ ℝ` is exhausted by an increasing sequence of compact intervals
`[a n, b n] ⊆ C`, each point of `C` having one of them as a neighbourhood in `C`. -/
theorem exists_Icc_exhaustion (hC : C.OrdConnected) (hne : C.Nonempty) :
    ∃ a b : ℕ → ℝ, Antitone a ∧ Monotone b ∧ (∀ n, a n ≤ b n) ∧
      (∀ n, Icc (a n) (b n) ⊆ C) ∧ ∀ t ∈ C, ∃ n, Icc (a n) (b n) ∈ 𝓝[C] t := by
  obtain ⟨D', hD'c, hD'd⟩ := TopologicalSpace.exists_countable_dense C
  set D : Set ℝ := Subtype.val '' D' ∪ {t | t ∈ C ∧ ∀ u ∈ C, t ≤ u} ∪
    {t | t ∈ C ∧ ∀ u ∈ C, u ≤ t}
  have hsub1 : {t | t ∈ C ∧ ∀ u ∈ C, t ≤ u}.Subsingleton := fun t ht u hu =>
    le_antisymm (ht.2 u hu.1) (hu.2 t ht.1)
  have hsub2 : {t | t ∈ C ∧ ∀ u ∈ C, u ≤ t}.Subsingleton := fun t ht u hu =>
    le_antisymm (hu.2 t ht.1) (ht.2 u hu.1)
  have hDc : D.Countable := ((hD'c.image _).union hsub1.countable).union hsub2.countable
  have hDC : D ⊆ C := by
    rintro t ((⟨u, -, rfl⟩ | ht) | ht)
    exacts [u.2, ht.1, ht.1]
  have hDne : D.Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨u, hu⟩ := (hD'd.nonempty (h := ⟨⟨c, hc⟩⟩))
    exact ⟨u, Or.inl (Or.inl ⟨u, hu, rfl⟩)⟩
  obtain ⟨d, hd⟩ := hDc.exists_eq_range hDne
  have hdC : ∀ i, d i ∈ C := fun i => hDC (hd ▸ mem_range_self i)
  have hr : ∀ n, (Finset.range (n + 1)).Nonempty := fun n => ⟨0, by simp⟩
  set a : ℕ → ℝ := fun n => (Finset.range (n + 1)).inf' (hr n) d
  set b : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' (hr n) d
  have haC : ∀ n, a n ∈ C := fun n => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (hr n) d
    change (Finset.range (n + 1)).inf' (hr n) d ∈ C
    rw [hi]
    exact hdC i
  have hbC : ∀ n, b n ∈ C := fun n => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (hr n) d
    change (Finset.range (n + 1)).sup' (hr n) d ∈ C
    rw [hi]
    exact hdC i
  have ha_le : ∀ {i n}, i ≤ n → a n ≤ d i := fun hin =>
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
  have hb_ge : ∀ {i n}, i ≤ n → d i ≤ b n := fun hin =>
    Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
  refine ⟨a, b, fun m n hmn => Finset.inf'_mono d (Finset.range_mono (by omega)) (hr m),
    fun m n hmn => Finset.sup'_mono d (Finset.range_mono (by omega)) (hr m),
    fun n => (ha_le (Nat.zero_le n)).trans (hb_ge (Nat.zero_le n)),
    fun n => hC.out (haC n) (hbC n), fun t ht => ?_⟩
  -- a lower and an upper element of the enumeration, each bounding a neighbourhood of `t`
  have hlow : ∃ i, {u | d i ≤ u} ∈ 𝓝[C] t := by
    by_cases hmin : ∀ u ∈ C, t ≤ u
    · obtain ⟨i, hi⟩ : t ∈ range d := hd ▸ Or.inl (Or.inr ⟨ht, hmin⟩)
      exact ⟨i, mem_of_superset self_mem_nhdsWithin fun u hu => hi ▸ hmin u hu⟩
    · obtain ⟨u, huC, hut⟩ : ∃ u ∈ C, u < t := by simpa using hmin
      obtain ⟨v, hvD, hv⟩ := hD'd.exists_mem_open (isOpen_Iio.preimage continuous_subtype_val)
        ⟨⟨u, huC⟩, hut⟩
      obtain ⟨i, hi⟩ : (v : ℝ) ∈ range d := hd ▸ Or.inl (Or.inl ⟨v, hvD, rfl⟩)
      refine ⟨i, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioi_mem_nhds hv) ?_)⟩
      exact fun w hw => hi ▸ (le_of_lt hw)
  have hup : ∃ j, {u | u ≤ d j} ∈ 𝓝[C] t := by
    by_cases hmax : ∀ u ∈ C, u ≤ t
    · obtain ⟨j, hj⟩ : t ∈ range d := hd ▸ Or.inr ⟨ht, hmax⟩
      exact ⟨j, mem_of_superset self_mem_nhdsWithin fun u hu => hj ▸ hmax u hu⟩
    · obtain ⟨u, huC, htu⟩ : ∃ u ∈ C, t < u := by simpa using hmax
      obtain ⟨v, hvD, hv⟩ := hD'd.exists_mem_open (isOpen_Ioi.preimage continuous_subtype_val)
        ⟨⟨u, huC⟩, htu⟩
      obtain ⟨j, hj⟩ : (v : ℝ) ∈ range d := hd ▸ Or.inl (Or.inl ⟨v, hvD, rfl⟩)
      refine ⟨j, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Iio_mem_nhds hv) ?_)⟩
      exact fun w hw => hj ▸ (le_of_lt hw)
  obtain ⟨i, hi⟩ := hlow
  obtain ⟨j, hj⟩ := hup
  refine ⟨max i j, mem_of_superset (inter_mem hi hj) fun u hu => ⟨?_, ?_⟩⟩
  · exact (ha_le (le_max_left i j)).trans hu.1
  · exact hu.2.trans (hb_ge (le_max_right i j))

/-- **Sections over intervals**: if an interval `C ⊆ ℝ` has local sections near each of its
points, there is a section over `C`. The interval is exhausted by compact intervals, and the
sections over these are extended one from the next. -/
theorem exists_isSectionOn_of_ordConnected (hC : C.OrdConnected) (hne : C.Nonempty) :
    ∃ s, IsSectionOn p C s := by
  classical
  obtain ⟨a, b, ha, hb, hab, habC, hnhds⟩ := exists_Icc_exhaustion hC hne
  have hext : ∀ n s, IsSectionOn p (Icc (a n) (b n)) s →
      ∃ s', IsSectionOn p (Icc (a (n + 1)) (b (n + 1))) s' ∧ EqOn s' s (Icc (a n) (b n)) :=
    fun n s hs => exists_extend hp hinv hloc (ha n.le_succ) (hab n) (hb n.le_succ)
      (habC (n + 1)) hs
  choose F hF₁ hF₂ using hext
  obtain ⟨s₀, hs₀⟩ := exists_isSectionOn_Icc hp hinv hloc (hab 0) (habC 0)
  let S : ∀ n, {s // IsSectionOn p (Icc (a n) (b n)) s} := fun n =>
    Nat.rec ⟨s₀, hs₀⟩ (fun n s => ⟨F n s.1 s.2, hF₁ n s.1 s.2⟩) n
  have hS : ∀ n m, n ≤ m → EqOn (S m).1 (S n).1 (Icc (a n) (b n)) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun u hu => (hF₂ m (S m).1 (S m).2 ⟨(ha hnm).trans hu.1, hu.2.trans (hb hnm)⟩).trans
        (ih hu)
  have hmem : ∀ t ∈ C, ∃ n, t ∈ Icc (a n) (b n) := fun t ht => by
    obtain ⟨n, hn⟩ := hnhds t ht
    exact ⟨n, mem_of_mem_nhdsWithin ht hn⟩
  let N : ℝ → ℕ := fun t => if h : ∃ n, t ∈ Icc (a n) (b n) then h.choose else 0
  have hN : ∀ t (h : ∃ n, t ∈ Icc (a n) (b n)), t ∈ Icc (a (N t)) (b (N t)) := fun t h => by
    simp only [N, dite_eq_left h]
    exact h.choose_spec
  let s : ℝ → X := fun t => (S (N t)).1 t
  have hsS : ∀ n, EqOn s (S n).1 (Icc (a n) (b n)) := fun n t ht => by
    have htN := hN t ⟨n, ht⟩
    rcases le_total (N t) n with h | h
    · exact (hS _ _ h htN).symm
    · exact hS _ _ h ht
  refine ⟨s, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨n, hn⟩ := hnhds t ht
    have hc := ((S n).2.1 t (mem_of_mem_nhdsWithin ht hn)).mono_of_mem_nhdsWithin hn
    exact hc.congr_of_eventuallyEq (mem_of_superset hn (hsS n))
      (hsS n (mem_of_mem_nhdsWithin ht hn))
  · obtain ⟨n, hn⟩ := hmem t ht
    rw [hsS n hn]
    exact (S n).2.2 t hn

omit hloc in
/-- **Sections over relatively open subsets of intervals**: let `U` be a relatively open subset
of an interval `J ⊆ ℝ`. If `U` has local sections near each of its points, there is a section
over `U`, obtained from sections over the components of `U`. -/
theorem exists_isSectionOn_of_isOpen_inter [Nonempty X] {J U : Set ℝ} (hJ : J.OrdConnected)
    (hUJ : U ⊆ J) (hU : ∀ t ∈ U, ∃ ε > 0, Ioo (t - ε) (t + ε) ∩ J ⊆ U)
    (hloc : ∀ t ∈ U, ∃ N ∈ 𝓝[U] t, ∃ s, IsSectionOn p N s) : ∃ s, IsSectionOn p U s := by
  have hK : ∀ K : Set ℝ, ∃ s : ℝ → X, K.OrdConnected → K.Nonempty →
      (∀ t ∈ K, ∃ N ∈ 𝓝[K] t, ∃ s, IsSectionOn p N s) → IsSectionOn p K s := by
    intro K
    by_cases h : K.OrdConnected ∧ K.Nonempty ∧ ∀ t ∈ K, ∃ N ∈ 𝓝[K] t, ∃ s, IsSectionOn p N s
    · obtain ⟨s, hs⟩ := exists_isSectionOn_of_ordConnected hp hinv h.2.2 h.1 h.2.1
      exact ⟨s, fun _ _ _ => hs⟩
    · exact ⟨fun _ => Classical.arbitrary X, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h⟩
  choose sec hsec using hK
  -- the section over the component of `t` in `U`
  have hcomp : ∀ t ∈ U, IsSectionOn p (connectedComponentIn U t)
      (sec (connectedComponentIn U t)) := fun t ht =>
    hsec _ isPreconnected_connectedComponentIn.ordConnected ⟨t, mem_connectedComponentIn ht⟩
      fun u hu => by
        obtain ⟨N, hN, hs⟩ := hloc u (connectedComponentIn_subset U t hu)
        exact ⟨N, nhdsWithin_mono u (connectedComponentIn_subset U t) hN, hs⟩
  -- an interval neighbourhood of `t` in `U` lies in the component of `t`
  have hnbhd : ∀ t ∈ U, ∃ V ∈ 𝓝[U] t, V ⊆ connectedComponentIn U t := fun t ht => by
    obtain ⟨ε, hε, hεU⟩ := hU t ht
    have hV : IsPreconnected (Ioo (t - ε) (t + ε) ∩ J) :=
      (ordConnected_Ioo.inter hJ).isPreconnected
    have htV : t ∈ Ioo (t - ε) (t + ε) ∩ J := ⟨⟨by linarith, by linarith⟩, hUJ ht⟩
    refine ⟨Ioo (t - ε) (t + ε) ∩ J, ?_, hV.subset_connectedComponentIn htV hεU⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_, Ioo_mem_nhds htV.1.1 htV.1.2, fun u hu => ⟨hu.1, hUJ hu.2⟩⟩
  let s : ℝ → X := fun t => sec (connectedComponentIn U t) t
  have hsV : ∀ t ∈ U, ∀ u ∈ connectedComponentIn U t, s u = sec (connectedComponentIn U t) u :=
    fun t _ u hu => by simp only [s, ← connectedComponentIn_eq hu]
  refine ⟨s, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨V, hV, hVK⟩ := hnbhd t ht
    have hKn : connectedComponentIn U t ∈ 𝓝[U] t := mem_of_superset hV hVK
    exact (((hcomp t ht).1 t (mem_connectedComponentIn ht)).mono_of_mem_nhdsWithin hKn)
      |>.congr_of_eventuallyEq (mem_of_superset hKn (hsV t ht))
        (hsV t ht t (mem_connectedComponentIn ht))
  · exact (hcomp t ht).2 t (mem_connectedComponentIn ht)

end Gluing

/-! ### Sections of orbit maps over intervals (Lemma II.6.1) -/

section Section

universe u v

/-- The statement of `exists_section_of_isEmbedding` for one group `K` and spaces in a fixed
universe: the inductive statement of Lemma II.6.1. -/
private def SectionProperty (K : Type u) [Group K] [TopologicalSpace K] : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MulAction K X]
    [ContinuousSMul K X] (f : orbitRel.Quotient K X → ℝ), IsEmbedding f →
    (range f).OrdConnected → ∃ σ : C(orbitRel.Quotient K X, X),
      ∀ q, Quotient.mk (orbitRel K X) (σ q) = q

/-- The inductive step of Lemma II.6.1: local sections near non-fixed orbits come from the
induction hypothesis for the isotropy group acting on a slice; they glue to a section over the
complement of the fixed orbits, which extends by the fixed points (Lemma II.7.2 in the form
`continuous_of_fixedPoints`). -/
private theorem sectionProperty_step (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (ih : ∀ L : Subgroup G, IsClosed (L : Set G) → L ≠ ⊤ → SectionProperty.{u, v} L) :
    SectionProperty.{u, v} G := by
  classical
  intro X _ _ _ _ _ f hf hJ
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (orbitRel.Quotient G X) := ⟨fun q => isEmptyElim q.out⟩
    exact ⟨⟨fun q => isEmptyElim q, continuous_def.mpr fun s _ => by
      rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩, fun q => isEmptyElim q⟩
  set π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X) with hπ
  let p : X → ℝ := fun x => f (π x)
  have hp : ∀ x y, p x = p y → ∃ g : G, g • y = x := fun x y hxy =>
    mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (hf.injective hxy)))
  have hinv : ∀ (g : G) x, p (g • x) = p x := fun g x => by
    simp only [p, hπ, quotient_mk_orbitRel_smul]
  -- the fixed orbits
  set F := fixedPoints G X
  set Fq : Set (orbitRel.Quotient G X) := π '' F
  have hFq : IsClosed Fq :=
    isClosedMap_orbitRel_mk _ TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have hFq_iff : ∀ x, π x ∈ Fq ↔ x ∈ F := fun x => by
    refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hzx.symm))
    rw [← hg, hz g]
    exact hz
  set U : Set ℝ := range f \ f '' Fq
  have hfU : ∀ q, f q ∈ U ↔ q ∉ Fq := fun q =>
    ⟨fun h hq => h.2 ⟨q, hq, rfl⟩, fun h => ⟨⟨q, rfl⟩, fun ⟨q', hq', hq'q⟩ =>
      h (hf.injective hq'q ▸ hq')⟩⟩
  -- open sets of the orbit space contain the preimages of small intervals
  have hopen : ∀ W : Set (orbitRel.Quotient G X), IsOpen W → ∀ q ∈ W, ∃ ε > 0,
      ∀ q', f q' ∈ Ioo (f q - ε) (f q + ε) → q' ∈ W := by
    intro W hW q hq
    obtain ⟨O, hO, hOW⟩ := hf.isInducing.isOpen_iff.mp hW
    rw [← hOW] at hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (f q) hq
    refine ⟨ε, hε, fun q' hq' => ?_⟩
    rw [← hOW]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq'.1, hq'.2]
  have hU : ∀ t ∈ U, ∃ ε > 0, Ioo (t - ε) (t + ε) ∩ range f ⊆ U := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    obtain ⟨ε, hε, hεW⟩ := hopen Fqᶜ hFq.isOpen_compl q ((hfU q).mp ⟨⟨q, rfl⟩, hq⟩)
    exact ⟨ε, hε, fun u ⟨hu, q', hq'u⟩ => hq'u ▸ (hfU q').mpr (hεW q' (hq'u ▸ hu))⟩
  -- local sections near the non-fixed orbits
  have hloc : ∀ t ∈ U, ∃ N ∈ 𝓝[U] t, ∃ s, IsSectionOn p N s := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    have hy : ∃ g : G, g • y ≠ y := by
      by_contra h
      exact hq ⟨_, ⟨y, fun g => not_not.mp (not_exists.mp h g), rfl⟩, rfl⟩
    obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG y
    let T := subMulActionOfSMulSubset (stabilizer G y) S hS.2.1.subset
    have hT : IsSlice G y (T : Set X) := hS
    obtain ⟨ε, hε, hεS⟩ := hopen _ hT.isOpen_image_quotient_mk _ ⟨y, hT.mem, rfl⟩
    set t := f (π y)
    set A : Set (orbitRel.Quotient G X) := f ⁻¹' Icc (t - ε / 2) (t + ε / 2)
    have hA : A ⊆ π '' (T : Set X) := fun q' hq' =>
      hεS q' ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    let e := hT.sliceOverOrbitHomeomorph T hA
    have hrange : range (f ∘ Subtype.val ∘ e) = range f ∩ Icc (t - ε / 2) (t + ε / 2) := by
      rw [range_comp, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe,
        image_preimage_eq_range_inter]
    obtain ⟨σ, hσ⟩ := ih (stabilizer G y) (isClosed_stabilizer_of_continuousSMul y)
      (stabilizer_ne_top_iff.mpr hy) (sliceOver T A) (f ∘ Subtype.val ∘ e)
      (hf.comp (IsEmbedding.subtypeVal.comp e.isEmbedding))
      (hrange ▸ hJ.inter ordConnected_Icc)
    obtain ⟨σ', hσ', -⟩ := hT.exists_section_of_sliceOver T hA σ hσ
    let ψ := hf.toHomeomorph
    have hψ : ∀ u (hu : u ∈ range f), f (ψ.symm ⟨u, hu⟩) = u := fun u hu =>
      congrArg Subtype.val (ψ.apply_symm_apply ⟨u, hu⟩)
    set N := range f ∩ Icc (t - ε / 2) (t + ε / 2)
    have hNA : ∀ (u : ℝ) (hu : u ∈ N), ψ.symm ⟨u, hu.1⟩ ∈ A := fun u hu => by
      show f (ψ.symm ⟨u, hu.1⟩) ∈ Icc (t - ε / 2) (t + ε / 2)
      rw [hψ]
      exact hu.2
    let s : ℝ → X := fun u => if hu : u ∈ N then σ' ⟨ψ.symm ⟨u, hu.1⟩, hNA u hu⟩
      else Classical.arbitrary X
    refine ⟨N, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_, Icc_mem_nhds (by linarith) (by linarith), fun u hu => ⟨hu.2.1, hu.1⟩⟩, s, ?_, ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have : N.domRestrict s = fun v : N => σ' ⟨ψ.symm ⟨v, v.2.1⟩, hNA v v.2⟩ :=
        funext fun v => dite_eq_left v.2
      rw [this]
      exact σ'.continuous.comp ((ψ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _)
    · intro u hu
      change f (π (s u)) = u
      rw [show s u = σ' ⟨ψ.symm ⟨u, hu.1⟩, hNA u hu⟩ from dite_eq_left hu, hπ, hσ', hψ]
  obtain ⟨s₀, hs₀⟩ :=
    exists_isSectionOn_of_isOpen_inter hp hinv hJ sdiff_subset hU hloc
  -- the section: `s₀` off the fixed orbits, and the fixed point on a fixed orbit
  let σ : orbitRel.Quotient G X → X := fun q => if f q ∈ U then s₀ (f q) else q.out
  have hσ : ∀ q, π (σ q) = q := fun q => by
    by_cases hq : f q ∈ U
    · rw [show σ q = s₀ (f q) from ite_eq_left hq]
      exact hf.injective (hs₀.2 _ hq)
    · rw [show σ q = q.out from ite_eq_right hq]
      exact Quotient.out_eq q
  have hσF : ∀ q, f q ∉ U → σ q ∈ F := fun q hq => by
    rw [show σ q = q.out from ite_eq_right hq, ← hFq_iff]
    change Quotient.mk _ q.out ∈ Fq
    rw [Quotient.out_eq]
    exact not_not.mp (mt (hfU q).mpr hq)
  have hφ : Continuous fun x => σ (π x) := by
    refine continuous_of_fixedPoints (ψ := id) ?_ continuous_id (fun x => hσ _) fun x hx => ?_
    · have hEq : EqOn (fun x => σ (π x)) (s₀ ∘ (f ∘ π)) Fᶜ := fun x hx =>
        ite_eq_left ((hfU _).mpr (mt (hFq_iff x).mp hx))
      refine ContinuousOn.congr (hs₀.1.comp
        (hf.continuous.comp continuous_quotient_mk').continuousOn
        fun x hx => (hfU _).mpr (mt (hFq_iff x).mp hx)) hEq
    · exact hσF _ fun h => ((hfU _).mp h) ((hFq_iff x).mpr hx)
  exact ⟨⟨σ, isQuotientMap_quotient_mk'.continuous_iff.mpr hφ⟩, hσ⟩

/-- **Sections over intervals** (the inductive form of Lemma II.6.1 of Bredon, *Introduction to
Compact Transformation Groups* (p. 90)). Let `G` be a compact Lie group acting on a completely
regular Hausdorff space `X` whose orbit space `X/G` is homeomorphic, through an embedding
`f : X/G → ℝ`, to an interval of `ℝ`. Then the orbit map `X → X/G` has a continuous section. -/
theorem exists_section_of_isEmbedding {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type v}
    [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MulAction G X]
    [ContinuousSMul G X] (f : orbitRel.Quotient G X → ℝ) (hf : IsEmbedding f)
    (hJ : (range f).OrdConnected) :
    ∃ σ : C(orbitRel.Quotient G X, X), ∀ q, Quotient.mk (orbitRel G X) (σ q) = q :=
  compactLieGroup_induction (P := SectionProperty.{u, v})
    (fun K _ _ _ _ _ hK ih => sectionProperty_step K hK ih) G hG X f hf hJ

/-- **Sections over intervals**, for an orbit space homeomorphic to an interval `J ⊆ ℝ` (Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.6.1 (p. 90), for a completely regular
`X` and any interval). -/
theorem exists_section_of_homeomorph {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type v}
    [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MulAction G X]
    [ContinuousSMul G X] {J : Set ℝ} (hJ : J.OrdConnected) (e : orbitRel.Quotient G X ≃ₜ J) :
    ∃ σ : C(orbitRel.Quotient G X, X), ∀ q, Quotient.mk (orbitRel G X) (σ q) = q := by
  refine exists_section_of_isEmbedding hG (Subtype.val ∘ e)
    (IsEmbedding.subtypeVal.comp e.isEmbedding) ?_
  rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

/-- **Lemma II.6.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 90). Let `G` be
a compact Lie group and `X` a Hausdorff `G`-space whose orbit space is homeomorphic to
`I = [0, 1]`. Then the orbit map `X → X/G` has a global (continuous) cross section. (The space
`X` is compact, so completely regular.) -/
theorem exists_section_of_homeomorph_unitInterval {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type v}
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (e : orbitRel.Quotient G X ≃ₜ unitInterval) :
    ∃ σ : C(orbitRel.Quotient G X, X), ∀ q, Quotient.mk (orbitRel G X) (σ q) = q := by
  have := hG.isTopologicalGroup
  have : CompactSpace X := compactSpace_iff_orbitRel_quotient.mpr e.symm.compactSpace
  exact exists_section_of_homeomorph hG ordConnected_Icc e

end Section

/-! ### Lifting paths (Theorem II.6.2) -/

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type*}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- **Path lifting** (Theorem II.6.2 of Bredon, *Introduction to Compact Transformation Groups*
(p. 91)). For a compact Lie group `G` acting on a Hausdorff space `X`, every path
`f : I → X/G` lifts to a path `f' : I → X` with `π ∘ f' = f`. A section of the pull-back
`f*X → (f*X)/G ≅ I` (Lemma II.6.1), followed by `f*X → X`, is a lift. -/
theorem exists_lift_path (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : C(unitInterval, orbitRel.Quotient G X)) :
    ∃ f' : C(unitInterval, X), ∀ t, Quotient.mk (orbitRel G X) (f' t) = f t := by
  have := hG.isTopologicalGroup
  have := Pullback.compactSpace (h := f)
  obtain ⟨σ, hσ⟩ := exists_section_of_homeomorph_unitInterval hG (Pullback.orbitHomeomorph f)
  refine ⟨(Pullback.snd f).comp (σ.comp (Pullback.orbitHomeomorph f).symm), fun t => ?_⟩
  change Quotient.mk _ (Pullback.snd f (σ ((Pullback.orbitHomeomorph f).symm t))) = f t
  rw [← Pullback.apply_fst, ← Pullback.orbitHomeomorph_mk, hσ, Homeomorph.apply_symm_apply]

/-- **Path lifting from a prescribed point** (Theorem II.6.2 of Bredon, *Introduction to Compact
Transformation Groups*, with the starting point of the lift prescribed). For a compact Lie group
`G` acting on a Hausdorff space `X`, a path `f : I → X/G` and a point `x₀` over `f 0`, there is a
lift `f' : I → X` of `f` with `f' 0 = x₀`. -/
theorem exists_lift_path_of_mk_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : C(unitInterval, orbitRel.Quotient G X)) {x₀ : X}
    (hx₀ : Quotient.mk (orbitRel G X) x₀ = f 0) :
    ∃ f' : C(unitInterval, X), (∀ t, Quotient.mk (orbitRel G X) (f' t) = f t) ∧ f' 0 = x₀ := by
  obtain ⟨f', hf'⟩ := exists_lift_path hG f
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact ((hf' 0).trans hx₀.symm)))
  -- `hg : g • x₀ = f' 0`
  refine ⟨⟨fun t => g⁻¹ • f' t, (f'.continuous.const_smul _)⟩, fun t => ?_, ?_⟩
  · change Quotient.mk _ (g⁻¹ • f' t) = f t
    rw [quotient_mk_orbitRel_smul, hf']
  · change g⁻¹ • f' 0 = x₀
    rw [← hg, inv_smul_smul]

end Lift

end TopComb
