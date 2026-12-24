module

public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TopComb.EquivariantHomotopy.HomotopyRep.CompactDeformation
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinCells
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinQuotient

/-!
# The join of two complexes as a complex

For cellular actions of a group on two CW complexes `X` and `Y` the join with the weak topology
of its cells is a CW complex with a cellular action. If the actions are those of a finite group
and the complexes are finite-dimensional, this complex is G-homotopy equivalent to the join. So
the join has the G-homotopy type of a G-complex, as assumed in tom Dieck, *Transformation Groups*,
II §10, p. 169.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval Pointwise

universe u v

namespace TopComb

namespace CellSystem

open PairJoin

section OfCW

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The cells of a CW complex. -/
def ofCW : CellSystem X where
  Cell := Σ n, RelCWComplex.cell (univ : Set X) n
  dim := Sigma.fst
  chr c := ⟨(closedBall 0 1).domRestrict (RelCWComplex.map c.1 c.2),
    (RelCWComplex.continuousOn c.1 c.2).domRestrict⟩
  eq_of_chr_eq {c d x y} hx hy h := by
    have h' : RelCWComplex.map c.1 c.2 x.1 = RelCWComplex.map d.1 d.2 y.1 := h
    have hy' : RelCWComplex.map d.1 d.2 y.1 ∈ RelCWComplex.openCell d.1 d.2 :=
      mem_image_of_mem _ (mem_ball_zero_iff.mpr hy)
    by_contra hcd
    exact disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hcd)
      (mem_image_of_mem _ (mem_ball_zero_iff.mpr hx)) (h' ▸ hy')
  chr_injOn {c x y} hx hy h := Subtype.ext ((RelCWComplex.map c.1 c.2).injOn
    (by rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.mpr hx)
    (by rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.mpr hy) h)
  boundary c := by
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell c.1 c.2
    refine ⟨⋃ m ∈ Iio c.1, Sigma.mk m '' (J m : Set _),
      (finite_Iio c.1).biUnion fun m _ => (J m).finite_toSet.image _, fun x hx => ?_⟩
    obtain ⟨m, hm, j, hj, y, hy, hyx⟩ := by
      simpa only [mem_iUnion, exists_prop] using
        hJ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hx))
    exact ⟨⟨m, j⟩, mem_biUnion hm ⟨j, hj, rfl⟩, hm, ⟨y, hy⟩, hyx⟩
  cover t := by
    have ht : t ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.closedCell n j := by rw [CWComplex.union]; trivial
    obtain ⟨n, j, x, hx, rfl⟩ := mem_iUnion₂.mp ht
    exact ⟨⟨n, j⟩, ⟨x, hx⟩, rfl⟩

omit [T2Space X] in
theorem openCell_ofCW (c : (ofCW X).Cell) :
    (ofCW X).openCell c = RelCWComplex.openCell c.1 c.2 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hx)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.mp hx, rfl⟩

/-- Compact sets lie in finite unions of closed cells. -/
def CompactFinite {T : Type u} [TopologicalSpace T] (S : CellSystem T) : Prop :=
  ∀ L : Set T, IsCompact L → ∃ F : Set S.Cell, F.Finite ∧ ∀ x ∈ L, ∃ c ∈ F, x ∈ S.closedCell c

theorem compactFinite_ofCW : (ofCW X).CompactFinite := fun L hL => by
  refine ⟨_, TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := (univ : Set X)) hL,
    fun x hx => ?_⟩
  obtain ⟨c, y, rfl⟩ := (ofCW X).cover x
  obtain ⟨d, hd, -⟩ := (ofCW X).exists_openCell _ c y rfl
  refine ⟨d, ⟨_, hx, (openCell_ofCW X d) ▸ hd⟩, image_subset_range _ _ hd⟩

variable {X} in
omit [T2Space X] in
theorem isCellular_ofCW {G : Type v} [Group G] [MulAction G X]
    (h : IsCellularAction G (univ : Set X)) : (ofCW X).IsCellular G where
  smul_openCell g c := by
    obtain ⟨j, hj⟩ := h.smul_openCell g c.1 c.2
    exact ⟨⟨c.1, j⟩, rfl, (congrArg _ (openCell_ofCW X c)).trans
      (hj.trans (openCell_ofCW X ⟨c.1, j⟩).symm)⟩
  smul_eq g c := by
    rw [openCell_ofCW]
    exact h.eq_of_smul_openCell g c.1 c.2

end OfCW

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (S : CellSystem X)
  (R : CellSystem Y)

theorem mem_closedCell_join {a : S.Cell} {b : R.Cell} {p : PairJoin X Y} (h : 0 < p.wt)
    (h' : p.wt < 1) (ha : p.fst h ∈ S.closedCell a) (hb : p.snd h' ∈ R.closedCell b) :
    p ∈ (S.join R).closedCell (.inr (.inr (a, b))) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := JoinDisk.exists_coords x p.wt y
  exact ⟨w, PairJoin.ext hw₂ (fun _ _ => (congrArg _ hw₁).trans hx)
    fun _ _ => (congrArg _ hw₃).trans hy⟩

/-- The join of two finite unions of closed cells lies in a finite union of closed cells. -/
theorem exists_finite_join {F : Set S.Cell} {E : Set R.Cell} (hF : F.Finite) (hE : E.Finite) :
    ∃ D : Set (S.join R).Cell, D.Finite ∧ ∀ p : PairJoin X Y,
      (∀ h, ∃ a ∈ F, p.fst h ∈ S.closedCell a) → (∀ h, ∃ b ∈ E, p.snd h ∈ R.closedCell b) →
        ∃ c ∈ D, p ∈ (S.join R).closedCell c := by
  refine ⟨Sum.inl '' F ∪ ((fun b => .inr (.inl b)) '' E ∪
    (fun c => .inr (.inr c)) '' F ×ˢ E), (hF.image _).union ((hE.image _).union
      ((hF.prod hE).image _)), fun p hp hp' => ?_⟩
  by_cases h₀ : 0 < p.wt <;> by_cases h₁ : p.wt < 1
  · obtain ⟨a, ha, hpa⟩ := hp h₀
    obtain ⟨b, hb, hpb⟩ := hp' h₁
    exact ⟨_, .inr (.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩), mem_closedCell_join S R h₀ h₁ hpa hpb⟩
  · obtain ⟨a, ha, x, hx⟩ := hp h₀
    exact ⟨_, .inl ⟨a, ha, rfl⟩, x, PairJoin.ext
      (le_antisymm (not_lt.mp h₁) unitInterval.le_one') (fun _ _ => hx)
      fun h _ => (lt_irrefl _ h).elim⟩
  · obtain ⟨b, hb, y, hy⟩ := hp' h₁
    exact ⟨_, .inr (.inl ⟨b, hb, rfl⟩), y, PairJoin.ext
      (le_antisymm unitInterval.nonneg' (not_lt.mp h₀)) (fun h _ => (lt_irrefl _ h).elim)
      fun _ _ => hy⟩
  · exact (h₀ (lt_of_lt_of_le zero_lt_one (not_lt.mp h₁))).elim

/-- The coordinates of the points of a closed cell of the join lie in compact sets. -/
theorem exists_compact_coords (c : (S.join R).Cell) : ∃ (L : Set X) (M : Set Y), IsCompact L ∧
    IsCompact M ∧ ∀ p ∈ (S.join R).closedCell c, (∀ h, p.fst h ∈ L) ∧ ∀ h, p.snd h ∈ M := by
  rcases c with a | b | ⟨a, b⟩
  · refine ⟨_, ∅, S.isCompact_closedCell a, isCompact_empty, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨fun _ => ⟨x, rfl⟩, fun h => (lt_irrefl _ h).elim⟩
  · refine ⟨∅, _, isCompact_empty, R.isCompact_closedCell b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨fun h => (lt_irrefl _ h).elim, fun _ => ⟨x, rfl⟩⟩
  · refine ⟨_, _, S.isCompact_closedCell a, R.isCompact_closedCell b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-! ### Cellular actions on the join -/

section Action

variable {G : Type v} [Group G] [MulAction G X] [MulAction G Y]

theorem eq_of_openCell_eq {T : Type u} [TopologicalSpace T] (S : CellSystem T) {c d : S.Cell}
    (h : S.openCell c = S.openCell d) : c = d := by
  have hc : S.chr c (CubeDisk.center _) ∈ S.openCell c :=
    ⟨CubeDisk.center _, by rw [mem_ofPred_eq, CubeDisk.norm_center]; exact zero_lt_one, rfl⟩
  rw [h] at hc
  obtain ⟨y, hy, hyc⟩ := hc
  exact S.eq_of_chr_eq (by rw [CubeDisk.norm_center]; exact zero_lt_one) hy hyc.symm

theorem inl_smul (g : G) (x : X) : inl X Y (g • x) = g • inl X Y x :=
  PairJoin.ext rfl (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim

theorem inr_smul (g : G) (y : Y) : inr X Y (g • y) = g • inr X Y y :=
  PairJoin.ext rfl (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl

theorem openCell_join_inl (a : S.Cell) :
    (S.join R).openCell (.inl a) = inl X Y '' S.openCell a :=
  (image_image (inl X Y) (S.chr a) _).symm

theorem openCell_join_inr (b : R.Cell) :
    (S.join R).openCell (.inr (.inl b)) = inr X Y '' R.openCell b :=
  (image_image (inr X Y) (R.chr b) _).symm

theorem openCell_join (a : S.Cell) (b : R.Cell) : (S.join R).openCell (.inr (.inr (a, b))) =
    {p | ∃ h h', p.fst h ∈ S.openCell a ∧ p.snd h' ∈ R.openCell b} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := (JoinDisk.norm_lt_one_iff z).mp hz
    have hw := JoinDisk.weight_mem hz'.2.1
    exact ⟨hw.1, hw.2, ⟨_, hz'.1, rfl⟩, ⟨_, hz'.2.2, rfl⟩⟩
  · rintro ⟨h, h', ⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩
    obtain ⟨w, hw₁, hw₂, hw₃⟩ := JoinDisk.exists_coords x p.wt y
    refine ⟨w, (JoinDisk.norm_lt_one_iff w).mpr ⟨hw₁ ▸ hx,
      JoinDisk.abs_mid_lt (hw₂ ▸ h) (hw₂ ▸ h'), hw₃ ▸ hy⟩, PairJoin.ext hw₂ (fun _ _ => ?_)
        fun _ _ => ?_⟩
    · exact (congrArg _ hw₁).trans hxp
    · exact (congrArg _ hw₃).trans hyp

variable {S R}

theorem IsCellular.join (hS : S.IsCellular G) (hR : R.IsCellular G) :
    (S.join R).IsCellular G := by
  have key (g : G) {a a' : S.Cell} {b b' : R.Cell} (h : g • S.openCell a = S.openCell a')
      (h' : g • R.openCell b = R.openCell b') : g • (S.join R).openCell (.inr (.inr (a, b))) =
        (S.join R).openCell (.inr (.inr (a', b'))) := by
    rw [openCell_join, openCell_join, ← h, ← h']
    ext p
    simp only [mem_smul_set_iff_inv_smul_mem]
    rfl
  refine ⟨fun g c => ?_, fun g c => ?_⟩
  · rcases c with a | b | ⟨a, b⟩
    · obtain ⟨d, hd, h⟩ := hS.smul_openCell g a
      refine ⟨.inl d, hd, ?_⟩
      rw [openCell_join_inl, openCell_join_inl, ← h, image_smul_comm _ _ _ (inl_smul g)]
    · obtain ⟨d, hd, h⟩ := hR.smul_openCell g b
      refine ⟨.inr (.inl d), hd, ?_⟩
      rw [openCell_join_inr, openCell_join_inr, ← h, image_smul_comm _ _ _ (inr_smul g)]
    · obtain ⟨d, hd, h⟩ := hS.smul_openCell g a
      obtain ⟨e, he, h'⟩ := hR.smul_openCell g b
      exact ⟨.inr (.inr (d, e)), show S.dim d + 1 + R.dim e = S.dim a + 1 + R.dim b by
        rw [hd, he], key g h h'⟩
  · rcases c with a | b | ⟨a, b⟩
    · intro hg x hx
      rw [openCell_join_inl] at hg hx
      obtain ⟨x, hx, rfl⟩ := hx
      rw [← image_smul_comm _ _ _ (inl_smul g)] at hg
      have hi : Function.Injective (inl X Y) := fun _ _ h => fst_congr h zero_lt_one zero_lt_one
      rw [← inl_smul, hS.smul_eq g a (hi.image_injective hg) x hx]
    · intro hg x hx
      rw [openCell_join_inr] at hg hx
      obtain ⟨x, hx, rfl⟩ := hx
      rw [← image_smul_comm _ _ _ (inr_smul g)] at hg
      have hi : Function.Injective (inr X Y) := fun _ _ h => snd_congr h zero_lt_one zero_lt_one
      rw [← inr_smul, hR.smul_eq g b (hi.image_injective hg) x hx]
    · intro hg p hp
      obtain ⟨d, -, h⟩ := hS.smul_openCell g a
      obtain ⟨e, -, h'⟩ := hR.smul_openCell g b
      have hc := (S.join R).eq_of_openCell_eq ((key g h h').symm.trans hg)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr_injective (Sum.inr_injective hc))
      rw [openCell_join] at hp
      obtain ⟨_, _, hpa, hpb⟩ := hp
      exact smul_eq_iff.mpr ⟨fun _ => hS.smul_eq g _ h _ hpa, fun _ => hR.smul_eq g _ h' _ hpb⟩

/-! ### Comparison with the join -/

variable [T2Space X] [T2Space Y]

/-- **The join has the G-homotopy type of the complex of its cells**, if the identities of the
factors are G-homotopic to maps with locally compact image. -/
theorem gHomotopyEquivalent_weak (hS : S.CompactFinite) (hR : R.CompactFinite) {f : GMap G X X}
    {g : GMap G Y Y} (hf : IsGHomotopic G (ContinuousMap.id X) f.1) (hfL : IsLocallyCompactMap f.1)
    (hg : IsGHomotopic G (ContinuousMap.id Y) g.1) (hgL : IsLocallyCompactMap g.1) :
    GHomotopyEquivalent G (S.join R).Weak (PairJoin X Y) := by
  obtain ⟨F, hF, hF0, hF1⟩ := hf
  obtain ⟨K, hK, hK0, hK1⟩ := hg
  let W := (S.join R).Weak
  let Φ : C(I × PairJoin X Y, PairJoin X Y) :=
    (mapHomotopy F K).comp ⟨fun q => (q.1, squashHomotopy q), by fun_prop⟩
  have hΦ0 : ∀ p, Φ (0, p) = p := fun p => by
    change mapHomotopy F K (0, squashHomotopy (0, p)) = p
    rw [squashHomotopy_zero]
    exact PairJoin.ext rfl (fun _ _ => hF0 _) fun _ _ => hK0 _
  have hΦG : ∀ (k : G) t p, Φ (t, k • p) = k • Φ (t, p) := fun k t p =>
    PairJoin.ext rfl (fun _ _ => hF k t _) fun _ _ => hK k t _
  have hfin : ∀ (L : Set X) (M : Set Y), IsCompact L → IsCompact M →
      ∃ D : Set (S.join R).Cell, D.Finite ∧ ∀ p : PairJoin X Y, (∀ h, p.fst h ∈ L) →
        (∀ h, p.snd h ∈ M) → ∃ c ∈ D, p ∈ (S.join R).closedCell c := fun L M hL hM => by
    obtain ⟨A, hA, hLA⟩ := hS L hL
    obtain ⟨B, hB, hMB⟩ := hR M hM
    obtain ⟨D, hD, h⟩ := exists_finite_join S R hA hB
    exact ⟨D, hD, fun p hp hp' => h p (fun h => hLA _ (hp h)) fun h => hMB _ (hp' h)⟩
  have hj : Continuous fun p => (show W from Φ (1, p)) := by
    refine (S.join R).continuous_of_finite (show Continuous fun p => Φ (1, p) by fun_prop)
      fun p => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ : ∃ U ∈ 𝓝 p, ∃ L : Set X, IsCompact L ∧
        ∀ q ∈ U, ∀ h, (Φ (1, q)).fst h ∈ L := by
      by_cases hp : (p.wt : ℝ) < 1 / 3
      · refine ⟨{q | (q.wt : ℝ) < 1 / 3}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change 0 < squash (1, q.wt) at h
        rw [squash_one_low hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : 0 < p.wt := show (0 : ℝ) < p.wt by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hfL (p.fst hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        refine ⟨_, (isOpen_fst hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => ?_⟩
        change F (1, _) ∈ L
        rw [hF1]
        exact h (hVU hq)
    obtain ⟨V, hV, M, hM, hVM⟩ : ∃ V ∈ 𝓝 p, ∃ M : Set Y, IsCompact M ∧
        ∀ q ∈ V, ∀ h, (Φ (1, q)).snd h ∈ M := by
      by_cases hp : 2 / 3 < (p.wt : ℝ)
      · refine ⟨{q | 2 / 3 < (q.wt : ℝ)}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change squash (1, q.wt) < 1 at h
        rw [squash_one_high hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : p.wt < 1 := show (p.wt : ℝ) < 1 by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hgL (p.snd hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        refine ⟨_, (isOpen_snd hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => ?_⟩
        change K (1, _) ∈ L
        rw [hK1]
        exact h (hVU hq)
    obtain ⟨D, hD, h⟩ := hfin L M hL hM
    exact ⟨U ∩ V, Filter.inter_mem hU hV, D, hD, fun q hq => h _ (hUL q hq.1) (hVM q hq.2)⟩
  have hΦW : Continuous fun q : I × W => (show W from Φ (q.1, q.2)) := by
    refine (S.join R).continuous_prod_of_chr fun c => ?_
    obtain ⟨L, M, hL, hM, hc⟩ := exists_compact_coords S R c
    obtain ⟨D, hD, h⟩ := hfin (F '' univ ×ˢ L) (K '' univ ×ˢ M)
      ((isCompact_univ.prod hL).image F.continuous) ((isCompact_univ.prod hM).image K.continuous)
    refine (S.join R).continuous_of_finite (show Continuous fun q : I × CubeDisk _ =>
      Φ (q.1, (S.join R).chr c q.2) by fun_prop) fun _ => ⟨univ, Filter.univ_mem, D, hD,
        fun q _ => h _ (fun _ => ?_) fun _ => ?_⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).1 _⟩, rfl⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).2 _⟩, rfl⟩
  let i : GMap G W (PairJoin X Y) := ⟨(S.join R).forget, fun _ _ => rfl⟩
  let j : GMap G (PairJoin X Y) W := ⟨⟨_, hj⟩, fun k p => hΦG k 1 p⟩
  have h₁ : IsGHomotopic G (ContinuousMap.id W) (j.1.comp i.1) :=
    ⟨⟨_, hΦW⟩, fun k t p => hΦG k t p, hΦ0, fun _ => rfl⟩
  have h₂ : IsGHomotopic G (ContinuousMap.id (PairJoin X Y)) (i.1.comp j.1) :=
    ⟨Φ, hΦG, hΦ0, fun _ => rfl⟩
  exact ⟨i, j, h₁.symm, h₂.symm⟩

end Action

end CellSystem

end TopComb
