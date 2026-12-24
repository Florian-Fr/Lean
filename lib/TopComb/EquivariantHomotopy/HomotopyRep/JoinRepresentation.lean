module

public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRep.CellDimension
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinComplex
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinOrbitTypes
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.GCW.Topology

/-!
# The join of two homotopy representations

For a finite group the join of two homotopy representations in the sense of tom Dieck,
*Transformation Groups*, II(10.1), p. 168, has the G-homotopy type of a homotopy representation,
in each of the versions of the definition: (i)–(iii), (i)–(iv), (i)–(vi), and with finitely many
cells. The dimension functions are added.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped Pointwise

universe u

namespace TopComb.HomotopyRep

/-! ### Conditions (v) and (vi) -/

section Isotropy

variable {G X Y : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d d' : Subgroup G → ℕ}

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] [TopologicalSpace X] in
theorem mem_fixedPoints_iff_le {H : Subgroup G} {x : X} :
    x ∈ fixedPoints H X ↔ H ≤ stabilizer G x :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.2⟩

/-- A nonempty fixed set is the fixed set of an isotropy group. -/
theorem Ordinary.exists_stabilizer (h : Ordinary X d) {H : Subgroup G} {x : X}
    (hx : H ≤ stabilizer G x) : ∃ z : X, H ≤ stabilizer G z ∧ stabilizer G z ≤ stabilizer G x ∧
      d H = d (stabilizer G z) := by
  have hf : {K : Subgroup G | H ≤ K ∧ ∃ z : X, stabilizer G z = K}.Finite := toFinite _
  obtain ⟨K, hKx, ⟨hHK, z, rfl⟩, hmin⟩ := hf.exists_le_minimal
    (show stabilizer G x ∈ _ from ⟨hx, x, rfl⟩)
  refine ⟨z, hHK, hKx, ?_⟩
  have he : fixedPoints H X = fixedPoints (stabilizer G z) X := by
    ext y
    rw [mem_fixedPoints_iff_le, mem_fixedPoints_iff_le]
    refine ⟨fun hy => ?_, hHK.trans⟩
    obtain ⟨w, hw⟩ := h.intersection y z
    have := hmin ⟨hw ▸ le_inf hy hHK, w, rfl⟩ (hw ▸ inf_le_right)
    exact this.trans (hw ▸ inf_le_left)
  exact (h.spheres H (isClosed_discrete _)).unique (he ▸ h.spheres _ (isClosed_discrete _))

theorem Ordinary.antitone (h : Ordinary X d) {H L : Subgroup G} (hHL : H ≤ L) : d L ≤ d H := by
  rcases isEmpty_or_nonempty (fixedPoints L X) with hL | ⟨⟨x, hx⟩⟩
  · rw [(h.spheres L (isClosed_discrete _)).zero_iff.mpr hL]
    exact Nat.zero_le _
  obtain ⟨z, hz, -, hdz⟩ := h.exists_stabilizer (mem_fixedPoints_iff_le.mp hx)
  obtain ⟨w, hw, hwz, hdw⟩ := h.exists_stabilizer (hHL.trans hz)
  rw [hdz, hdw]
  rcases hwz.eq_or_lt with he | hlt
  · rw [he]
  · exact (h.strict w _ (isClosed_discrete _) hlt).le

/-- The strict inequality (v) for subgroups of isotropy groups. -/
theorem Ordinary.lt_of_not_le (h : Ordinary X d) {H L : Subgroup G} (hHL : H ≤ L) {x : X}
    (hx : H ≤ stabilizer G x) (hL : ¬ L ≤ stabilizer G x) : d L < d H := by
  rcases isEmpty_or_nonempty (fixedPoints L X) with hLe | ⟨⟨y, hy⟩⟩
  · rw [(h.spheres L (isClosed_discrete _)).zero_iff.mpr hLe, Nat.pos_iff_ne_zero, ne_eq,
      (h.spheres H (isClosed_discrete _)).zero_iff, not_isEmpty_iff]
    exact ⟨x, mem_fixedPoints_iff_le.mpr hx⟩
  obtain ⟨z, hz, -, hdz⟩ := h.exists_stabilizer (mem_fixedPoints_iff_le.mp hy)
  obtain ⟨w, hw⟩ := h.intersection x z
  have hlt : stabilizer G w < stabilizer G z :=
    lt_of_le_of_ne (hw ▸ inf_le_right) fun he => hL (hz.trans (he ▸ hw ▸ inf_le_left))
  rw [hdz]
  exact (h.strict w _ (isClosed_discrete _) hlt).trans_le
    (h.antitone (hw ▸ le_inf hx (hHL.trans hz)))

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [TopologicalSpace Y] in
/-- The isotropy groups of a join. -/
theorem stabilizer_join (p : PairJoin X Y) : (∃ x : X, stabilizer G p = stabilizer G x) ∨
    (∃ y : Y, stabilizer G p = stabilizer G y) ∨
      ∃ (x : X) (y : Y), stabilizer G p = stabilizer G x ⊓ stabilizer G y := by
  by_cases h₀ : 0 < p.wt <;> by_cases h₁ : p.wt < 1
  · exact .inr (.inr ⟨_, _, PairJoin.stabilizer_inner p h₀ h₁⟩)
  · exact .inl ⟨_, PairJoin.stabilizer_one p h₀ h₁⟩
  · exact .inr (.inl ⟨_, PairJoin.stabilizer_zero p h₀ h₁⟩)
  · exact (h₀ (lt_of_lt_of_le zero_lt_one (not_lt.mp h₁))).elim

/-- **Condition (v) for a join.** -/
theorem strict_join (h : Ordinary X d) (h' : Ordinary Y d') (p : PairJoin X Y) (L : Subgroup G)
    (hL : stabilizer G p < L) : d L + d' L < d (stabilizer G p) + d' (stabilizer G p) := by
  rcases stabilizer_join (G := G) p with ⟨x, hp⟩ | ⟨y, hp⟩ | ⟨x, y, hp⟩
  · exact add_lt_add_of_lt_of_le (h.lt_of_not_le hL.le hp.le (hp ▸ hL.not_ge)) (h'.antitone hL.le)
  · exact add_lt_add_of_le_of_lt (h.antitone hL.le) (h'.lt_of_not_le hL.le hp.le (hp ▸ hL.not_ge))
  · by_cases hx : L ≤ stabilizer G x
    · refine add_lt_add_of_le_of_lt (h.antitone hL.le)
        (h'.lt_of_not_le (x := y) hL.le (hp ▸ inf_le_right) fun hy => hL.not_ge ?_)
      exact hp ▸ le_inf hx hy
    · exact add_lt_add_of_lt_of_le (h.lt_of_not_le (x := x) hL.le (hp ▸ inf_le_left) hx)
        (h'.antitone hL.le)

omit [Finite G] [DiscreteTopology G] in
/-- **Condition (vi) for a join.** -/
theorem intersection_join (h : Ordinary X d) (h' : Ordinary Y d') (p q : PairJoin X Y) :
    ∃ r : PairJoin X Y, stabilizer G r = stabilizer G p ⊓ stabilizer G q := by
  have hl (x : X) : stabilizer G (PairJoin.inl X Y x) = stabilizer G x :=
    PairJoin.stabilizer_one _ zero_lt_one (lt_irrefl _)
  have hr (y : Y) : stabilizer G (PairJoin.inr X Y y) = stabilizer G y :=
    PairJoin.stabilizer_zero _ (lt_irrefl _) zero_lt_one
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have ht₀ : 0 < t := show (0 : ℝ) < 1 / 2 by norm_num
  have ht₁ : t < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have hm (x : X) (y : Y) : stabilizer G (PairJoin.mk' x y t) = stabilizer G x ⊓ stabilizer G y :=
    PairJoin.stabilizer_inner _ ht₀ ht₁
  rcases stabilizer_join (G := G) p with ⟨x, hp⟩ | ⟨y, hp⟩ | ⟨x, y, hp⟩ <;>
    rcases stabilizer_join (G := G) q with ⟨x', hq⟩ | ⟨y', hq⟩ | ⟨x', y', hq⟩ <;> rw [hp, hq]
  · obtain ⟨z, hz⟩ := h.intersection x x'
    exact ⟨_, (hl z).trans hz⟩
  · exact ⟨_, hm x y'⟩
  · obtain ⟨z, hz⟩ := h.intersection x x'
    exact ⟨_, (hm z y').trans (by rw [hz, inf_assoc])⟩
  · exact ⟨_, (hm x' y).trans (inf_comm _ _)⟩
  · obtain ⟨z, hz⟩ := h'.intersection y y'
    exact ⟨_, (hr z).trans hz⟩
  · obtain ⟨z, hz⟩ := h'.intersection y y'
    exact ⟨_, (hm x' z).trans (by rw [hz, inf_left_comm])⟩
  · obtain ⟨z, hz⟩ := h.intersection x x'
    exact ⟨_, (hm z y).trans (by rw [hz, inf_right_comm])⟩
  · obtain ⟨z, hz⟩ := h'.intersection y y'
    exact ⟨_, (hm x z).trans (by rw [hz, inf_assoc])⟩
  · obtain ⟨z, hz⟩ := h.intersection x x'
    obtain ⟨w, hw⟩ := h'.intersection y y'
    exact ⟨_, (hm z w).trans (by rw [hz, hw, inf_inf_inf_comm])⟩

end Isotropy

/-! ### Complexes of a finite group -/

section Complex

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The ordinary cells of a complex with `n`-skeleton the whole space have dimension at most
`n`. -/
theorem le_of_ordCell (K : GCWComplex.{u, u} G (univ : Set X)) {n m : ℕ}
    (hn : K.skeletonLT n = univ) (j : K.cell m) : m < n := by
  by_contra! h
  refine (K.cells m).charMap_notMem_base j (CubeDisk.center m)
    (by rw [CubeDisk.norm_center]; exact zero_lt_one) (K.skeletonLT_mono h ?_)
  rw [hn]
  trivial

/-- A finite complex has bounded skeleta. -/
theorem exists_skeletonLT_of_finite (K : GCWComplex.{u, u} G (univ : Set X))
    (h : Finite (Σ n, K.cell n)) : ∃ n, K.skeletonLT n = univ := by
  obtain ⟨N, hN⟩ := (finite_range (Sigma.fst : (Σ n, K.cell n) → ℕ)).bddAbove
  refine ⟨N + 1, eq_univ_of_forall fun x => ?_⟩
  have key : ∀ m, K.skeletonLT m ⊆ K.skeletonLT (N + 1) := fun m => by
    induction m with
    | zero => exact K.skeletonLT_mono (Nat.zero_le _)
    | succ m ih =>
      intro y hy
      by_cases hym : y ∈ K.skeletonLT m
      · exact ih hym
      · obtain ⟨j, -⟩ := (K.cells m).exists_eq y hy hym
        exact K.skeletonLT_mono (Nat.succ_le_succ (hN ⟨⟨m, j⟩, rfl⟩)) hy
  have hx : x ∈ ⋃ n, K.skeletonLT n := by rw [K.iUnion_skeletonLT]; trivial
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact key m hm

variable [DiscreteTopology G]

omit [DiscreteTopology G] in
/-- A complex which is finite if possible, and with bounded skeleta. -/
theorem Generalized.exists_complex {d : Subgroup G → ℕ} (h : Generalized X d) :
    ∃ (K : GCWComplex.{u, u} G (univ : Set X)) (n : ℕ), K.skeletonLT n = univ ∧
      (FiniteComplex G X → Finite K.Cells) := by
  by_cases hf : FiniteComplex G X
  · obtain ⟨K, hK⟩ := hf
    obtain ⟨n, hn⟩ := exists_skeletonLT_of_finite K hK
    exact ⟨K, n, hn, fun _ => hK⟩
  · obtain ⟨K, n, hn⟩ := h.bounded
    exact ⟨K, n + 1, hn, fun h => (hf h).elim⟩

theorem Generalized.t2Space {d : Subgroup G → ℕ} (h : Generalized X d) : T2Space X := by
  have := h.continuous
  obtain ⟨K, -⟩ := h.bounded
  have := K.t2Space
  exact (Homeomorph.Set.univ X).t2Space

variable [ContinuousSMul G X]

/-- The complex of a cellular action of finitely many cells is finite. -/
theorem finiteComplex_of_isCellularAction [T2Space X] [CWComplex (univ : Set X)]
    (h : IsCellularAction G (univ : Set X))
    [Finite (Σ n, RelCWComplex.cell (univ : Set X) n)] : FiniteComplex G X := by
  refine ⟨h.toGCWComplex, ?_⟩
  have : Finite (Σ n, (h.gCells n).ι) := Finite.of_surjective
    (fun p : Σ n, RelCWComplex.cell (univ : Set X) n =>
      (⟨p.1, Quotient.mk _ p.2⟩ : Σ n, (h.gCells n).ι)) (by
      rintro ⟨n, q⟩
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
      exact ⟨⟨n, i⟩, rfl⟩)
  choose e he using fun n => h.toGCWComplex.exists_cell_equiv (h.gCells n)
  exact Finite.of_equiv _ (Equiv.sigmaCongrRight e).symm

end Complex

/-! ### The join -/

section Dimension

open CellSystem

variable {G X Y : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] {S : CellSystem X} {R : CellSystem Y}

/-- Cells of the join in a fixed set. -/
theorem openCell_join_subset_fixedPoints_iff {H : Subgroup G} (a : S.Cell) (b : R.Cell) :
    (S.join R).openCell (.inr (.inr (a, b))) ⊆ fixedPoints H (PairJoin X Y) ↔
      S.openCell a ⊆ fixedPoints H X ∧ R.openCell b ⊆ fixedPoints H Y := by
  have hc {T : Type u} [TopologicalSpace T] (Q : CellSystem T) (c : Q.Cell) :
      (Q.openCell c).Nonempty :=
    ⟨_, CubeDisk.center _, by rw [mem_ofPred_eq, CubeDisk.norm_center]; exact zero_lt_one, rfl⟩
  rw [openCell_join]
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have ht₀ : 0 < t := show (0 : ℝ) < 1 / 2 by norm_num
  have ht₁ : t < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hc S a
    obtain ⟨y₀, hy₀⟩ := hc R b
    have key {x y} (hx : x ∈ S.openCell a) (hy : y ∈ R.openCell b) (g : H) :
        g.1 • x = x ∧ g.1 • y = y := by
      have := h (show PairJoin.mk' x y t ∈ _ from ⟨ht₀, ht₁, hx, hy⟩) g
      exact ⟨PairJoin.fst_congr this ht₀ ht₀, PairJoin.snd_congr this ht₁ ht₁⟩
    exact ⟨fun x hx g => (key hx hy₀ g).1, fun y hy g => (key hx₀ hy g).2⟩
  · rintro ⟨h, h'⟩ p ⟨_, _, ha, hb⟩ g
    exact PairJoin.smul_eq_iff.mpr ⟨fun _ => h ha g, fun _ => h' hb g⟩

theorem openCell_inl_subset_fixedPoints_iff {H : Subgroup G} (a : S.Cell) :
    (S.join R).openCell (.inl a) ⊆ fixedPoints H (PairJoin X Y) ↔
      S.openCell a ⊆ fixedPoints H X := by
  rw [openCell_join_inl, image_subset_iff]
  refine forall₂_congr fun x _ => forall_congr' fun g => ?_
  change g.1 • PairJoin.inl X Y x = _ ↔ _
  rw [← inl_smul]
  exact ⟨fun h => PairJoin.fst_congr h zero_lt_one zero_lt_one, fun h => congrArg _ h⟩

theorem openCell_inr_subset_fixedPoints_iff {H : Subgroup G} (b : R.Cell) :
    (S.join R).openCell (.inr (.inl b)) ⊆ fixedPoints H (PairJoin X Y) ↔
      R.openCell b ⊆ fixedPoints H Y := by
  rw [openCell_join_inr, image_subset_iff]
  refine forall₂_congr fun x _ => forall_congr' fun g => ?_
  change g.1 • PairJoin.inr X Y x = _ ↔ _
  rw [← inr_smul]
  exact ⟨fun h => PairJoin.snd_congr h zero_lt_one zero_lt_one, fun h => congrArg _ h⟩

/-- The maximal dimension of a cell in a fixed set, with the convention of II(10.1)(iv). -/
def CellDim (S : CellSystem X) (H : Subgroup G) (k : ℕ) : Prop :=
  (∀ c, S.openCell c ⊆ fixedPoints H X → S.dim c < k) ∧
    (k = 0 ∨ ∃ c, S.openCell c ⊆ fixedPoints H X ∧ S.dim c + 1 = k)

theorem CellDim.join {H : Subgroup G} {k l : ℕ} (h : CellDim S H k) (h' : CellDim R H l) :
    CellDim (S.join R) H (k + l) := by
  refine ⟨?_, ?_⟩
  · rintro (a | b | ⟨a, b⟩) hc
    · exact (h.1 a (openCell_inl_subset_fixedPoints_iff a |>.mp hc)).trans_le (Nat.le_add_right _ _)
    · exact (h'.1 b (openCell_inr_subset_fixedPoints_iff b |>.mp hc)).trans_le (Nat.le_add_left _ _)
    · obtain ⟨ha, hb⟩ := (openCell_join_subset_fixedPoints_iff a b).mp hc
      have := h.1 a ha
      have := h'.1 b hb
      change S.dim a + 1 + R.dim b < k + l
      omega
  · rcases h.2 with rfl | ⟨a, ha, rfl⟩ <;> rcases h'.2 with rfl | ⟨b, hb, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨.inr (.inl b), (openCell_inr_subset_fixedPoints_iff b).mpr hb,
        (Nat.zero_add _).symm⟩
    · exact .inr ⟨.inl a, (openCell_inl_subset_fixedPoints_iff a).mpr ha, rfl⟩
    · exact .inr ⟨.inr (.inr (a, b)), (openCell_join_subset_fixedPoints_iff a b).mpr ⟨ha, hb⟩, rfl⟩

/-- The expected dimension of a fixed set in terms of cells, from the case of upper bounds. -/
theorem hasExpectedDimension_iff_cellDim {T : Type*} [TopologicalSpace T] {H : Subgroup G}
    (h : ∀ k, HasCoveringDimLT T k ↔ ∀ c, S.openCell c ⊆ fixedPoints H X → S.dim c < k) (k : ℕ) :
    HomotopySphere.HasExpectedDimension T k ↔ CellDim S H k := by
  rw [HomotopySphere.hasExpectedDimension_iff]
  constructor
  · rintro ⟨hk, hm⟩
    refine ⟨(h k).mp hk, ?_⟩
    rcases k with - | k
    · exact .inl rfl
    have h' := hm k (Nat.lt_succ_self k)
    rw [h] at h'
    push Not at h'
    obtain ⟨c, hc, hkc⟩ := h'
    exact .inr ⟨c, hc, congrArg _ (le_antisymm (Nat.lt_succ_iff.mp ((h _).mp hk c hc)) hkc)⟩
  · rintro ⟨hk, hc⟩
    refine ⟨(h k).mpr hk, fun m hm hlt => ?_⟩
    rcases hc with rfl | ⟨c, hc, rfl⟩
    · exact Nat.not_lt_zero _ hm
    · exact absurd ((h m).mp hlt c hc) (Nat.lt_succ_iff.mp hm).not_gt

end Dimension

section Join

open CellSystem

variable {G X Y : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d d' : Subgroup G → ℕ}

omit [Finite G] in
theorem Geometric.cellDim (h : Geometric X d) [T2Space X] [CWComplex (univ : Set X)]
    (hX : IsCellularAction G (univ : Set X)) (H : Subgroup G) : CellDim (ofCW X) H (d H) := by
  have := h.continuous
  refine (hasExpectedDimension_iff_cellDim (fun k => ?_) _).mp (h.dimension H (isClosed_discrete _))
  rw [hX.hasCoveringDimLT_fixedPoints_iff]
  exact ⟨fun h c hc => h c.1 c.2 (openCell_ofCW X c ▸ hc),
    fun h n j hj => h ⟨n, j⟩ ((openCell_ofCW X ⟨n, j⟩).symm ▸ hj)⟩

/-- **II(10.5) for finite groups.** The join of two homotopy representations has the G-homotopy
type of a homotopy representation, in each version of the definition, and the dimension functions
are added. -/
theorem Generalized.exists_join (h : Generalized X d) (h' : Generalized Y d') :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction G Z),
      GHomotopyEquivalent G Z (PairJoin X Y) ∧ Generalized Z (d + d') ∧
      (Geometric X d → Geometric Y d' → Geometric Z (d + d')) ∧
      (Ordinary X d → Ordinary Y d' → Ordinary Z (d + d')) ∧
      (FiniteComplex G X → FiniteComplex G Y → FiniteComplex G Z) := by
  have := h.t2Space
  have := h'.t2Space
  have := h.continuous
  have := h'.continuous
  obtain ⟨K, n, hn, hK⟩ := h.exists_complex
  obtain ⟨L, m, hm, hL⟩ := h'.exists_complex
  let _ := K.toCWComplex
  let _ := L.toCWComplex
  have hS := isCellular_ofCW K.isCellularAction
  have hR := isCellular_ofCW L.isCellularAction
  let S := (ofCW X).join (ofCW Y)
  have hJ : S.IsCellular G := hS.join hR
  let _ : CWComplex (univ : Set S.Weak) := S.cwComplex
  have hW : IsCellularAction G (univ : Set S.Weak) := hJ.isCellularAction
  have := hJ.continuousConstSMul
  have hc : ContinuousSMul G S.Weak := ⟨continuous_prod_of_discrete_left.mpr fun g =>
    continuous_const_smul g⟩
  obtain ⟨f, hf, hfL⟩ := K.exists_locallyCompactMap hn
  obtain ⟨g, hg, hgL⟩ := L.exists_locallyCompactMap hm
  have he : GHomotopyEquivalent G S.Weak (PairJoin X Y) :=
    gHomotopyEquivalent_weak (compactFinite_ofCW X) (compactFinite_ofCW Y) hf hfL hg hgL
  have hd : HasDimensions S.Weak (d + d') :=
    he.hasDimensions (h.spheres.join h'.spheres)
  have hdimX (a : (ofCW X).Cell) : (ofCW X).dim a < n := by
    obtain ⟨k, j, -⟩ := a
    exact le_of_ordCell K hn j
  have hdimY (a : (ofCW Y).Cell) : (ofCW Y).dim a < m := by
    obtain ⟨k, j, -⟩ := a
    exact le_of_ordCell L hm j
  have hdim (c : S.Cell) : S.dim c < n + m := by
    rcases c with a | b | ⟨a, b⟩
    · exact (hdimX a).trans_le (Nat.le_add_right _ _)
    · exact (hdimY b).trans_le (Nat.le_add_left _ _)
    · have := hdimX a
      have := hdimY b
      change (ofCW X).dim a + 1 + (ofCW Y).dim b < n + m
      omega
  have hG : Generalized S.Weak (d + d') := by
    refine ⟨hc, ⟨hW.toGCWComplex, n + m, eq_univ_of_forall fun x => ?_⟩, toFinite _, hd⟩
    have hx : x ∈ (univ : Set S.Weak) := trivial
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set S.Weak))] at hx
    obtain ⟨k, j, hxj⟩ := mem_iUnion₂.mp hx
    exact RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_succ (j.2 ▸ hdim j.1).le)
      (RelCWComplex.openCell_subset_skeletonLT k j hxj)
  have hgeo (hX : Geometric X d) (hY : Geometric Y d') : Geometric S.Weak (d + d') := by
    refine ⟨hG, fun H _ => (hasExpectedDimension_iff_cellDim (S := S) (fun k => ?_) _).mpr
      ((hX.cellDim K.isCellularAction H).join (hY.cellDim L.isCellularAction H))⟩
    rw [hW.hasCoveringDimLT_fixedPoints_iff]
    exact ⟨fun h c hc => h _ ⟨c, rfl⟩ (S.openCell_cwComplex ⟨c, rfl⟩ ▸ hc),
      fun h k j hj => j.2 ▸ h j.1 (S.openCell_cwComplex j ▸ hj)⟩
  refine ⟨S.Weak, inferInstance, inferInstance, he, hG, hgeo, fun hX hY =>
    ⟨hgeo hX.toGeometric hY.toGeometric, fun x L _ hL => strict_join hX hY x L hL,
      intersection_join hX hY⟩, fun hX hY => ?_⟩
  have := hK hX
  have := hL hY
  have := K.finite_toCWComplex
  have := L.finite_toCWComplex
  have : Finite (ofCW X).Cell := RelCWComplex.finite_cells_of_finite
  have : Finite (ofCW Y).Cell := RelCWComplex.finite_cells_of_finite
  have : Finite S.Cell := inferInstanceAs (Finite (_ ⊕ _ ⊕ _ × _))
  have : Finite (Σ k, RelCWComplex.cell (univ : Set S.Weak) k) :=
    Finite.of_injective (fun c => c.2.1) (by
      rintro ⟨k, a, rfl⟩ ⟨l, b, rfl⟩ hab
      obtain rfl : a = b := hab
      rfl)
  exact finiteComplex_of_isCellularAction hW

end Join

end TopComb.HomotopyRep
