module

public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Order.FixedPoints
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Distance `k`-sectors

K. Imai, A. Kawamura, J. Matoušek, D. Reem and T. Tokuyama, *Distance k-sectors exist*, Comput.
Geom. 43 (2010), 713–720, arXiv:0912.4164. The bisector of two nonempty sets `X` and `Y` in a metric
space is the set of the points with the same distance to `X` and to `Y` (`bisector`). A *distance
`k`-sector* of `P` and `Q` is a tuple `(C₁, …, Cₖ₋₁)` of nonempty sets such that `Cᵢ` is the
bisector of `Cᵢ₋₁` and `Cᵢ₊₁` for all `i`, where `C₀ = P` and `Cₖ = Q` (`IsDistanceSector`).

* `exists_isDistanceSector` (Main Theorem): two disjoint nonempty closed sets in a proper geodesic
  metric space have a `k`-sector. The case of Euclidean spaces is
  `exists_isDistanceSector_euclideanSpace`.
* `exists_isGradation` (Proposition 1): two nonempty sets in a metric space have a `k`-gradation,
  that is, there are sets with `Rᵢ = dom(Rᵢ₋₁, Sᵢ₊₁)` and `Sᵢ = dom(Sᵢ₊₁, Rᵢ₋₁)`, where `R₀ = P`,
  `Sₖ = Q`, and `dom(X, Y)` is the set of the points that are not closer to `Y` than to `X`
  (`IsGradation`, `dominanceRegion`). The proof uses the fixed point theorem of Knaster and Tarski.
* `isDistanceSector_iff_exists_isGradation` (Proposition 2): for disjoint nonempty closed sets in a
  proper geodesic metric space, the `k`-sectors are the tuples `Cᵢ = Rᵢ ∩ Sᵢ` for the
  `k`-gradations.
* `not_exists_isDistanceSector_three`: a metric space in which there is no `3`-sector of two
  disjoint nonempty closed sets.

The tuples are given as functions on `ℕ`, of which only the values at the indices `0, …, k` are
used.
-/

@[expose] public section

noncomputable section

open Set Metric TauCeti

namespace TopComb.DistanceSectors

section PseudoEMetric

variable {M : Type*} [PseudoEMetricSpace M]

/-- The *dominance region* of `X` over `Y`: the points whose distance to `X` is at most the distance
to `Y`. See `mem_dominanceRegion_iff` for the form with real distances. -/
def dominanceRegion (X Y : Set M) : Set M := {z | infEDist z X ≤ infEDist z Y}

/-- The *bisector* of `X` and `Y`: the points with the same distance to `X` and to `Y`. See
`mem_bisector_iff` for the form with real distances. -/
def bisector (X Y : Set M) : Set M := {z | infEDist z X = infEDist z Y}

theorem bisector_comm (X Y : Set M) : bisector X Y = bisector Y X := by
  ext z
  exact eq_comm

theorem dominanceRegion_inter (X Y : Set M) :
    dominanceRegion X Y ∩ dominanceRegion Y X = bisector X Y := by
  ext z
  exact (le_antisymm_iff (a := infEDist z X)).symm

theorem bisector_subset (X Y : Set M) : bisector X Y ⊆ dominanceRegion X Y := fun _ h => le_of_eq h

theorem dominanceRegion_union (X Y : Set M) : dominanceRegion X Y ∪ dominanceRegion Y X = univ :=
  eq_univ_of_forall fun z => (le_total (infEDist z X) (infEDist z Y) : _ ∨ _)

theorem mem_dominanceRegion_of_notMem {X Y : Set M} {z : M} (h : z ∉ dominanceRegion X Y) :
    z ∈ dominanceRegion Y X := (not_le.1 h : infEDist z Y < infEDist z X).le

theorem subset_dominanceRegion (X Y : Set M) : X ⊆ dominanceRegion X Y := fun z hz => by
  change infEDist z X ≤ infEDist z Y
  rw [infEDist_zero_of_mem hz]
  exact zero_le

theorem dominanceRegion_mono {X X' Y Y' : Set M} (hX : X ⊆ X') (hY : Y' ⊆ Y) :
    dominanceRegion X Y ⊆ dominanceRegion X' Y' := fun _ h =>
  (infEDist_anti hX).trans (le_trans h (infEDist_anti hY))

theorem isClosed_dominanceRegion (X Y : Set M) : IsClosed (dominanceRegion X Y) :=
  isClosed_le continuous_infEDist continuous_infEDist

theorem isClosed_bisector (X Y : Set M) : IsClosed (bisector X Y) :=
  isClosed_eq continuous_infEDist continuous_infEDist

/-- A point of `Y` in the dominance region of a closed set `X` over `Y` belongs to `X`. -/
theorem mem_of_mem_dominanceRegion {X Y : Set M} (hX : IsClosed X) {z : M}
    (h : z ∈ dominanceRegion X Y) (hz : z ∈ Y) : z ∈ X := by
  rw [mem_iff_infEDist_zero_of_closed hX, ← nonpos_iff_eq_zero, ← infEDist_zero_of_mem hz]
  exact h

/-- A tuple `(C₁, …, Cₖ₋₁)` of nonempty sets is a *distance `k`-sector* of `P` and `Q` if `Cᵢ` is
the bisector of `Cᵢ₋₁` and `Cᵢ₊₁` for `i = 1, …, k - 1`, where `C₀ = P` and `Cₖ = Q`. -/
structure IsDistanceSector (k : ℕ) (P Q : Set M) (C : ℕ → Set M) : Prop where
  zero : C 0 = P
  last : C k = Q
  nonempty : ∀ i, i + 1 < k → (C (i + 1)).Nonempty
  eq_bisector : ∀ i, i + 1 < k → C (i + 1) = bisector (C i) (C (i + 2))

/-- A tuple `(Rᵢ, Sᵢ)`, `i = 1, …, k - 1`, of pairs of sets is a *`k`-gradation* between `P` and `Q`
if `Rᵢ = dom(Rᵢ₋₁, Sᵢ₊₁)` and `Sᵢ = dom(Sᵢ₊₁, Rᵢ₋₁)`, where `R₀ = P` and `Sₖ = Q`. -/
structure IsGradation (k : ℕ) (P Q : Set M) (R S : ℕ → Set M) : Prop where
  zero : R 0 = P
  last : S k = Q
  left_eq : ∀ i, i + 1 < k → R (i + 1) = dominanceRegion (R i) (S (i + 2))
  right_eq : ∀ i, i + 1 < k → S (i + 1) = dominanceRegion (S (i + 2)) (R i)

/-- The map on tuples of pairs of sets whose fixed points are the gradations. -/
def gradationStep (k : ℕ) (P Q : Set M) (A : (ℕ → Set M) × (ℕ → Set M)) :
    (ℕ → Set M) × (ℕ → Set M) :=
  (fun i => if i = 0 then P else dominanceRegion (A.1 (i - 1)) (A.2 (i + 1)),
    fun i => if k ≤ i then Q else dominanceRegion (A.2 (i + 1)) (A.1 (i - 1)))

theorem gradationStep_mono (k : ℕ) (P Q : Set M) {A B : (ℕ → Set M) × (ℕ → Set M)}
    (h1 : ∀ i, A.1 i ⊆ B.1 i) (h2 : ∀ i, B.2 i ⊆ A.2 i) (i : ℕ) :
    (gradationStep k P Q A).1 i ⊆ (gradationStep k P Q B).1 i ∧
      (gradationStep k P Q B).2 i ⊆ (gradationStep k P Q A).2 i := by
  refine ⟨?_, ?_⟩
  · simp only [gradationStep]
    split_ifs
    · exact subset_rfl
    · exact dominanceRegion_mono (h1 _) (h2 _)
  · simp only [gradationStep]
    split_ifs
    · exact subset_rfl
    · exact dominanceRegion_mono (h2 _) (h1 _)

/-- **Existence of gradations** (Proposition 1 of K. Imai, A. Kawamura, J. Matoušek, D. Reem and
T. Tokuyama, arXiv:0912.4164): between two sets in a metric space there is a `k`-gradation. -/
theorem exists_isGradation (k : ℕ) (P Q : Set M) :
    ∃ R S : ℕ → Set M, IsGradation k P Q R S := by
  let F : (ℕ → Set M) × (ℕ → Set M)ᵒᵈ →o (ℕ → Set M) × (ℕ → Set M)ᵒᵈ :=
    { toFun := fun A => ((gradationStep k P Q (A.1, OrderDual.ofDual A.2)).1,
        OrderDual.toDual (gradationStep k P Q (A.1, OrderDual.ofDual A.2)).2)
      monotone' := fun A B h => ⟨fun i => (gradationStep_mono k P Q h.1 h.2 i).1,
        fun i => (gradationStep_mono k P Q h.1 h.2 i).2⟩ }
  have h := F.map_lfp
  generalize F.lfp = A at h
  have h1 : (gradationStep k P Q (A.1, OrderDual.ofDual A.2)).1 = A.1 := congrArg Prod.fst h
  have h2 : (gradationStep k P Q (A.1, OrderDual.ofDual A.2)).2 = OrderDual.ofDual A.2 :=
    congrArg Prod.snd h
  refine ⟨A.1, OrderDual.ofDual A.2, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← congrFun h1 0]
    simp [gradationStep]
  · rw [← congrFun h2 k]
    simp [gradationStep]
  · conv_lhs => rw [← congrFun h1 (i + 1)]
    simp [gradationStep]
  · conv_lhs => rw [← congrFun h2 (i + 1)]
    simp [gradationStep, hi]

namespace IsGradation

variable {k : ℕ} {P Q : Set M} {R S : ℕ → Set M}

theorem left_subset (h : IsGradation k P Q R S) {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    R i ⊆ R j := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rw [h.left_eq j hj]
    exact subset_dominanceRegion _ _

theorem right_subset (h : IsGradation k P Q R S) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ k) :
    S j ⊆ S i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
    refine Subset.trans ?_ (ih (by omega))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij)
    rw [h.right_eq j (by omega)]
    exact subset_dominanceRegion _ _

theorem isClosed_left (h : IsGradation k P Q R S) (hP : IsClosed P) {i : ℕ} (hi : i < k) :
    IsClosed (R i) := by
  obtain _ | i := i
  · rwa [h.zero]
  · rw [h.left_eq i hi]
    exact isClosed_dominanceRegion _ _

theorem isClosed_right (h : IsGradation k P Q R S) (hQ : IsClosed Q) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) : IsClosed (S i) := by
  rcases hik.eq_or_lt with rfl | hik
  · rwa [h.last]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [h.right_eq i hik]
    exact isClosed_dominanceRegion _ _

/-- For disjoint closed sets the sets `Rᵢ` and `Sⱼ` of a gradation are disjoint if `i < j`. -/
theorem disjoint (h : IsGradation k P Q R S) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : Disjoint P Q) {i j : ℕ} (hij : i < j) (hj : j ≤ k) : Disjoint (R i) (S j) := by
  rw [Set.disjoint_left]
  intro a hai haj
  have h1 : a ∈ P := by
    induction i with
    | zero => rwa [← h.zero]
    | succ i ih =>
      refine ih (by omega) ?_
      rw [h.left_eq i (by omega)] at hai
      exact mem_of_mem_dominanceRegion (h.isClosed_left hP (by omega)) hai
        (h.right_subset (by omega) hij hj haj)
  have h2 : ∀ m, j + m ≤ k → a ∈ S (j + m) := by
    intro m
    induction m with
    | zero => exact fun _ => haj
    | succ m ih =>
      intro hm
      have h3 := ih (by omega)
      obtain ⟨l, hl⟩ : ∃ l, j + m = l + 1 := ⟨j + m - 1, by omega⟩
      rw [hl, h.right_eq l (by omega)] at h3
      have h4 := mem_of_mem_dominanceRegion (h.isClosed_right hQ (by omega) (by omega)) h3
        (h.left_subset (Nat.zero_le l) (by omega) (h.zero.symm ▸ h1))
      rwa [show j + (m + 1) = l + 2 by omega]
  have h3 := h2 (k - j) (by omega)
  rw [Nat.add_sub_cancel' hj, h.last] at h3
  exact Set.disjoint_left.1 hPQ h1 h3

end IsGradation

/-- The sets of a distance sector of closed sets are closed. -/
theorem IsDistanceSector.isClosed {k : ℕ} {P Q : Set M} {C : ℕ → Set M}
    (h : IsDistanceSector k P Q C) (hP : IsClosed P) (hQ : IsClosed Q) {i : ℕ} (hi : i ≤ k) :
    IsClosed (C i) := by
  obtain _ | i := i
  · rwa [h.zero]
  rcases hi.eq_or_lt with rfl | hi
  · rwa [h.last]
  · rw [h.eq_bisector i hi]
    exact isClosed_bisector _ _

/-- The sets `Cᵢ` and `Cᵢ₊₂` of a distance sector of disjoint closed sets are disjoint. -/
theorem IsDistanceSector.disjoint {k : ℕ} {P Q : Set M} {C : ℕ → Set M}
    (h : IsDistanceSector k P Q C) (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    {i : ℕ} (hi : i + 2 ≤ k) : Disjoint (C i) (C (i + 2)) := by
  rw [Set.disjoint_left]
  intro a hai hai2
  have h0 : a ∈ C (i + 1) := by
    rw [h.eq_bisector i (by omega)]
    change infEDist a _ = infEDist a _
    rw [infEDist_zero_of_mem hai, infEDist_zero_of_mem hai2]
  have h1 : a ∈ P := by
    have : a ∈ C i ∧ a ∈ C (i + 1) := ⟨hai, h0⟩
    clear hai hai2 h0
    induction i with
    | zero => rw [← h.zero]; exact this.1
    | succ i ih =>
      refine ih (by omega) ⟨?_, this.1⟩
      have h1 := this.1
      rw [h.eq_bisector i (by omega)] at h1
      exact mem_of_mem_dominanceRegion (h.isClosed hP hQ (by omega)) (bisector_subset _ _ h1) this.2
  have h2 : ∀ m, i + 1 + m + 1 ≤ k → a ∈ C (i + 1 + m) ∧ a ∈ C (i + 1 + m + 1) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨h0, hai2⟩
    | succ m ih =>
      intro hm
      obtain ⟨h3, h4⟩ := ih (by omega)
      refine ⟨h4, ?_⟩
      have h5 := h4
      rw [h.eq_bisector _ (by omega), bisector_comm] at h5
      exact mem_of_mem_dominanceRegion (h.isClosed hP hQ (by omega)) (bisector_subset _ _ h5) h3
  have h3 := (h2 (k - i - 2) (by omega)).2
  rw [show i + 1 + (k - i - 2) + 1 = k by omega, h.last] at h3
  exact Set.disjoint_left.1 hPQ h1 h3

end PseudoEMetric

/-! ### Geodesic spaces -/

section Geodesic

variable {M : Type*} [MetricSpace M]

/-- The dominance region of nonempty sets, with real distances. -/
theorem mem_dominanceRegion_iff {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) {z : M} :
    z ∈ dominanceRegion X Y ↔ infDist z X ≤ infDist z Y :=
  (ENNReal.toReal_le_toReal (infEDist_ne_top hX) (infEDist_ne_top hY)).symm

/-- The bisector of nonempty sets, with real distances. -/
theorem mem_bisector_iff {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) {z : M} :
    z ∈ bisector X Y ↔ infDist z X = infDist z Y :=
  (ENNReal.toReal_eq_toReal_iff' (infEDist_ne_top hX) (infEDist_ne_top hY)).symm

/-- A geodesic from the dominance region of `X` over `Y` to the dominance region of `Y` over `X`
crosses the bisector. -/
theorem exists_mem_bisector_dist_add_dist [IsGeodesicSpace M] {X Y : Set M} (hX : X.Nonempty)
    (hY : Y.Nonempty) {a b : M} (ha : a ∈ dominanceRegion X Y) (hb : b ∈ dominanceRegion Y X) :
    ∃ c ∈ bisector X Y, dist a c + dist c b = dist a b := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  rw [mem_dominanceRegion_iff hX hY] at ha
  rw [mem_dominanceRegion_iff hY hX] at hb
  have hcont : ContinuousOn (fun t => infDist (γ t) X - infDist (γ t) Y) (Icc 0 1) :=
    ((continuous_infDist_pt X).comp_continuousOn hγ.continuousOn).sub
      ((continuous_infDist_pt Y).comp_continuousOn hγ.continuousOn)
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc zero_le_one hcont
    (show (0 : ℝ) ∈ Icc _ _ by
      simp only [hγ.source, hγ.target]
      exact ⟨by linarith, by linarith⟩)
  refine ⟨γ t, (mem_bisector_iff hX hY).2 (sub_eq_zero.1 h0), ?_⟩
  rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
  ring

/-- In a geodesic space the bisector of two nonempty sets is nonempty. -/
theorem nonempty_bisector [IsGeodesicSpace M] {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (bisector X Y).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  obtain ⟨c, hc, -⟩ := exists_mem_bisector_dist_add_dist ⟨x, hx⟩ ⟨y, hy⟩
    (subset_dominanceRegion X Y hx) (subset_dominanceRegion Y X hy)
  exact ⟨c, hc⟩

theorem infDist_bisector_eq [IsGeodesicSpace M] {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty)
    {a : M} (ha : a ∉ dominanceRegion X Y) :
    infDist a (bisector X Y) = infDist a (dominanceRegion X Y) := by
  refine le_antisymm ?_ (infDist_le_infDist_of_subset (bisector_subset X Y)
    (nonempty_bisector hX hY))
  refine (le_infDist (hX.mono (subset_dominanceRegion X Y))).2 fun d hd => ?_
  obtain ⟨c, hc, h⟩ := exists_mem_bisector_dist_add_dist hY hX (mem_dominanceRegion_of_notMem ha) hd
  rw [bisector_comm] at hc
  exact (infDist_le_dist_of_mem hc).trans (by linarith [dist_nonneg (x := c) (y := d)])

theorem infDist_bisector_lt [IsGeodesicSpace M] [ProperSpace M] {X Y Z : Set M} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hZ : Z.Nonempty) (hZc : IsClosed Z) (hd : Disjoint (dominanceRegion X Y) Z)
    {a : M} (ha : a ∈ dominanceRegion X Y) : infDist a (bisector X Y) < infDist a Z := by
  obtain ⟨z, hz, h1⟩ := hZc.exists_infDist_eq_dist hZ a
  have hzD : z ∉ dominanceRegion X Y := fun h => Set.disjoint_left.1 hd h hz
  obtain ⟨c, hc, h2⟩ := exists_mem_bisector_dist_add_dist hX hY ha
    (mem_dominanceRegion_of_notMem hzD)
  have hcz : 0 < dist c z := dist_pos.2 fun h => hzD (h ▸ bisector_subset X Y hc)
  rw [h1]
  linarith [infDist_le_dist_of_mem hc (x := a)]

/-- The dominance region `D = dom(X, Y)` can be replaced by the bisector of `X` and `Y` in the
dominance regions and the bisector with a closed set `Z` that is disjoint from `D` (Lemma 3). -/
theorem dominanceRegion_bisector_eq [IsGeodesicSpace M] [ProperSpace M] {X Y Z : Set M}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) (hZc : IsClosed Z)
    (hd : Disjoint (dominanceRegion X Y) Z) :
    dominanceRegion (dominanceRegion X Y) Z = dominanceRegion (bisector X Y) Z ∧
      dominanceRegion Z (dominanceRegion X Y) = dominanceRegion Z (bisector X Y) := by
  have hD : (dominanceRegion X Y).Nonempty := hX.mono (subset_dominanceRegion X Y)
  have hC := nonempty_bisector hX hY
  refine ⟨?_, ?_⟩ <;> ext a
  · rw [mem_dominanceRegion_iff hD hZ, mem_dominanceRegion_iff hC hZ]
    by_cases ha : a ∈ dominanceRegion X Y
    · refine iff_of_true ?_ (infDist_bisector_lt hX hY hZ hZc hd ha).le
      rw [infDist_zero_of_mem ha]
      exact infDist_nonneg
    · rw [infDist_bisector_eq hX hY ha]
  · rw [mem_dominanceRegion_iff hZ hD, mem_dominanceRegion_iff hZ hC]
    by_cases ha : a ∈ dominanceRegion X Y
    · have h1 := infDist_bisector_lt hX hY hZ hZc hd ha
      refine iff_of_false ?_ h1.not_ge
      rw [infDist_zero_of_mem ha, not_le]
      exact infDist_nonneg.trans_lt h1
    · rw [infDist_bisector_eq hX hY ha]

/-- The set `C` is equal to `D`, or it is the bisector of two nonempty sets and `D` is the dominance
region. -/
def IsRim (D C : Set M) : Prop :=
  D = C ∨ ∃ X Y : Set M, X.Nonempty ∧ Y.Nonempty ∧ D = dominanceRegion X Y ∧ C = bisector X Y

theorem IsRim.subset {D C : Set M} (h : IsRim D C) : C ⊆ D := by
  rcases h with rfl | ⟨X, Y, -, -, rfl, rfl⟩
  · exact subset_rfl
  · exact bisector_subset X Y

theorem IsRim.dominanceRegion_eq [IsGeodesicSpace M] [ProperSpace M] {D C Z : Set M}
    (h : IsRim D C) (hZ : Z.Nonempty) (hZc : IsClosed Z) (hd : Disjoint D Z) :
    dominanceRegion D Z = dominanceRegion C Z ∧ dominanceRegion Z D = dominanceRegion Z C := by
  rcases h with rfl | ⟨X, Y, hX, hY, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact dominanceRegion_bisector_eq hX hY hZ hZc hd

theorem IsRim.dominanceRegion_eq₂ [IsGeodesicSpace M] [ProperSpace M] {D C E B : Set M}
    (h : IsRim D C) (h' : IsRim E B) (hC : C.Nonempty) (hCc : IsClosed C) (hE : E.Nonempty)
    (hEc : IsClosed E) (hd : Disjoint D E) :
    dominanceRegion D E = dominanceRegion C B ∧ dominanceRegion E D = dominanceRegion B C := by
  have h1 := h.dominanceRegion_eq hE hEc hd
  have h2 := h'.dominanceRegion_eq hC hCc (hd.symm.mono_right h.subset)
  exact ⟨h1.1.trans h2.2, h1.2.trans h2.1⟩

variable [IsGeodesicSpace M] [ProperSpace M] {k : ℕ} {P Q : Set M}

/-- The intersections `Cᵢ = Rᵢ ∩ Sᵢ` for a gradation form a distance sector. -/
theorem IsGradation.isDistanceSector {R S C : ℕ → Set M} (h : IsGradation k P Q R S)
    (hP : IsClosed P) (hQ : IsClosed Q) (hP0 : P.Nonempty) (hQ0 : Q.Nonempty)
    (hPQ : Disjoint P Q) (h0 : C 0 = P) (hk : C k = Q)
    (hC : ∀ i, i + 1 < k → C (i + 1) = R (i + 1) ∩ S (i + 1)) : IsDistanceSector k P Q C := by
  have hR : ∀ i, i < k → (R i).Nonempty := fun i hi =>
    (h.zero.symm ▸ hP0).mono (h.left_subset (Nat.zero_le i) hi)
  have hS : ∀ i, 1 ≤ i → i ≤ k → (S i).Nonempty := fun i hi hik =>
    (h.last.symm ▸ hQ0).mono (h.right_subset hi hik le_rfl)
  have hbis : ∀ i, i + 1 < k → C (i + 1) = bisector (R i) (S (i + 2)) := fun i hi => by
    rw [hC i hi, h.left_eq i hi, h.right_eq i hi, dominanceRegion_inter]
  have hCn : ∀ i, i + 1 < k → (C (i + 1)).Nonempty := fun i hi => by
    rw [hbis i hi]
    exact nonempty_bisector (hR i (by omega)) (hS _ (by omega) (by omega))
  refine ⟨h0, hk, hCn, fun i hi => ?_⟩
  have h1 : IsRim (R i) (C i) := by
    obtain _ | i := i
    · exact .inl (h.zero.trans h0.symm)
    · exact .inr ⟨_, _, hR i (by omega), hS (i + 2) (by omega) (by omega), h.left_eq i (by omega),
        hbis i (by omega)⟩
  have h2 : IsRim (S (i + 2)) (C (i + 2)) := by
    rcases (show i + 2 ≤ k by omega).eq_or_lt with h2 | h2
    · exact .inl (by rw [h2, h.last, hk])
    · exact .inr ⟨_, _, hS (i + 3) (by omega) (by omega), hR (i + 1) (by omega),
        h.right_eq (i + 1) h2, by rw [hbis (i + 1) h2, bisector_comm]⟩
  have h3 := h1.dominanceRegion_eq₂ h2 (by
      obtain _ | i := i
      · rwa [h0]
      · exact hCn i (by omega)) (by
      obtain _ | i := i
      · rwa [h0]
      · rw [hbis i (by omega)]
        exact isClosed_bisector _ _) (hS _ (by omega) (by omega))
    (h.isClosed_right hQ (by omega) (by omega)) (h.disjoint hP hQ hPQ (by omega) (by omega))
  rw [hbis i hi, ← dominanceRegion_inter, h3.1, h3.2, dominanceRegion_inter]

/-- A distance sector is given by a gradation. -/
theorem IsDistanceSector.exists_isGradation_inter_eq {C : ℕ → Set M} (h : IsDistanceSector k P Q C)
    (hk : 1 ≤ k) (hP : IsClosed P) (hQ : IsClosed Q) (hP0 : P.Nonempty) (hQ0 : Q.Nonempty)
    (hPQ : Disjoint P Q) : ∃ R S : ℕ → Set M, IsGradation k P Q R S ∧
      ∀ i, i + 1 < k → C (i + 1) = R (i + 1) ∩ S (i + 1) := by
  have hCc : ∀ i, i ≤ k → IsClosed (C i) := fun i hi => h.isClosed hP hQ hi
  have hCn : ∀ i, i ≤ k → (C i).Nonempty := fun i hi => by
    obtain _ | i := i
    · rwa [h.zero]
    rcases hi.eq_or_lt with h1 | h1
    · rwa [h1, h.last]
    · exact h.nonempty i h1
  let R : ℕ → Set M := fun i => if i = 0 then P else dominanceRegion (C (i - 1)) (C (i + 1))
  let S : ℕ → Set M := fun i => if i = k then Q else dominanceRegion (C (i + 1)) (C (i - 1))
  have hR0 : R 0 = P := by simp [R]
  have hSk : S k = Q := by simp [S]
  have hR : ∀ i, R (i + 1) = dominanceRegion (C i) (C (i + 2)) := fun i => by simp [R]
  have hS : ∀ i, i + 1 < k → S (i + 1) = dominanceRegion (C (i + 2)) (C i) := fun i hi => by
    simp [S, hi.ne]
  -- the sets `Rᵢ` and `Sᵢ₊₁` are disjoint
  have hdisj : ∀ i, i < k → Disjoint (R i) (S (i + 1)) := by
    intro i hi
    rw [Set.disjoint_left]
    obtain _ | i := i
    · rw [hR0]
      intro a ha haS
      rcases (show 1 ≤ k by omega).eq_or_lt with h1 | h1
      · rw [zero_add, h1, hSk] at haS
        exact Set.disjoint_left.1 hPQ ha haS
      · rw [hS 0 h1, h.zero] at haS
        refine Set.disjoint_left.1 (h.disjoint hP hQ hPQ (i := 0) (by omega)) (h.zero.symm ▸ ha) ?_
        exact mem_of_mem_dominanceRegion (hCc _ (by omega)) haS ha
    rcases (show i + 2 ≤ k by omega).eq_or_lt with h1 | h1
    · rw [hR, show i + 1 + 1 = k from h1, hSk]
      intro a haR ha
      refine Set.disjoint_left.1 (h.disjoint hP hQ hPQ (i := i) (by omega))
        (mem_of_mem_dominanceRegion (hCc i (by omega)) haR (h.last.symm ▸ ha)) ?_
      rw [show i + 2 = k from h1, h.last]
      exact ha
    · rw [hR, hS (i + 1) h1, ← Set.disjoint_left, Set.disjoint_iff_inter_eq_empty]
      set A := dominanceRegion (C i) (C (i + 2)) ∩ dominanceRegion (C (i + 1 + 2)) (C (i + 1))
        with hA
      have hA1 : Disjoint A (C (i + 1)) := Set.disjoint_left.2 fun a ha ha1 =>
        Set.disjoint_left.1 (h.disjoint hP hQ hPQ (i := i + 1) (by omega)) ha1
          (mem_of_mem_dominanceRegion (hCc _ (by omega)) ha.2 ha1)
      have hA2 : Disjoint A (C (i + 2)) := Set.disjoint_left.2 fun a ha ha1 =>
        Set.disjoint_left.1 (h.disjoint hP hQ hPQ (i := i) (by omega))
          (mem_of_mem_dominanceRegion (hCc _ (by omega)) ha.1 ha1) ha1
      have hopen : IsOpen A := by
        have : A = {z | infEDist z (C i) < infEDist z (C (i + 2))} ∩
            {z | infEDist z (C (i + 1 + 2)) < infEDist z (C (i + 1))} := by
          refine Subset.antisymm (fun a ha =>
            ⟨lt_of_le_of_ne (show infEDist a _ ≤ infEDist a _ from ha.1) fun h2 => ?_,
              lt_of_le_of_ne (show infEDist a _ ≤ infEDist a _ from ha.2) fun h2 => ?_⟩) fun a ha =>
            ⟨(show infEDist a _ < infEDist a _ from ha.1).le,
              (show infEDist a _ < infEDist a _ from ha.2).le⟩
          · refine Set.disjoint_left.1 hA1 ha ?_
            rw [h.eq_bisector i (by omega)]
            exact h2
          · refine Set.disjoint_left.1 hA2 ha ?_
            rw [h.eq_bisector (i + 1) (by omega)]
            exact h2.symm
        rw [this]
        exact (isOpen_lt continuous_infEDist continuous_infEDist).inter
          (isOpen_lt continuous_infEDist continuous_infEDist)
      have : Nonempty M := ⟨hP0.some⟩
      have : PathConnectedSpace M := IsLengthSpace.pathConnectedSpace
      by_contra hne
      have huniv := IsClopen.eq_univ (s := A) ⟨(isClosed_dominanceRegion _ _).inter
        (isClosed_dominanceRegion _ _), hopen⟩ (nonempty_iff_ne_empty.2 hne)
      obtain ⟨c, hc⟩ := hCn (i + 1) (by omega)
      exact Set.disjoint_left.1 hA1 (huniv ▸ mem_univ c) hc
  have hRsub : ∀ i, i + 1 < k → R i ⊆ R (i + 1) := fun i hi a ha => by
    have h1 := Set.disjoint_left.1 (hdisj i (by omega)) ha
    rw [hS i hi] at h1
    rw [hR]
    exact mem_dominanceRegion_of_notMem h1
  have hdisj2 : ∀ i, i + 1 < k → Disjoint (R i) (S (i + 2)) := fun i hi =>
    (hdisj (i + 1) hi).mono_left (hRsub i hi)
  have hSc : ∀ i, i ≤ k → IsClosed (S i) := fun i hi => by
    simp only [S]
    split_ifs
    · exact hQ
    · exact isClosed_dominanceRegion _ _
  have hSn : ∀ i, i + 1 ≤ k → (S (i + 1)).Nonempty := fun i hi => by
    rcases hi.eq_or_lt with h1 | h1
    · rwa [h1, hSk]
    · rw [hS i h1]
      exact (hCn _ (by omega)).mono (subset_dominanceRegion _ _)
  have key : ∀ i, i + 1 < k →
      dominanceRegion (R i) (S (i + 2)) = dominanceRegion (C i) (C (i + 2)) ∧
      dominanceRegion (S (i + 2)) (R i) = dominanceRegion (C (i + 2)) (C i) := by
    intro i hi
    have h1 : IsRim (R i) (C i) := by
      obtain _ | i := i
      · exact .inl (hR0.trans h.zero.symm)
      · exact .inr ⟨_, _, hCn i (by omega), hCn (i + 2) (by omega), hR i,
          h.eq_bisector i (by omega)⟩
    have h2 : IsRim (S (i + 2)) (C (i + 2)) := by
      rcases (show i + 2 ≤ k by omega).eq_or_lt with h2 | h2
      · exact .inl (by rw [h2, hSk, h.last])
      · exact .inr ⟨_, _, hCn (i + 1 + 2) (by omega), hCn (i + 1) (by omega), hS (i + 1) h2,
          by rw [bisector_comm]; exact h.eq_bisector (i + 1) h2⟩
    exact h1.dominanceRegion_eq₂ h2 (hCn i (by omega)) (hCc i (by omega)) (hSn (i + 1) (by omega))
      (hSc _ (by omega)) (hdisj2 i hi)
  refine ⟨R, S, ⟨hR0, hSk, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [(key i hi).1, hR]
  · rw [(key i hi).2, hS i hi]
  · rw [hR, hS i hi, dominanceRegion_inter, h.eq_bisector i hi]

/-- **Sectors and gradations** (Proposition 2 of K. Imai, A. Kawamura, J. Matoušek, D. Reem and
T. Tokuyama, arXiv:0912.4164). Let `P` and `Q` be disjoint nonempty closed sets in a proper geodesic
metric space. A tuple `(C₁, …, Cₖ₋₁)` is a `k`-sector of `P` and `Q` if and only if there is a
`k`-gradation `(Rᵢ, Sᵢ)` between `P` and `Q` with `Cᵢ = Rᵢ ∩ Sᵢ` for all `i`. -/
theorem isDistanceSector_iff_exists_isGradation (hk : 1 ≤ k) (hP : IsClosed P) (hQ : IsClosed Q)
    (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) (hPQ : Disjoint P Q) {C : ℕ → Set M} (h0 : C 0 = P)
    (hCk : C k = Q) : IsDistanceSector k P Q C ↔ ∃ R S : ℕ → Set M, IsGradation k P Q R S ∧
      ∀ i, i + 1 < k → C (i + 1) = R (i + 1) ∩ S (i + 1) :=
  ⟨fun h => h.exists_isGradation_inter_eq hk hP hQ hP0 hQ0 hPQ,
    fun ⟨_, _, h, hC⟩ => h.isDistanceSector hP hQ hP0 hQ0 hPQ h0 hCk hC⟩

/-- **Distance `k`-sectors exist** (Main Theorem of K. Imai, A. Kawamura, J. Matoušek, D. Reem and
T. Tokuyama, arXiv:0912.4164): two disjoint nonempty closed sets in a proper geodesic metric space
have a `k`-sector. -/
theorem exists_isDistanceSector (hk : 1 ≤ k) (hP : IsClosed P) (hQ : IsClosed Q)
    (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) (hPQ : Disjoint P Q) :
    ∃ C : ℕ → Set M, IsDistanceSector k P Q C := by
  obtain ⟨R, S, h⟩ := exists_isGradation k P Q
  refine ⟨fun i => if i = 0 then P else if i = k then Q else R i ∩ S i,
    h.isDistanceSector hP hQ hP0 hQ0 hPQ (by simp) ?_ fun i hi => ?_⟩
  · simp [show k ≠ 0 by omega]
  · simp [hi.ne]

end Geodesic

/-- **Distance `k`-sectors exist in Euclidean spaces**: two disjoint nonempty closed sets in `ℝᵈ`
have a `k`-sector. -/
theorem exists_isDistanceSector_euclideanSpace {d k : ℕ} (hk : 1 ≤ k)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : IsClosed P) (hQ : IsClosed Q)
    (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) (hPQ : Disjoint P Q) :
    ∃ C : ℕ → Set (EuclideanSpace ℝ (Fin d)), IsDistanceSector k P Q C :=
  exists_isDistanceSector hk hP hQ hP0 hQ0 hPQ

/-- An example of a metric space without sectors: in the subspace `{-1, 0, 1}` of the real line
there is no `3`-sector of `{1}` and `{-1}`. -/
theorem not_exists_isDistanceSector_three : ∃ P Q : Set ({-1, 0, 1} : Set ℝ), IsClosed P ∧
    IsClosed Q ∧ P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      ¬ ∃ C : ℕ → Set ({-1, 0, 1} : Set ℝ), IsDistanceSector 3 P Q C := by
  let o : ({-1, 0, 1} : Set ℝ) := ⟨0, by simp⟩
  let p : ({-1, 0, 1} : Set ℝ) := ⟨1, by simp⟩
  let q : ({-1, 0, 1} : Set ℝ) := ⟨-1, by simp⟩
  have hall : ∀ x, x = q ∨ x = o ∨ x = p := by
    rintro ⟨x, rfl | rfl | rfl⟩ <;> simp [o, p, q]
  have hop : o ≠ p := fun h => by simpa [o, p] using congrArg Subtype.val h
  have hpq : p ≠ q := fun h => by
    have := congrArg Subtype.val h
    norm_num [p, q] at this
  have hd : Disjoint ({p} : Set ({-1, 0, 1} : Set ℝ)) {q} := by simpa using hpq
  refine ⟨{p}, {q}, isClosed_singleton, isClosed_singleton, singleton_nonempty _,
    singleton_nonempty _, hd, ?_⟩
  rintro ⟨C, h⟩
  have hc := fun i hi => h.isClosed (i := i) isClosed_singleton isClosed_singleton hi
  have h02 := Set.disjoint_left.1 (h.disjoint isClosed_singleton isClosed_singleton hd (i := 0)
    (by norm_num))
  have h13 := Set.disjoint_left.1 (h.disjoint isClosed_singleton isClosed_singleton hd (i := 1)
    (by norm_num))
  have e1 : C 1 = bisector (C 0) (C 2) := h.eq_bisector 0 (by norm_num)
  have e2 : C 2 = bisector (C 1) (C 3) := h.eq_bisector 1 (by norm_num)
  have hp : p ∈ C 0 := h.zero ▸ rfl
  have hq : q ∈ C 3 := h.last ▸ rfl
  have ho1 : o ∈ C 1 := by
    obtain ⟨x, hx⟩ := h.nonempty 0 (by norm_num)
    rcases hall x with rfl | rfl | rfl
    · exact (h13 hx hq).elim
    · exact hx
    · rw [zero_add, e1, bisector_comm] at hx
      exact (h02 hp (mem_of_mem_dominanceRegion (hc 2 (by norm_num)) (bisector_subset _ _ hx)
        hp)).elim
  have ho2 : o ∈ C 2 := by
    obtain ⟨x, hx⟩ := h.nonempty 1 (by norm_num)
    rcases hall x with rfl | rfl | rfl
    · change q ∈ C 2 at hx
      rw [e2] at hx
      exact (h13 (mem_of_mem_dominanceRegion (hc 1 (by norm_num)) (bisector_subset _ _ hx) hq)
        hq).elim
    · exact hx
    · exact (h02 hp hx).elim
  rw [e1] at ho1
  have := mem_of_mem_dominanceRegion (hc 0 (by norm_num)) (bisector_subset _ _ ho1) ho2
  rw [h.zero] at this
  exact hop this

end TopComb.DistanceSectors
