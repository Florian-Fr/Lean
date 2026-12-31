module

public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Topology.Coherent
public import TopComb.LoopHomology.WordCells

@[expose] public section

/-!
# A criterion for the CW structure with one cell for each length of words

Let `B` be a Hausdorff topological monoid and let `χ : Iᵏ → B`, `1 ≤ k`, be a map with the value `1`
on the boundary of the cube. The words of length `l` in the values of `χ` form the image `W_l` of
`wordMap χ l : I^{kl} → B`, and `W₀ ⊆ W₁ ⊆ ⋯`.

* `HasWordCells χ`: the monoid `B` is the union of the subsets `W_l`, it carries the topology
  coherent with them, and `wordMap χ (l + 1)` maps the interior of the cube injectively to the
  complement of `W_l`.
* `HasWordCells.cwComplex`: in this case the maps `wordMap χ l` are the characteristic maps of a
  CW structure of `B`.
* `HasWordCells.isWordComplex`: this CW structure has the properties `IsWordComplex χ`.
-/

noncomputable section

open Set Metric Topology Topology.RelCWComplex
open scoped unitInterval

namespace TopComb.LoopHomology

variable {B : Type} [TopologicalSpace B] [Monoid B] [ContinuousMul B] {k : ℕ}

/-- The interior of the cube `Iⁿ`. -/
def cubeInterior (n : ℕ) : Set (Fin n → I) := {d | ∀ i, d i ≠ 0 ∧ d i ≠ 1}

theorem notMem_cubeInterior_iff {n : ℕ} {d : Fin n → I} :
    d ∉ cubeInterior n ↔ ∃ i, d i = 0 ∨ d i = 1 := by
  simp only [cubeInterior, mem_ofPred_eq, not_forall, not_and_or, not_not]

/-- The monoid `B` is the union of the sets of words of length `l` and carries the topology coherent
with them, and the interior of the cube `I^{k(l + 1)}` parametrizes injectively words of length
`l + 1` which are not words of length `l`. -/
structure HasWordCells (χ : C(Fin k → I, B)) : Prop where
  /-- The value of `χ` on the boundary is `1`. -/
  boundary : ∀ d : Fin k → I, (∃ i, d i = 0 ∨ d i = 1) → χ d = 1
  /-- The parametrizations of the words are injective on the interior of the cube. -/
  injOn : ∀ l, InjOn (wordMap χ l) (cubeInterior (k * l))
  /-- An interior point of the cube gives a word that is not shorter. -/
  notMem : ∀ l, ∀ d ∈ cubeInterior (k * (l + 1)), wordMap χ (l + 1) d ∉ range (wordMap χ l)
  /-- Every element is a word. -/
  iUnion_range : ⋃ l, range (wordMap χ l) = univ
  /-- The topology is coherent with the sets of words of length `l`. -/
  isCoherentWith : IsCoherentWith (range fun l ↦ range (wordMap χ l))

/-- A point of the boundary of the cube `I^{k(l + 1)}` gives a word of length `l`. -/
theorem wordMap_succ_mem_range {χ : C(Fin k → I, B)}
    (hχ : ∀ d : Fin k → I, (∃ i, d i = 0 ∨ d i = 1) → χ d = 1) (l : ℕ)
    (d : Fin (k * (l + 1)) → I) (hd : ∃ i, d i = 0 ∨ d i = 1) :
    wordMap χ (l + 1) d ∈ range (wordMap χ l) := by
  induction l with
  | zero =>
    obtain ⟨i, hi⟩ := hd
    refine ⟨fun i ↦ d (Fin.castAdd k i), ?_⟩
    rw [wordMap_apply, wordMap_apply, wordFun_succ]
    rw [hχ (fun j ↦ d (Fin.natAdd (k * 0) j)) ⟨⟨i, by simpa using i.2⟩, ?_⟩, mul_one]
    convert hi using 3 <;> exact Fin.ext (by simp)
  | succ l ih =>
    rw [wordMap_apply, wordFun_succ]
    obtain ⟨i, hi⟩ := hd
    induction i using Fin.addCases (m := k * (l + 1)) (n := k) with
    | left i =>
      obtain ⟨d', hd'⟩ := ih (fun i ↦ d (Fin.castAdd k i)) ⟨i, hi⟩
      rw [← wordMap_apply χ (l + 1), ← hd']
      refine ⟨(Fin.append d' fun j ↦ d (Fin.natAdd (k * (l + 1)) j) : Fin (k * l + k) → I), ?_⟩
      rw [wordMap_apply]
      refine (wordFun_succ χ l _).trans ?_
      simp only [Fin.append_left, Fin.append_right]
      rfl
    | right j =>
      rw [hχ (fun j ↦ d (Fin.natAdd (k * (l + 1)) j)) ⟨j, hi⟩, mul_one]
      exact ⟨_, wordMap_apply χ (l + 1) _⟩

theorem range_wordMap_monotone {χ : C(Fin k → I, B)} (hk : 1 ≤ k)
    (hχ : ∀ d : Fin k → I, (∃ i, d i = 0 ∨ d i = 1) → χ d = 1) :
    Monotone fun l ↦ range (wordMap χ l) := by
  refine monotone_nat_of_le_succ fun l ↦ ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨(Fin.append d fun _ ↦ 0 : Fin (k * l + k) → I), ?_⟩
  rw [wordMap_apply]
  refine (wordFun_succ χ l _).trans ?_
  simp only [Fin.append_left, Fin.append_right]
  rw [hχ (fun _ ↦ 0) ⟨⟨0, hk⟩, .inl rfl⟩, mul_one]
  rfl

section UnitPoint

variable {n : ℕ}

/-- The retraction of `ℝⁿ` to the cube `Iⁿ` which is inverse to `cubePoint` on `[-1, 1]ⁿ`. -/
def unitPoint (e : Fin n → ℝ) : Fin n → I := fun i ↦ projIcc 0 1 zero_le_one ((e i + 1) / 2)

@[fun_prop]
theorem continuous_unitPoint : Continuous (unitPoint (n := n)) := by
  exact continuous_pi fun i ↦ (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)

theorem unitPoint_cubePoint (d : Fin n → I) : unitPoint (cubePoint d) = d := by
  ext i
  have h : (2 * (d i : ℝ) - 1 + 1) / 2 = d i := by ring
  simp only [unitPoint, cubePoint, h, projIcc_val]

theorem mem_closedBall_iff_abs {e : Fin n → ℝ} : e ∈ closedBall 0 1 ↔ ∀ i, |e i| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

theorem cubePoint_unitPoint {e : Fin n → ℝ} (he : e ∈ closedBall 0 1) :
    cubePoint (unitPoint e) = e := by
  ext i
  have h := abs_le.1 (mem_closedBall_iff_abs.1 he i)
  have h' : (e i + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [cubePoint, unitPoint, projIcc_of_mem _ h']
  ring

theorem cubePoint_mem_closedBall (d : Fin n → I) : cubePoint d ∈ closedBall 0 1 :=
  mem_closedBall_iff_abs.2 fun i ↦ abs_le.2
    ⟨by have := (d i).2.1; simp only [cubePoint]; linarith,
      by have := (d i).2.2; simp only [cubePoint]; linarith⟩

theorem mem_ball_iff_unitPoint_mem {e : Fin n → ℝ} (he : e ∈ closedBall 0 1) :
    e ∈ ball 0 1 ↔ unitPoint e ∈ cubeInterior n := by
  have h := mem_closedBall_iff_abs.1 he
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  refine forall_congr' fun i ↦ ?_
  have hi : e i = 2 * (unitPoint e i : ℝ) - 1 := congrFun (cubePoint_unitPoint he).symm i
  have h₀ := (unitPoint e i).2.1
  have h₁ := (unitPoint e i).2.2
  rw [Real.norm_eq_abs, abs_lt, hi, ← unitInterval.coe_ne_zero, ← unitInterval.coe_ne_one]
  refine ⟨fun hlt ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hne ↦ ⟨?_, ?_⟩⟩
  · linarith [hlt.1]
  · linarith [hlt.2]
  · linarith [lt_of_le_of_ne h₀ hne.1.symm]
  · linarith [lt_of_le_of_ne h₁ hne.2]

end UnitPoint

/-- The composition of the parametrization of the words of length `l` with the retraction
of `ℝ^{kl}` to the cube. -/
def cellFun (χ : C(Fin k → I, B)) (l : ℕ) (e : Fin (k * l) → ℝ) : B := wordMap χ l (unitPoint e)

theorem continuous_cellFun (χ : C(Fin k → I, B)) (l : ℕ) : Continuous (cellFun χ l) :=
  (wordMap χ l).continuous.comp continuous_unitPoint

theorem cellFun_cubePoint (χ : C(Fin k → I, B)) (l : ℕ) (d : Fin (k * l) → I) :
    cellFun χ l (cubePoint d) = wordMap χ l d := by
  rw [cellFun, unitPoint_cubePoint]

theorem image_cellFun_closedBall (χ : C(Fin k → I, B)) (l : ℕ) :
    cellFun χ l '' closedBall 0 1 = range (wordMap χ l) := by
  refine Subset.antisymm (image_subset_iff.2 fun e _ ↦ mem_range_self _) ?_
  rintro _ ⟨d, rfl⟩
  exact ⟨cubePoint d, cubePoint_mem_closedBall d, cellFun_cubePoint χ l d⟩

/-- The set of the cells of dimension `n`: the lengths `l` with `kl = n`. -/
def WordCell (k n : ℕ) : Type := {l : ℕ // k * l = n}

namespace HasWordCells

variable {χ : C(Fin k → I, B)} (h : HasWordCells χ)

include h

theorem injOn_cellFun (l : ℕ) : InjOn (cellFun χ l) (ball 0 1) := by
  intro e he e' he' hee
  have hc := ball_subset_closedBall he
  have hc' := ball_subset_closedBall he'
  rw [← cubePoint_unitPoint hc, ← cubePoint_unitPoint hc',
    h.injOn l ((mem_ball_iff_unitPoint_mem hc).1 he) ((mem_ball_iff_unitPoint_mem hc').1 he') hee]

theorem cellFun_notMem {l : ℕ} {e : Fin (k * (l + 1)) → ℝ} (he : e ∈ ball 0 1) :
    cellFun χ (l + 1) e ∉ range (wordMap χ l) :=
  h.notMem l _ ((mem_ball_iff_unitPoint_mem (ball_subset_closedBall he)).1 he)

theorem cellFun_mem {l : ℕ} {e : Fin (k * (l + 1)) → ℝ} (he : e ∈ sphere 0 1) :
    cellFun χ (l + 1) e ∈ range (wordMap χ l) := by
  refine wordMap_succ_mem_range h.boundary l _ (notMem_cubeInterior_iff.1 fun hi ↦ ?_)
  have := (mem_ball_iff_unitPoint_mem (sphere_subset_closedBall he)).2 hi
  exact (mem_ball.1 this).ne (mem_sphere.1 he)

omit h in
theorem sphere_eq_empty : sphere (0 : Fin (k * 0) → ℝ) 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun e he ↦ ?_
  have : e = 0 := funext fun i ↦ absurd i.2 (by simp)
  rw [mem_sphere_zero_iff_norm, this, norm_zero] at he
  exact zero_ne_one he

/-- A point of the closed ball with the same image as a point of the open ball equals this point. -/
theorem eq_of_cellFun_eq {l : ℕ} {e e' : Fin (k * l) → ℝ} (he : e ∈ ball 0 1)
    (he' : e' ∈ closedBall 0 1) (hee : cellFun χ l e = cellFun χ l e') : e = e' := by
  rw [← ball_union_sphere] at he'
  rcases he' with he' | he'
  · exact h.injOn_cellFun l he he' hee
  · cases l with
    | zero => exact absurd he' (by rw [sphere_eq_empty]; exact notMem_empty _)
    | succ l => exact absurd (hee ▸ h.cellFun_mem he') (h.cellFun_notMem he)

/-- The characteristic map of the cell of the words of length `l`. -/
def cellMap (l : ℕ) : PartialEquiv (Fin (k * l) → ℝ) B :=
  (h.injOn_cellFun l).toPartialEquiv (cellFun χ l) (ball 0 1)

theorem coe_cellMap (l : ℕ) : ⇑(h.cellMap l) = cellFun χ l := rfl

theorem continuousOn_cellMap_symm [T2Space B] (l : ℕ) :
    ContinuousOn (h.cellMap l).symm (h.cellMap l).target := by
  refine continuousOn_iff_isClosed.2 fun t ht ↦ ⟨cellFun χ l '' (closedBall 0 1 ∩ t),
    (((isCompact_closedBall _ _).inter_right ht).image (continuous_cellFun χ l)).isClosed, ?_⟩
  ext x
  refine and_congr_left fun hx ↦ ?_
  have hs : (h.cellMap l).symm x ∈ ball 0 1 := (h.cellMap l).map_target hx
  have hr : cellFun χ l ((h.cellMap l).symm x) = x := (h.cellMap l).right_inv hx
  refine ⟨fun hxt ↦ ⟨_, ⟨ball_subset_closedBall hs, hxt⟩, hr⟩, ?_⟩
  rintro ⟨e, ⟨he, het⟩, hex⟩
  rw [mem_preimage, h.eq_of_cellFun_eq hs he (hr.trans hex.symm)]
  exact het

theorem disjoint_image_ball (hk : 1 ≤ k) {l l' : ℕ} (hl : l < l') :
    Disjoint (cellFun χ l '' ball 0 1) (cellFun χ l' '' ball 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, l' = m + 1 := ⟨l' - 1, by omega⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨e, he, rfl⟩ ⟨e', he', hee⟩
  exact h.cellFun_notMem he' (hee ▸ range_wordMap_monotone hk h.boundary (Nat.le_of_lt_succ hl)
    (mem_range_self _))

omit h in
theorem subsingleton_wordCell (hk : 1 ≤ k) (n : ℕ) : Subsingleton (WordCell k n) :=
  ⟨fun i j ↦ Subtype.ext (Nat.eq_of_mul_eq_mul_left hk (i.2.trans j.2.symm))⟩

/-- **The CW structure with the characteristic maps `wordMap χ l`.** -/
@[instance_reducible]
def cwComplex [T2Space B] (hk : 1 ≤ k) : CWComplex (univ : Set B) where
  cell n := WordCell k n
  map _ i := i.2 ▸ h.cellMap i.1
  source_eq := by rintro _ ⟨l, rfl⟩; rfl
  continuousOn := by rintro _ ⟨l, rfl⟩; exact (continuous_cellFun χ l).continuousOn
  continuousOn_symm := by rintro _ ⟨l, rfl⟩; exact h.continuousOn_cellMap_symm l
  pairwiseDisjoint' := by
    rintro ⟨_, l, rfl⟩ - ⟨_, l', rfl⟩ - hne
    have hll : l ≠ l' := by rintro rfl; exact hne rfl
    rcases lt_or_gt_of_ne hll with hlt | hlt
    · exact h.disjoint_image_ball hk hlt
    · exact (h.disjoint_image_ball hk hlt).symm
  mapsTo' := by
    rintro _ ⟨l, rfl⟩
    have := subsingleton_wordCell hk
    refine ⟨fun m ↦ (finite_univ (α := WordCell k m)).toFinset, fun e he ↦ ?_⟩
    cases l with
    | zero => exact absurd he (by rw [sphere_eq_empty]; exact notMem_empty _)
    | succ l =>
      refine mem_iUnion₂.2 ⟨k * l, Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self l) hk,
        mem_iUnion₂.2 ⟨⟨l, rfl⟩, (Set.Finite.mem_toFinset _).2 (mem_univ _), ?_⟩⟩
      exact (image_cellFun_closedBall χ l).ge (h.cellFun_mem he)
  closed' A _ hA := h.isCoherentWith.isClosed_of_forall_isClosed_inter <|
    forall_mem_range.2 fun l ↦ by
      rw [← image_cellFun_closedBall]
      exact hA (k * l) ⟨l, rfl⟩
  union' := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.iUnion_range.ge (mem_univ x))
    exact mem_iUnion₂.2 ⟨k * l, ⟨l, rfl⟩, (image_cellFun_closedBall χ l).ge hl⟩

/-- The CW structure `HasWordCells.cwComplex` is a structure of a word complex. -/
theorem isWordComplex [T2Space B] (hk : 1 ≤ k) :
    letI := h.cwComplex hk
    IsWordComplex χ := by
  let := h.cwComplex hk
  refine ⟨h.boundary, fun n hn ↦ ⟨fun i ↦ hn ⟨i.1, i.2.symm⟩⟩, fun l ↦ ⟨⟨l, rfl⟩, fun j ↦
    (subsingleton_wordCell hk _).elim _ _, cellFun_cubePoint χ l⟩, fun l ↦ ?_⟩
  rw [RelCWComplex.coe_skeletonLT, empty_union]
  refine Subset.antisymm (iUnion₂_subset fun m hm ↦ iUnion_subset ?_) fun x hx ↦ ?_
  · rintro ⟨l', rfl⟩
    have hl : l' ≤ l :=
      Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (by exact_mod_cast hm)) hk
    exact (image_cellFun_closedBall χ l').le.trans (range_wordMap_monotone hk h.boundary hl)
  · exact mem_iUnion₂.2 ⟨k * l, by exact_mod_cast Nat.lt_succ_self _,
      mem_iUnion.2 ⟨⟨l, rfl⟩, (image_cellFun_closedBall χ l).ge hx⟩⟩

end HasWordCells

end TopComb.LoopHomology
