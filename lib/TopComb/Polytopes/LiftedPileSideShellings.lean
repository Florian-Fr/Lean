module

public import TopComb.Polytopes.PileExtendability
public import TopComb.Polytopes.PileLabelCubes
public import TopComb.Polytopes.ThreePolytopeShellings

/-!
# The upper facet and the vertical facets of a lifted pile

Let `P` be a lifted pile of dimension four with `z i ≥ 2` for all `i`. Besides the cubes it has an
upper facet, whose vertices lie over the corners of the box, and two vertical facets for each of the
three directions.

* `TopComb.Polytopes.upperFacet`, `TopComb.Polytopes.sideFacet`: these facets, with their integer
  points `TopComb.Polytopes.mem_faceLabel_upperFacet`, `TopComb.Polytopes.mem_faceLabel_sideFacet`.
* `TopComb.Polytopes.isShelling_upperFacet_sideFacets`: **the upper facet followed by any
  different vertical facets, in any order, is a partial shelling of the boundary.**

**Proof.** A vertical facet `F` meets the upper facet in a polygon `R₀`, and it meets a preceding
vertical facet for another direction in a polygon `R`. The polygon `R` meets `R₀` in an edge, and
every common point of `R` with another one of these polygons lies in this edge. So these polygons
form a partial shelling of the boundary of the polytope `F` of dimension three, and it can be
continued.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.15(2).
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytope

namespace TopComb.Polytopes

/-- **A polygon that meets a complex in one edge** can be added to the complex. -/
theorem _root_.TopComb.CellShelling.IsPolygon.isShellingStep_of_inter_eq {Q : Type*}
    [PartialOrder Q] [OrderBot Q] [GradeOrder ℕ Q] [Finite Q] {F e : Q} {U : Set Q}
    (h : IsPolygon F) (hU : IsLowerSet U) (he : grade ℕ e = 2) (hU' : Iic F ∩ U = Iic e) :
    IsShellingStep U F := by
  have heF : e ∈ Iic F ∩ U := hU'.ge le_rfl
  obtain ⟨v, w, hvw, hx⟩ := h.exists_vertices e heF.1 he
  have h1 : rankPart (Iic e) 1 = {v, w} := by
    ext x
    exact and_comm.trans (hx x)
  have h2 : rankPart (Iic e) 2 = {e} := by
    ext x
    exact ⟨fun hx => eq_of_le_of_grade_eq hx.1 (hx.2.trans he.symm),
      fun hx => by rw [mem_singleton_iff.1 hx]; exact ⟨le_rfl, he⟩⟩
  refine h.isShellingStep hU ⟨e, heF, he⟩ ?_ fun hF => ?_
  · rw [hU', h1, h2, ncard_pair hvw, ncard_singleton]
  · have h3 : F ≤ e := hU'.le ⟨le_rfl, hF⟩
    have h4 := (grade_mono (𝕆 := ℕ)) h3
    have h5 := h.grade_eq
    omega

variable {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
  (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))

/-! ### The facets -/

/-- The value of the coordinate at a vertical facet: `0` or `z i`. -/
def sideValue (z : Fin 3 → ℕ) (q : Fin 3 × Bool) : ℕ := if q.2 then z q.1 else 0

theorem sideValue_eq (z : Fin 3 → ℕ) (q : Fin 3 × Bool) :
    sideValue z q = 0 ∨ sideValue z q = z q.1 := by
  rw [sideValue]
  split_ifs
  exacts [.inr rfl, .inl rfl]

theorem sideValue_le (z : Fin 3 → ℕ) (q : Fin 3 × Bool) : sideValue z q ≤ z q.1 := by
  rcases sideValue_eq z q with h | h <;> omega

/-- **The upper facet** of a lifted pile. -/
noncomputable def upperFacet : FaceLattice (liftedPile z f) :=
  liftedPileOrderIso hz hf ⟨labelBox fun i => {0, z i},
    .inr ⟨_, .inr (.inl fun _ => .inr (.inr rfl)), rfl⟩⟩

/-- **The vertical facets** of a lifted pile: the direction `q.1` and the lower or upper end. -/
noncomputable def sideFacet (q : Fin 3 × Bool) : FaceLattice (liftedPile z f) :=
  liftedPileOrderIso hz hf ⟨labelBox (pileSideLabel z q.1 (sideValue z q)),
    .inr ⟨_, .inr (.inr (isSideLabel_pileSideLabel (sideValue_eq z q))), rfl⟩⟩

theorem mem_faceLabel_upperFacet {m : Fin 3 → ℕ} :
    m ∈ faceLabel (upperFacet hz hf) ↔ ∀ i, m i = 0 ∨ m i = z i := by
  rw [upperFacet, faceLabel_liftedPileOrderIso]
  exact forall_congr' fun i => by simp

theorem mem_faceLabel_sideFacet {q : Fin 3 × Bool} {m : Fin 3 → ℕ} :
    m ∈ faceLabel (sideFacet hz hf q) ↔ m q.1 = sideValue z q ∧ ∀ i, m i ≤ z i := by
  rw [sideFacet, faceLabel_liftedPileOrderIso]
  constructor
  · intro h
    have h1 : ∀ i, m i ∈ pileSideLabel z q.1 (sideValue z q) i := h
    have h2 := h1 q.1
    rw [pileSideLabel, Function.update_self, Finset.mem_singleton] at h2
    refine ⟨h2, fun i => ?_⟩
    rcases eq_or_ne i q.1 with rfl | hi
    · exact h2 ▸ sideValue_le z q
    · have h3 := h1 i
      rw [pileSideLabel, Function.update_of_ne hi, Finset.mem_range] at h3
      omega
  · rintro ⟨h1, h2⟩ i
    rcases eq_or_ne i q.1 with rfl | hi
    · rw [pileSideLabel, Function.update_self, Finset.mem_singleton]
      exact h1
    · rw [pileSideLabel, Function.update_of_ne hi, Finset.mem_range]
      have := h2 i
      omega

section Ranks

variable (hz2 : ∀ i, 2 ≤ z i)
include hz hf hz2

theorem affineDim_liftedPile_eq_four : affineDim (liftedPile z f) = 4 :=
  affineDim_liftedPile hz hf ⟨0, hz2 0⟩

omit hz hf in
private theorem exists_ne_two_le (i : Fin 3) : ∃ j ≠ i, 2 ≤ z j :=
  ⟨i + 1, by fin_cases i <;> decide, hz2 _⟩

theorem isFacet_upperFacet : IsFacet (liftedPile z f) (upperFacet hz hf).1 :=
  (isFacet_liftedPile_iff hz hf (exists_ne_two_le hz2) ⟨0, hz2 0⟩).2 (.inr (.inl rfl))

theorem isFacet_sideFacet (q : Fin 3 × Bool) : IsFacet (liftedPile z f) (sideFacet hz hf q).1 := by
  refine (isFacet_liftedPile_iff hz hf (exists_ne_two_le hz2) ⟨0, hz2 0⟩).2
    (.inr (.inr ⟨q.1, ?_⟩))
  rcases sideValue_eq z q with h | h
  · exact .inl (by rw [← h]; rfl)
  · exact .inr (by conv_rhs => rw [← h]
                   rfl)

variable [Fact (IsPolytope (liftedPile z f))]

omit [Fact (IsPolytope (liftedPile z f))] in
theorem faceRank_facet {F : FaceLattice (liftedPile z f)} (hF : IsFacet (liftedPile z f) F.1) :
    faceRank F.1 = 4 := by
  have h1 := affineDim_liftedPile_eq_four hz hf hz2
  have h2 := hF.2.2.2
  rw [faceRank_of_nonempty hF.2.1]
  omega

omit hz2 [Fact (IsPolytope (liftedPile z f))] in
/-- Strict inclusions of faces. -/
theorem lt_of_faceLabel {F G : FaceLattice (liftedPile z f)} (h : faceLabel F ⊆ faceLabel G)
    {m : Fin 3 → ℕ} (hm : m ∈ faceLabel G) (hm' : m ∉ faceLabel F) : F < G :=
  lt_of_le_not_ge ((faceLabel_subset_iff hz hf).1 h) fun h' =>
    hm' ((faceLabel_subset_iff hz hf).2 h' hm)

omit hz hf hz2 [Fact (IsPolytope (liftedPile z f))] in
private theorem eq_or_eq_or_eq : ∀ {a b l : Fin 3}, a ≠ b → l ≠ a → l ≠ b →
    ∀ i, i = b ∨ i = a ∨ i = l := by
  decide

/-- **The ranks of the intersections** of two facets for different directions and the upper
facet. -/
theorem ranks_of_ne {q r : Fin 3 × Bool} (hqr : q.1 ≠ r.1) :
    faceRank (upperFacet hz hf ⊓ sideFacet hz hf r).1 = 3 ∧
    faceRank (sideFacet hz hf q ⊓ sideFacet hz hf r).1 = 3 ∧
    faceRank (upperFacet hz hf ⊓ (sideFacet hz hf q ⊓ sideFacet hz hf r)).1 = 2 := by
  have hP : IsPolytope (liftedPile z f) := Fact.out
  obtain ⟨l, hlq, hlr⟩ : ∃ l : Fin 3, l ≠ q.1 ∧ l ≠ r.1 := by
    generalize q.1 = a
    generalize r.1 = b
    revert a b
    decide
  -- the points with the given coordinates in the directions `r`, `q`, and `l`
  let pt : ℕ → ℕ → Fin 3 → ℕ := fun x y i => if i = r.1 then sideValue z r else
    if i = q.1 then x else y
  have hr (x y : ℕ) : pt x y r.1 = sideValue z r := by simp [pt]
  have hq (x y : ℕ) : pt x y q.1 = x := by simp [pt, hqr]
  have hl (x y : ℕ) : pt x y l = y := by simp [pt, hlq, hlr]
  have hall : ∀ i, i = r.1 ∨ i = q.1 ∨ i = l := eq_or_eq_or_eq hqr hlq hlr
  have hpt {p : Fin 3 → ℕ → Prop} (x y : ℕ) :
      (∀ i, p i (pt x y i)) ↔ p r.1 (sideValue z r) ∧ p q.1 x ∧ p l y := by
    constructor
    · intro h
      exact ⟨hr x y ▸ h r.1, by simpa only [hq] using h q.1, by simpa only [hl] using h l⟩
    · rintro ⟨h1, h2, h3⟩ i
      rcases hall i with rfl | rfl | rfl
      exacts [(hr x y).symm ▸ h1, by simpa only [hq] using h2, by simpa only [hl] using h3]
  have hr' := sideValue_eq z r
  have hq' := sideValue_eq z q
  have hrle := sideValue_le z r
  have hqle := sideValue_le z q
  have h2l := hz2 l
  have h2q := hz2 q.1
  have hT (x y : ℕ) : pt x y ∈ faceLabel (upperFacet hz hf) ↔
      (x = 0 ∨ x = z q.1) ∧ (y = 0 ∨ y = z l) := by
    rw [mem_faceLabel_upperFacet, hpt (p := fun i n => n = 0 ∨ n = z i), and_iff_right hr']
  have hR (x y : ℕ) : pt x y ∈ faceLabel (sideFacet hz hf r) ↔ x ≤ z q.1 ∧ y ≤ z l := by
    rw [mem_faceLabel_sideFacet, hpt (p := fun i n => n ≤ z i), hr, and_iff_right rfl,
      and_iff_right hrle]
  have hS (x y : ℕ) : pt x y ∈ faceLabel (sideFacet hz hf q) ↔ x = sideValue z q ∧ y ≤ z l := by
    rw [mem_faceLabel_sideFacet, hpt (p := fun i n => n ≤ z i), hq]
    constructor
    · exact fun h => ⟨h.1, h.2.2.2⟩
    · exact fun h => ⟨h.1, hrle, h.1 ▸ hqle, h.2⟩
  -- a vertex
  have hle0 : ∀ i, pt (sideValue z q) 0 i ≤ z i :=
    (hpt (p := fun i n => n ≤ z i) _ _).2 ⟨hrle, hqle, Nat.zero_le _⟩
  let v : FaceLattice (liftedPile z f) := liftedPileOrderIso hz hf
    ⟨labelBox fun i => {pt (sideValue z q) 0 i}, .inr ⟨_, .inl fun i => .inl ⟨_, hle0 i, rfl⟩, rfl⟩⟩
  have hv (m : Fin 3 → ℕ) : m ∈ faceLabel v ↔ m = pt (sideValue z q) 0 := by
    rw [faceLabel_liftedPileOrderIso]
    change (∀ i, m i ∈ ({pt (sideValue z q) 0 i} : Finset ℕ)) ↔ _
    simp only [Finset.mem_singleton, funext_iff]
  have h1 : (⊥ : FaceLattice (liftedPile z f)) < v := by
    refine bot_lt_iff_ne_bot.2 fun h => ?_
    have h2 := (hv _).2 rfl
    rw [h] at h2
    exact h2.2
  have h2 : v < upperFacet hz hf ⊓ (sideFacet hz hf q ⊓ sideFacet hz hf r) := by
    refine lt_of_faceLabel hz hf (m := pt (sideValue z q) (z l)) (fun m hm => ?_) ?_ fun h => ?_
    · rw [(hv m).1 hm, faceLabel_inf, faceLabel_inf]
      exact ⟨(hT _ _).2 ⟨hq', .inl rfl⟩, (hS _ _).2 ⟨rfl, Nat.zero_le _⟩,
        (hR _ _).2 ⟨hqle, Nat.zero_le _⟩⟩
    · rw [faceLabel_inf, faceLabel_inf]
      exact ⟨(hT _ _).2 ⟨hq', .inr rfl⟩, (hS _ _).2 ⟨rfl, le_rfl⟩, (hR _ _).2 ⟨hqle, le_rfl⟩⟩
    · have h3 := congrFun ((hv _).1 h) l
      rw [hl, hl] at h3
      omega
  have h3 : upperFacet hz hf ⊓ (sideFacet hz hf q ⊓ sideFacet hz hf r) <
      sideFacet hz hf q ⊓ sideFacet hz hf r := by
    refine lt_of_faceLabel hz hf (m := pt (sideValue z q) 1) ?_ ?_ fun h => ?_
    · rw [faceLabel_inf]
      exact inter_subset_right
    · rw [faceLabel_inf]
      exact ⟨(hS _ _).2 ⟨rfl, by omega⟩, (hR _ _).2 ⟨hqle, by omega⟩⟩
    · rw [faceLabel_inf] at h
      have h4 := ((hT _ _).1 h.1).2
      omega
  have h4 : sideFacet hz hf q ⊓ sideFacet hz hf r < sideFacet hz hf r := by
    refine lt_of_faceLabel hz hf (m := pt 1 0) ?_ ((hR _ _).2 ⟨by omega, by omega⟩) fun h => ?_
    · rw [faceLabel_inf]
      exact inter_subset_right
    · rw [faceLabel_inf] at h
      have h4 := ((hS _ _).1 h.1).1
      omega
  have h5 : upperFacet hz hf ⊓ (sideFacet hz hf q ⊓ sideFacet hz hf r) <
      upperFacet hz hf ⊓ sideFacet hz hf r := by
    refine lt_of_faceLabel hz hf (m := pt (z q.1 - sideValue z q) 0) ?_ ?_ fun h => ?_
    · rw [faceLabel_inf, faceLabel_inf, faceLabel_inf]
      exact inter_subset_inter_right _ inter_subset_right
    · rw [faceLabel_inf]
      exact ⟨(hT _ _).2 ⟨by omega, .inl rfl⟩, (hR _ _).2 ⟨by omega, by omega⟩⟩
    · rw [faceLabel_inf, faceLabel_inf] at h
      have h4 := ((hS _ _).1 h.2.1).1
      omega
  have h6 : upperFacet hz hf ⊓ sideFacet hz hf r < sideFacet hz hf r := by
    refine lt_of_faceLabel hz hf (m := pt 1 0) ?_ ((hR _ _).2 ⟨by omega, by omega⟩) fun h => ?_
    · rw [faceLabel_inf]
      exact inter_subset_right
    · rw [faceLabel_inf] at h
      have h4 := ((hT _ _).1 h.1).1
      omega
  have g1 := faceRank_lt hP h1
  have g2 := faceRank_lt hP h2
  have g3 := faceRank_lt hP h3
  have g4 := faceRank_lt hP h4
  have g5 := faceRank_lt hP h5
  have g6 := faceRank_lt hP h6
  have g7 := faceRank_facet hz hf hz2 (isFacet_sideFacet hz hf hz2 r)
  omega

omit [Fact (IsPolytope (liftedPile z f))] in
/-- A common face of three vertical facets, two of them different from each other and for other
directions than the third one, lies in the upper facet. -/
theorem le_upperFacet {q q' r : Fin 3 × Bool} (hq : q.1 ≠ r.1) (hq' : q'.1 ≠ r.1) (hne : q ≠ q')
    {c : FaceLattice (liftedPile z f)} (h1 : c ≤ sideFacet hz hf q) (h2 : c ≤ sideFacet hz hf q')
    (h3 : c ≤ sideFacet hz hf r) : c ≤ upperFacet hz hf := by
  refine (faceLabel_subset_iff hz hf).1 fun m hm => ?_
  have h4 := ((mem_faceLabel_sideFacet hz hf).1 ((faceLabel_subset_iff hz hf).2 h1 hm)).1
  have h5 := ((mem_faceLabel_sideFacet hz hf).1 ((faceLabel_subset_iff hz hf).2 h2 hm)).1
  have h6 := ((mem_faceLabel_sideFacet hz hf).1 ((faceLabel_subset_iff hz hf).2 h3 hm)).1
  rw [mem_faceLabel_upperFacet]
  have h7 : q.1 ≠ q'.1 := by
    intro h7
    obtain ⟨a, s⟩ := q
    obtain ⟨b, t⟩ := q'
    obtain rfl : a = b := h7
    have h8 : sideValue z (a, s) = sideValue z (a, t) := h4.symm.trans h5
    have h9 := hz2 a
    cases s <;> cases t
    · exact hne rfl
    · have h8 : 0 = z a := h8
      omega
    · have h8 : z a = 0 := h8
      omega
    · exact hne rfl
  have hall : ∀ i, i = r.1 ∨ i = q.1 ∨ i = q'.1 := eq_or_eq_or_eq hq h7.symm hq'
  intro i
  rcases hall i with rfl | rfl | rfl
  · exact h6 ▸ sideValue_eq z r
  · exact h4 ▸ sideValue_eq z q
  · exact h5 ▸ sideValue_eq z q'

/-- The polygons in a vertical facet `F` in which `F` meets the upper facet and vertical facets for
other directions are a partial shelling of the boundary of `F`. -/
theorem isShelling_polygons (r : Fin 3 × Bool) (L : List (Fin 3 × Bool)) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q.1 ≠ r.1) :
    let m := (upperFacet hz hf ⊓ sideFacet hz hf r) ::
      L.map fun q => sideFacet hz hf q ⊓ sideFacet hz hf r
    (∀ R ∈ m, Maximal (· ∈ Iio (sideFacet hz hf r)) R) ∧ IsShelling {c | ∃ R ∈ m, c ≤ R} m := by
  have hP : IsPolytope (liftedPile z f) := Fact.out
  have h4 := faceRank_facet hz hf hz2 (isFacet_sideFacet hz hf hz2 r)
  have hmax {R : FaceLattice (liftedPile z f)} (hR : R ≤ sideFacet hz hf r)
      (h3 : faceRank R.1 = 3) : Maximal (· ∈ Iio (sideFacet hz hf r)) R := by
    refine ⟨lt_of_le_of_ne hR fun h => by rw [h] at h3; omega, fun c hc hRc => ?_⟩
    by_contra h
    have g1 := faceRank_lt hP (hRc.lt_of_not_ge h)
    have g2 := faceRank_lt hP hc
    omega
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin 3 × Bool, q₀.1 ≠ r.1 :=
    ⟨(r.1 + 1, true), by generalize r.1 = a; revert a; decide⟩
  have hR₀ := (ranks_of_ne hz hf hz2 hq₀).1
  have hmax₀ := hmax inf_le_right hR₀
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨by simpa using hmax₀, ?_⟩
    have h := isShelling_generated_append_singleton (K := Iio (sideFacet hz hf r)) (u := [])
      (by simp) hmax₀ (by simp) ((isShelling_generated_iff (K := Iio (sideFacet hz hf r))
        (by simp)).2 (by simp)) (by
          simpa using isShellingStep_empty.2 (isPolygon_of_faceRank_eq_three hR₀).isShellable_Iio)
    exact h
  | append_singleton L q ih =>
    obtain ⟨h1, h2⟩ := ih (List.nodup_append.1 hnd).1 fun p hp => hL p (List.mem_append_left _ hp)
    have hq := hL q (by simp)
    have hqL : q ∉ L := fun h => (List.nodup_append.1 hnd).2.2 q h q (by simp) rfl
    obtain ⟨-, g1, g2⟩ := ranks_of_ne hz hf hz2 hq
    set m := (upperFacet hz hf ⊓ sideFacet hz hf r) ::
      L.map fun q => sideFacet hz hf q ⊓ sideFacet hz hf r with hm
    have hinter : Iic (sideFacet hz hf q ⊓ sideFacet hz hf r) ∩ {c | ∃ R ∈ m, c ≤ R} =
        Iic (upperFacet hz hf ⊓ (sideFacet hz hf q ⊓ sideFacet hz hf r)) := by
      ext c
      constructor
      · rintro ⟨hc, R, hR, hcR⟩
        rw [mem_Iic] at hc ⊢
        refine le_inf ?_ hc
        rcases List.mem_cons.1 hR with rfl | hR
        · exact hcR.trans inf_le_left
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hR
          exact le_upperFacet hz hf hz2 hq (hL p (List.mem_append_left _ hp))
            (fun h => hqL (h ▸ hp)) (le_trans hc inf_le_left) (hcR.trans inf_le_left)
            (le_trans hc inf_le_right)
      · intro hc
        rw [mem_Iic] at hc
        refine ⟨mem_Iic.2 (hc.trans inf_le_right), _, List.mem_cons_self, le_trans hc ?_⟩
        exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have hnot : sideFacet hz hf q ⊓ sideFacet hz hf r ∉ m := by
      intro h
      have h5 := hinter.le ⟨mem_Iic.2 le_rfl, _, h, le_rfl⟩
      have h6 := grade_mono (𝕆 := ℕ) (mem_Iic.1 h5)
      change faceRank _ ≤ faceRank _ at h6
      omega
    have hstep := (isPolygon_of_faceRank_eq_three g1).isShellingStep_of_inter_eq
      (isLowerSet_generated m) g2 hinter
    have hmaxq := hmax inf_le_right g1
    have h3 := isShelling_generated_append_singleton h1 hmaxq hnot h2 hstep
    have h5 : m ++ [sideFacet hz hf q ⊓ sideFacet hz hf r] =
        (upperFacet hz hf ⊓ sideFacet hz hf r) ::
          (L ++ [q]).map fun q => sideFacet hz hf q ⊓ sideFacet hz hf r := by
      simp [hm]
    rw [h5] at h3
    refine ⟨fun R hR => ?_, h3⟩
    rw [← h5, List.mem_append, List.mem_singleton] at hR
    rcases hR with hR | rfl
    exacts [h1 R hR, hmaxq]

/-- **Partial shellings with the upper facet and vertical facets**: the upper facet followed by any
different vertical facets, in any order, is a partial shelling of the boundary of a lifted pile of
dimension four. -/
theorem isShelling_upperFacet_sideFacets (L : List (Fin 3 × Bool)) (hnd : L.Nodup) :
    IsShelling {c | ∃ F ∈ upperFacet hz hf :: L.map (sideFacet hz hf), c ≤ F}
      (upperFacet hz hf :: L.map (sideFacet hz hf)) := by
  have hd := affineDim_liftedPile_eq_four hz hf hz2
  have hmaxT := (maximal_boundary_iff_faceRank_eq_four hd).2
    (faceRank_facet hz hf hz2 (isFacet_upperFacet hz hf hz2))
  have hmaxS (q : Fin 3 × Bool) := (maximal_boundary_iff_faceRank_eq_four hd).2
    (faceRank_facet hz hf hz2 (isFacet_sideFacet hz hf hz2 q))
  induction L using List.reverseRecOn with
  | nil =>
    have h := isShelling_generated_append_singleton (K := Iio (⊤ : FaceLattice (liftedPile z f)))
      (u := []) (by simp) hmaxT (by simp) ((isShelling_generated_iff
        (K := Iio (⊤ : FaceLattice (liftedPile z f))) (by simp)).2 (by simp)) (by
          simpa using isShellingStep_empty.2 (isExtendablyShellable_Iio_of_faceRank_eq_four
            (faceRank_facet hz hf hz2 (isFacet_upperFacet hz hf hz2))).isShellable)
    exact h
  | append_singleton L r ih =>
    have h1 := ih (List.nodup_append.1 hnd).1
    have hrL : r ∉ L := fun h => (List.nodup_append.1 hnd).2.2 r h r (by simp) rfl
    set u := upperFacet hz hf :: L.map (sideFacet hz hf) with hu
    have hval {q : Fin 3 × Bool} (hq : q.1 = r.1) (hqr : q ≠ r) :
        sideValue z q ≠ sideValue z r := by
      obtain ⟨a, s⟩ := q
      obtain ⟨b, t⟩ := r
      obtain rfl : a = b := hq
      have h9 := hz2 a
      cases s <;> cases t
      · exact (hqr rfl).elim
      · change 0 ≠ z a
        omega
      · change z a ≠ 0
        omega
      · exact (hqr rfl).elim
    -- a point of the facet that does not lie in the preceding facets
    have hnot : sideFacet hz hf r ∉ {c | ∃ F ∈ u, c ≤ F} := by
      rintro ⟨F, hF, hle⟩
      let m : Fin 3 → ℕ := fun i => if i = r.1 then sideValue z r else 1
      have hm : m ∈ faceLabel (sideFacet hz hf r) := by
        refine (mem_faceLabel_sideFacet hz hf).2 ⟨by simp [m], fun i => ?_⟩
        by_cases hi : i = r.1
        · subst hi
          simpa [m] using sideValue_le z r
        · simpa [m, hi] using hz i
      have hm' := (faceLabel_subset_iff hz hf).2 hle hm
      rcases List.mem_cons.1 hF with rfl | hF
      · have h2 := (mem_faceLabel_upperFacet hz hf).1 hm' (r.1 + 1)
        have h3 : r.1 + 1 ≠ r.1 := by generalize r.1 = a; revert a; decide
        have h4 := hz2 (r.1 + 1)
        simp only [m, h3, ite_false] at h2
        omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hF
        have h2 := ((mem_faceLabel_sideFacet hz hf).1 hm').1
        by_cases hqr : q.1 = r.1
        · refine hval hqr (fun h => hrL (h ▸ hq)) ?_
          rw [← h2, hqr]
          simp [m]
        · have h3 := sideValue_eq z q
          have h4 := hz2 q.1
          simp only [m, hqr, ite_false] at h2
          omega
    have hstep : IsShellingStep {c | ∃ F ∈ u, c ≤ F} (sideFacet hz hf r) := by
      classical
      let L' := L.filter fun q => q.1 ≠ r.1
      obtain ⟨h2, h3⟩ := isShelling_polygons hz hf hz2 r L'
        ((List.nodup_append.1 hnd).1.filter _) fun q hq => by simpa using (List.mem_filter.1 hq).2
      obtain ⟨w, hw⟩ := isExtendablyShellable_Iio_of_faceRank_eq_four
        (faceRank_facet hz hf hz2 (isFacet_sideFacet hz hf hz2 r)) _ h2 h3
      refine ⟨_, w, hw, ?_⟩
      ext c
      constructor
      · rintro ⟨hc, F, hF, hcF⟩
        rcases List.mem_cons.1 hF with rfl | hF
        · exact ⟨_, List.mem_cons_self, le_inf hcF (le_of_lt hc)⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hF
          by_cases hqr : q.1 = r.1
          · -- opposite facets are disjoint
            refine ⟨_, List.mem_cons_self, (faceLabel_subset_iff hz hf).1 fun m hm => ?_⟩
            have h4 := ((mem_faceLabel_sideFacet hz hf).1
              ((faceLabel_subset_iff hz hf).2 hcF hm)).1
            have h5 := ((mem_faceLabel_sideFacet hz hf).1
              ((faceLabel_subset_iff hz hf).2 (le_of_lt hc) hm)).1
            exact (hval hqr (fun h => hrL (h ▸ hq)) (h4.symm.trans (hqr ▸ h5))).elim
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem
              (List.mem_filter.2 ⟨hq, by simpa using hqr⟩)), le_inf hcF (le_of_lt hc)⟩
      · rintro ⟨R, hR, hcR⟩
        refine ⟨lt_of_le_of_lt hcR (h2 R hR).prop, ?_⟩
        rcases List.mem_cons.1 hR with rfl | hR
        · exact ⟨_, List.mem_cons_self, hcR.trans inf_le_left⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hR
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.1 hq).1),
            hcR.trans inf_le_left⟩
    have h2 := isShelling_generated_append_singleton (K := Iio ⊤) (u := u) (fun F hF => by
      rcases List.mem_cons.1 hF with rfl | hF
      · exact hmaxT
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hF
        exact hmaxS q) (hmaxS r) (fun h => hnot ⟨_, h, le_rfl⟩) h1 hstep
    have h3 : u ++ [sideFacet hz hf r] =
        upperFacet hz hf :: (L ++ [r]).map (sideFacet hz hf) := by simp [hu]
    rwa [h3] at h2

end Ranks

end TopComb.Polytopes
