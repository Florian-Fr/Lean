module

public import TopComb.ScaffoldBounds.Planar
public import TopComb.ScaffoldBounds.Presentation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Computing lattice scaffolds from births and boundary records

Theorem 3.16 of arXiv:2601.00209. The algorithms use whole records and comparisons
of lattice points at unit cost for fixed dimension. The general algorithm scans the
input for each candidate and each pair of axes. The low-dimensional algorithm uses
the batched sweeps to generate candidates, clip them and build the coordinate graphs.
-/

@[expose] public section

open Finset

namespace TopComb.InitialScaffold.Grid

open Sweep

variable {d : ℕ} {Q : Set (Point d)} (X : Records d)

/-- Fill every entry of the table by a scan of the minima. -/
noncomputable def direct (M : Finset (Point d)) (p : Point d) : Table d := fun i j =>
  best (M.filter fun m => m ≤ p ∧ m i < p i ∧ m j < p j) (fun _ => 0)

theorem valid_direct (M : Finset (Point d)) (p : Point d) : Valid M p (direct M p) := by
  constructor
  · exact fun _ _ _ h => mem_filter.mp (best_spec h).1
  · exact fun i j m hm => Option.isSome_iff_exists.mpr (best_exists
      (s := M.filter fun m => m ≤ p ∧ m i < p i ∧ m j < p j) (mem_filter.mpr hm))

/-- Pair generation, pairwise duplicate removal, clipping by a scan of the input,
one scan per table entry and the cost of assembling the rows. -/
noncomputable def general : Rows (Point d) × ℕ :=
  let k := #X.births * #X.births
  let C := joins X.births
  let D := clip X C
  let t := collect D (direct X.births)
  (t.1, k + k * k + #C * X.size + #D * (d * d) * #X.births + t.2)

theorem general_cost :
    (general X).2 ≤ (4 + 2 * d + 2 * (d * d)) * (X.size + 1) ^ 4 := by
  let n := X.size + 1
  have hm : #X.births ≤ n := by unfold n Records.size; omega
  have hs : X.size ≤ n := Nat.le_succ _
  let C := joins X.births
  let D := clip X C
  have hk := Nat.mul_le_mul hm hm
  have hc : #C ≤ n * n := (card_joins _).trans hk
  have hd : #D ≤ n * n := (card_filter_le _ _).trans hc
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hk (Nat.mul_le_mul hk hk)) (Nat.mul_le_mul hc hs))
    (Nat.mul_le_mul (Nat.mul_le_mul_right (d * d) hd) hm))
    ((collect_cost D (direct X.births)).trans (Nat.mul_le_mul_right _ hd))).trans ?_
  have h₂ : n * n ≤ n ^ 4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by unfold n; omega) (by decide)
  have h₃ : n * n * n ≤ n ^ 4 := by
    rw [← sq, ← pow_succ]
    exact Nat.pow_le_pow_right (by unfold n; omega) (by decide)
  change _ ≤ _ * n ^ 4
  calc
    _ = n * n + n ^ 4 + n * n * n + d * d * (n * n * n) +
        (1 + (2 * d + d * d)) * (n * n) := by ring
    _ ≤ n ^ 4 + n ^ 4 + n ^ 4 + d * d * n ^ 4 + (1 + (2 * d + d * d)) * n ^ 4 := by
      gcongr
    _ = _ := by ring

/-- Theorem 3.16(ii) of arXiv:2601.00209 for both presentations. The general
algorithm works in every dimension. -/
theorem general_spec (hQ : Q.OrdConnected) (hX : Presents X Q) :
    Reports (Subtype.val : Q → Point d) (general X).1 ∧
    (general X).2 ≤ (4 + 2 * d + 2 * (d * d)) * (X.size + 1) ^ 4 := by
  refine ⟨collect_correct hQ hX (joins X.births) (direct X.births) ?_
    (fun p _ => valid_direct _ p), general_cost X⟩
  rw [hX.births]
  exact fun _ => mem_joins hQ

variable (hd : 2 ≤ d ∧ d ≤ 3)

/-- Batched queries for the upward or downward closure of the given records. -/
noncomputable def hits (M C : Finset (Point d)) (rev : Bool) :=
  boxes hd M C rev (fun p i => signed rev p i + 1)

theorem hits_iff (M C : Finset (Point d)) (rev : Bool) {p : Point d} (hp : p ∈ C) :
    ((hits hd M C rev).1 p).isSome ↔
      ∃ m ∈ M, if rev then p ≤ m else m ≤ p := by
  have he (m : Point d) :
      (∀ j, signed rev m j < signed rev p j + 1) ↔ if rev then p ≤ m else m ≤ p := by
    cases rev <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, Pi.le_def] <;>
      exact forall_congr' fun _ => by omega
  obtain ⟨hs, hc⟩ := boxes_spec hd M C rev (fun x i => signed rev x i + 1) hp
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
    exact ⟨m, (hs _ hm).1, (he m).mp (hs _ hm).2⟩
  · rintro ⟨m, hm, h⟩
    exact hc m hm ((he m).mpr h)

/-- Restrict the candidates by two sweeps. -/
noncomputable def fastClip (C : Finset (Point d)) : Finset (Point d) × ℕ :=
  let a := hits hd X.births C false
  let b := hits hd X.boundary C X.upper
  (C.filter (fun p => (a.1 p).isSome ∧ (b.1 p).isSome = X.upper), a.2 + b.2 + #C)

theorem fastClip_eq (C : Finset (Point d)) : (fastClip X hd C).1 = clip X C := by
  ext p
  by_cases hp : p ∈ C
  · simp only [fastClip, clip, mem_filter, hp, true_and, hits_iff hd _ _ _ hp]
    cases h : X.upper
    · have he := hits_iff hd X.boundary C false hp
      simp [Records.contains, h, ← Bool.not_eq_true, he]
    · simp [Records.contains, h, hits_iff hd _ _ _ hp]
  · simp [fastClip, clip, hp]

/-- Three upper thresholds, strict on the designated axes. -/
def threshold (z : Point d × Fin d × Fin d) (k : Fin d) : ℤ :=
  (z.1 k : ℤ) + if k = z.2.1 ∨ k = z.2.2 then 0 else 1

theorem threshold_iff (p a : Point d) (i j : Fin d) :
    (∀ k, signed false a k < threshold (p, i, j) k) ↔ a ≤ p ∧ a i < p i ∧ a j < p j := by
  simp only [signed, threshold, Bool.false_eq_true, ite_false, Pi.le_def]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_, ?_⟩
    · specialize h k
      split at h <;> omega
    · simpa using h i
    · simpa using h j
  · rintro ⟨h, hi, hj⟩ k
    specialize h k
    split
    next hk => rcases hk with rfl | rfl <;> omega
    next => omega

/-- One request for each candidate and ordered pair of axes. -/
def requests (C : Finset (Point d)) := C ×ˢ (univ : Finset (Fin d × Fin d))

theorem card_requests (C : Finset (Point d)) : #(requests C) = #C * (d * d) := by
  rw [requests, card_product, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Compute all witness tables by one sweep. -/
noncomputable def fastTables (M C : Finset (Point d)) : (Point d → Table d) × ℕ :=
  let t := boxes hd M (requests C) false threshold
  (fun p i j => t.1 (p, i, j), t.2)

theorem valid_fastTables (M C : Finset (Point d)) (p : Point d) (hp : p ∈ C) :
    Valid M p ((fastTables hd M C).1 p) := by
  have H (i j : Fin d) := boxes_spec hd M (requests C) false threshold
    (z := (p, i, j)) (mem_product.mpr ⟨hp, mem_univ _⟩)
  constructor
  · intro i j m hm
    obtain ⟨ha, hb⟩ := (H i j).1 m hm
    exact ⟨ha, (threshold_iff _ _ _ _).mp hb⟩
  · intro i j m hm
    exact (H i j).2 m hm.1 ((threshold_iff _ _ _ _).mpr hm.2)

/-- Algorithm for dimensions two and three. -/
noncomputable def fast : Rows (Point d) × ℕ :=
  let c := fastCandidates hd X.births
  let r := fastClip X hd c.1
  let t := fastTables hd X.births r.1
  let u := collect r.1 t.1
  (u.1, c.2 + r.2 + t.2 + u.2)

theorem boxes_cost_le {M : Finset (Point d)} {β : Type*} {D : Finset β}
    (rev : Bool) (b : β → Fin d → ℤ) {n t : ℕ}
    (hm : #M ≤ n) (hq : #D ≤ t * n) (ht : t ≤ 36) :
    (boxes hd M D rev b).2 ≤ (2 * (1 + t) + t) * (n * fee (37 * n)) := by
  have hs : #M + #D ≤ (1 + t) * n := by rw [add_mul, one_mul]; omega
  have hb := hs.trans (Nat.mul_le_mul_right n (show 1 + t ≤ 37 by omega))
  have hfee := Nat.add_le_add_left (Nat.clog_mono_right 2 hb) 1
  have hm' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hfee
  have hq' := hq.trans (Nat.le_mul_of_pos_right _ (show 0 < fee (37 * n) by
    unfold fee
    omega))
  refine (boxes_cost hd _ _ rev b).trans ((Nat.add_le_add hm' hq').trans_eq ?_)
  unfold fee
  ring

theorem fast_cost :
    (fast X hd).2 ≤ 256 * (X.size * fee (37 * X.size)) := by
  let n := X.size
  let L := fee (37 * n)
  let c := fastCandidates hd X.births
  let r := fastClip X hd c.1
  let t := fastTables hd X.births r.1
  have hL : 0 < L := by unfold L fee; omega
  have hm : #X.births ≤ n := Nat.le_add_right _ _
  have hb : #X.boundary ≤ n := Nat.le_add_left _ _
  have hdn : #X.births * d ≤ n * 3 := Nat.mul_le_mul hm hd.2
  have hc : #X.births + #X.births * d ≤ 4 * n := by omega
  have hcc : #c.1 ≤ 4 * n := by
    rw [show c.1 = axial X.births from fastCandidates_eq _ _]
    exact (card_axial _).trans hc
  have hr : #r.1 ≤ 4 * n := by
    rw [show r.1 = clip X c.1 from fastClip_eq _ _ _]
    exact (card_filter_le _ _).trans hcc
  have hrc : #(requests r.1) ≤ 36 * n := by
    rw [card_requests]
    exact (Nat.mul_le_mul hr (Nat.mul_le_mul hd.2 hd.2)).trans_eq (by ring)
  have he : 4 * n ≤ 4 * (n * L) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n hL)
  have c₁ : c.2 ≤ 16 * (n * L) := by
    have hf {a : ℕ} (ha : a ≤ 37 * n) : fee a ≤ L :=
      Nat.add_le_add_left (Nat.clog_mono_right _ ha) _
    refine (fastCandidates_cost hd X.births).trans ?_
    have hs : #X.births + #X.births ≤ 2 * n := by omega
    refine (Nat.add_le_add
      (Nat.mul_le_mul hd.2 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (hf (by omega))))
      (Nat.mul_le_mul hc (hf (by omega)))).trans_eq ?_
    ring
  have c₂ : r.2 ≤ 32 * (n * L) := by
    have ha : (hits hd X.births c.1 false).2 ≤ 14 * (n * L) :=
      boxes_cost_le hd _ _ hm hcc (by decide)
    have hb' : (hits hd X.boundary c.1 X.upper).2 ≤ 14 * (n * L) :=
      boxes_cost_le hd _ _ hb hcc (by decide)
    refine (Nat.add_le_add (Nat.add_le_add ha hb') (hcc.trans he)).trans ?_
    omega
  have c₃ : t.2 ≤ 110 * (n * L) := boxes_cost_le hd _ _ hm hrc le_rfl
  have c₄ : (collect r.1 t.1).2 ≤ 64 * (n * L) := by
    have hdd : d * d ≤ 9 := Nat.mul_le_mul hd.2 hd.2
    have hl : 1 + (2 * d + d * d) ≤ 16 := by omega
    refine (collect_cost _ _).trans ((Nat.mul_le_mul (hr.trans he) hl).trans_eq ?_)
    ring
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c₁ c₂) c₃) c₄).trans ?_
  change _ ≤ 256 * (n * L)
  omega

/-- Theorem 3.16(i) of arXiv:2601.00209 for either presentation. The logarithmic
factor is `1 + ⌈log₂(37n)⌉`, where `n` counts both sets of records. -/
theorem fast_spec (hQ : Q.OrdConnected) (hX : Presents X Q) :
    Reports (Subtype.val : Q → Point d) (fast X hd).1 ∧
    (fast X hd).2 ≤ 256 * (X.size * fee (37 * X.size)) := by
  refine ⟨?_, fast_cost _ _⟩
  unfold fast
  dsimp only
  rw [fastCandidates_eq, fastClip_eq]
  refine collect_correct hQ hX _ _ ?_ (valid_fastTables hd _ _)
  rw [hX.births]
  exact fun _ => mem_axial hQ hd.2

end TopComb.InitialScaffold.Grid
