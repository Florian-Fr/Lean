module

public import TopComb.ScaffoldBounds.Axes
public import Mathlib.Order.Preorder.Finite

/-!
# Presentations of intervals and assembly from witness tables

Definition 3.14 of arXiv:2601.00209 specifies the minima of an interval and of
its upward closure minus the interval. The alternative input for a finite interval
gives its minima and maxima.
-/

@[expose] public section

open Finset CategoryTheory

namespace TopComb.InitialScaffold.Grid

/-- The second set lists deaths when `upper = false` and maxima when `upper = true`. -/
structure Records (d : ℕ) where
  /-- Minimal elements of the interval. -/
  births : Finset (Point d)
  /-- Deaths or maximal elements. -/
  boundary : Finset (Point d)
  /-- Whether the boundary lists maxima. -/
  upper : Bool

variable {d : ℕ} {Q : Set (Point d)} {X : Records d}

/-- Number of input records. -/
def Records.size (X : Records d) := #X.births + #X.boundary

/-- Membership determined by the two input sets. -/
def Records.contains (X : Records d) (p : Point d) : Prop :=
  (∃ m ∈ X.births, m ≤ p) ∧
    if X.upper then (∃ m ∈ X.boundary, p ≤ m) else ¬ (∃ m ∈ X.boundary, m ≤ p)

/-- The input encodes the lattice subset `Q`. -/
structure Presents (X : Records d) (Q : Set (Point d)) : Prop where
  births : X.births = minima Q
  mem : ∀ p, X.contains p ↔ p ∈ Q

/-- The upset of points above the interval but outside it. -/
def deaths (Q : Set (Point d)) : Set (Point d) := {p | (∃ q ∈ Q, q ≤ p) ∧ p ∉ Q}

/-- Definition 3.14 of arXiv:2601.00209, the upset presentation. -/
noncomputable def upset (Q : Set (Point d)) : Records d := ⟨minima Q, minima (deaths Q), false⟩

/-- A finite interval presented by its extrema. -/
noncomputable def extrema (Q : Set (Point d)) (hf : Q.Finite) : Records d :=
  ⟨minima Q, (show {p | Maximal (· ∈ Q) p}.Finite from
    hf.subset (fun _ h => h.1)).toFinset, true⟩

theorem birth_le {p : Point d} (hp : p ∈ Q) : ∃ m ∈ minima Q, m ≤ p := by
  obtain ⟨m, hm, hl⟩ := exists_min_le (⟨p, hp⟩ : Q)
  exact ⟨_, (mem_minima_iff m).mpr hm, hl⟩

theorem presents_upset (hQ : Q.OrdConnected) : Presents (upset Q) Q := by
  refine ⟨rfl, fun p => ?_⟩
  simp only [Records.contains, upset, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨⟨m, hm, hl⟩, hn⟩
    by_contra hp
    exact hn (birth_le (show p ∈ deaths Q from ⟨⟨m, (mem_minima.mp hm).1, hl⟩, hp⟩))
  · intro hp
    refine ⟨birth_le hp, ?_⟩
    rintro ⟨m, hm, hl⟩
    obtain ⟨⟨q, hq, hqm⟩, hn⟩ := (mem_minima.mp hm).1
    exact hn (hQ.out hq hp ⟨hqm, hl⟩)

theorem presents_extrema (hQ : Q.OrdConnected) (hf : Q.Finite) :
    Presents (extrema Q hf) Q := by
  refine ⟨rfl, fun p => ?_⟩
  simp only [Records.contains, extrema, ite_true, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨m, hm, hl⟩, ⟨a, ha, hu⟩⟩
    exact hQ.out (mem_minima.mp hm).1 ha.1 ⟨hl, hu⟩
  · intro hp
    obtain ⟨a, hl, ha⟩ := hf.exists_le_maximal hp
    exact ⟨birth_le hp, a, ha, hl⟩

/-- Membership is decidable by finite search through the records. -/
instance (X : Records d) : DecidablePred X.contains := by
  intro p
  unfold Records.contains
  split <;> infer_instance

/-- Filter a finite set of candidates using the presentation. -/
def clip (X : Records d) (C : Finset (Point d)) : Finset (Point d) :=
  C.filter X.contains

theorem mem_clip (hX : Presents X Q) {C : Finset (Point d)} {p : Point d} :
    p ∈ clip X C ↔ p ∈ C ∧ p ∈ Q := by
  rw [clip, mem_filter, hX.mem]

/-- Construct the rows from the tables and count target visits and stack operations. -/
noncomputable def collect (C : Finset (Point d)) (W : Point d → Table d) :
    Rows (Point d) × ℕ :=
  (assemble C (fun p => (readRow (W p)).1), ∑ p ∈ C, (1 + (readRow (W p)).2))

theorem collect_cost (C : Finset (Point d)) (W : Point d → Table d) :
    (collect C W).2 ≤ #C * (1 + (2 * d + d * d)) := by
  rw [← Nat.nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun p _ => Nat.add_le_add_left (readRow_cost _) _)

theorem collect_correct (hQ : Q.OrdConnected) (hX : Presents X Q)
    (C : Finset (Point d)) (W : Point d → Table d)
    (hc : ∀ q : Q, ¬ IsConnected (Set.Iio q) → q.val ∈ C)
    (hw : ∀ p ∈ clip X C, Valid X.births p (W p)) :
    Reports (Subtype.val : Q → Point d) (collect (clip X C) W).1 := by
  apply assemble_correct Subtype.val_injective
  · exact fun a ha => ⟨⟨a, ((mem_clip hX).mp ha).2⟩, rfl⟩
  · exact fun y hy => (mem_clip hX).mpr ⟨hc y hy, y.property⟩
  · intro q hq
    have hv := hw q.val hq
    rw [hX.births] at hv
    exact hv.sources hQ

end TopComb.InitialScaffold.Grid
