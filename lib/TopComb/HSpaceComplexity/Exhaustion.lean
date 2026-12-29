module

public import TopComb.HSpaceComplexity.Gluing

@[expose] public section

/-!
# Solutions by exhaustion of the parameter space

A sequence of partial solutions becomes locally constant in the stage
index. This gives joint continuity even when the other parameter space
is not locally compact.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

variable {X B E : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]

/-- A solution on an open set with a smaller neighborhood reserved for stabilization. -/
structure Stage (R : B → E → Prop) (p : C(B, X)) (K : Set X) where
  /-- Open domain on the parameter space. -/
  U : Set X
  /-- Neighborhood on which further extensions agree. -/
  W : Set X
  open_U : IsOpen U
  open_W : IsOpen W
  inner : K ⊆ W
  outer : closure W ⊆ U
  /-- The function, with arbitrary values outside the domain. -/
  val : B → E
  cont : ContinuousOn val (p ⁻¹' U)
  valid : ∀ b ∈ p ⁻¹' U, R b (val b)

variable [NormalSpace X] {R : B → E → Prop} {p : C(B, X)} {K L V : Set X}

/-- Extend over a single layer, preserving the old solution on its reserved region. -/
lemma Stage.extend (s : Stage R p K) (cl : IsClosed L) (ov : IsOpen V) (sub : L \ K ⊆ V)
    (patch : Patch R (p ⁻¹' V)) :
    ∃ d : Stage R p L, s.W ⊆ d.W ∧ EqOn d.val s.val (p ⁻¹' s.W) := by
  have dis : Disjoint (closure s.W ∪ Vᶜ) (L \ s.U) := by
    refine disjoint_left.mpr fun x m h => ?_
    have wu : s.W ⊆ s.U := subset_closure.trans s.outer
    rcases m with a | a
    · exact h.2 (s.outer a)
    · exact a (sub ⟨h.1, fun k => h.2 (wu (s.inner k))⟩)
  obtain ⟨t, A, D, oa, od, ha, hd, zero, one⟩ := cutoff
    (isClosed_closure.union ov.isClosed_compl) (cl.sdiff s.open_U) dis
  obtain ⟨h, hover, valid, old, last⟩ := patch.glue s.val s.cont s.valid (t.comp p)
  have eq : EqOn h s.val (p ⁻¹' (s.U ∩ A)) :=
    fun b m => old ⟨m.1, zero (p b) m.2⟩
  let U := s.U ∩ A ∪ s.U ∩ V ∪ V ∩ D
  have ou := s.open_U.inter oa
  have ob := s.open_U.inter ov
  have oc := ov.inter od
  have op : IsOpen U := (ou.union ob).union oc
  have su : s.U ⊆ U := by
    intro x m
    by_cases n : x ∈ V
    · exact Or.inl (Or.inr ⟨m, n⟩)
    · exact Or.inl (Or.inl ⟨m, ha (Or.inr n)⟩)
  have lu : L ⊆ U := by
    intro x m
    by_cases n : x ∈ s.U
    · exact su n
    · exact Or.inr ⟨sub ⟨m, fun k => n (s.outer (subset_closure (s.inner k)))⟩, hd ⟨m, n⟩⟩
  obtain ⟨W, ow, w, hW⟩ := normal_exists_closure_subset (cl.union isClosed_closure) op
    (union_subset lu (s.outer.trans su))
  refine ⟨⟨U, W, op, ow, subset_union_left.trans w, hW, h, ?_, ?_⟩,
    subset_closure.trans (subset_union_right.trans w), ?_⟩
  · unfold U
    rw [preimage_union,
      continuousOn_union_iff_of_isOpen ((ou.union ob).preimage p.continuous) (oc.preimage
        p.continuous)]
    refine ⟨?_, last.mono (fun b m => ⟨m.1, one _ m.2⟩)⟩
    rw [preimage_union, continuousOn_union_iff_of_isOpen (ou.preimage p.continuous)
      (ob.preimage p.continuous)]
    exact ⟨(s.cont.mono (preimage_mono inter_subset_left)).congr eq, hover⟩
  · intro b m
    apply valid
    rcases m with (m | m) | m
    · exact Or.inl m.1
    · exact Or.inl m.1
    · exact Or.inr m.1
  · intro b m
    exact eq ⟨s.outer (subset_closure m), ha (Or.inl (subset_closure m))⟩

/-- Glue an infinite sequence of patches by extending near successive closed sets. -/
lemma solution [Nonempty E] (K : ℕ → Set X) (base : K 0 = ∅) (closed : ∀ n, IsClosed (K n))
    (cover : ∀ x, ∃ n, x ∈ K n)
    (patches : ∀ n, ∃ V, IsOpen V ∧ K (n + 1) \ K n ⊆ V ∧ Patch R (p ⁻¹' V)) :
    ∃ f : C(B, E), ∀ b, R b (f b) := by
  classical
  let start : Stage R p (K 0) :=
    ⟨∅, ∅, isOpen_empty, isOpen_empty, by simp [base], by simp,
      fun _ => Classical.arbitrary E, continuous_const.continuousOn, by simp⟩
  have step (n) (s : Stage R p (K n)) :
      ∃ d : Stage R p (K (n + 1)), s.W ⊆ d.W ∧ EqOn d.val s.val (p ⁻¹' s.W) := by
    obtain ⟨V, o, sub, patch⟩ := patches n
    exact s.extend (closed _) o sub patch
  let d : ∀ n, Stage R p (K n) := Nat.rec start (fun n s => (step n s).choose)
  have ds (n) : (d n).W ⊆ (d (n + 1)).W ∧
      EqOn (d (n + 1)).val (d n).val (p ⁻¹' (d n).W) :=
    (step n (d n)).choose_spec
  have mono : Monotone fun n => (d n).W := monotone_nat_of_le_succ fun n => (ds n).1
  have stable {b : B} {n m} (hn : b ∈ p ⁻¹' (d n).W) (nm : n ≤ m) :
      (d m).val b = (d n).val b := by
    induction m, nm using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact ((ds m).2 (show b ∈ p ⁻¹' (d m).W from mono h hn)).trans ih
  choose j hj using cover
  let f (b : B) := (d (j (p b))).val b
  have eq (n) : EqOn f (d n).val (p ⁻¹' (d n).W) := by
    intro b m
    have k : b ∈ p ⁻¹' (d (j (p b))).W := (d _).inner (hj _)
    exact (stable k (le_max_right n _)).symm.trans (stable m (le_max_left _ _))
  refine ⟨⟨f, continuous_iff_continuousAt.mpr fun b => ?_⟩, fun b => ?_⟩
  · let s := d (j (p b))
    have co : ContinuousOn f (p ⁻¹' s.W) :=
      (s.cont.mono (preimage_mono (subset_closure.trans s.outer))).congr (eq _)
    exact co.continuousAt ((s.open_W.preimage p.continuous).mem_nhds (s.inner (hj _)))
  · let s := d (j (p b))
    exact s.valid b (s.outer (subset_closure (s.inner (hj _))))

end TopComb.HSpaceComplexity
