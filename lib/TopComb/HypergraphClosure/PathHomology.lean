module

public import TopComb.HypergraphClosure.PathChains

/-!
# Path homology of hypergraphs

Definitions 32 and 33 and Proposition 34 of arXiv:2409.18310v2. The allowed
words are determined by containment of consecutive blocks in the edges.
Mutual refinement therefore gives equality of both path homologies.
-/

@[expose] public section

noncomputable section

namespace TopComb.HypergraphClosure

open List

/-- Definition 32. Each consecutive block of length `q` belongs to a single edge.
A shorter word has no such blocks. -/
def MHyp.Allowed (H : MHyp) (q : ℕ+) (s : List H.V) : Prop :=
  ∀ t : List H.V, t <:+: s → t.length = q.val → ∃ e, ∀ v ∈ t, v ∈ H.inc e

theorem MHyp.allowed_nil (H : MHyp) (q : ℕ+) : H.Allowed q [] := by
  intro t ht hn
  rw [List.infix_nil.mp ht,List.length_nil] at hn
  exact (q.property.ne hn).elim

theorem MHyp.allowed_infix {H : MHyp} {q : ℕ+} {s t : List H.V} (h : H.Allowed q s)
    (ht : t <:+: s) : H.Allowed q t :=
  fun u hu => h u (hu.trans ht)

/-- Definition 33, ordinary (`false`) or regular (`true`) path homology. -/
def MHyp.pathHomology (H : MHyp) (R : Type) [Field R] (regular : Bool) (q : ℕ+) (p : ℕ) :
    ModuleCat R :=
  (Path.complex R regular (H.Allowed q)).homology p

variable {V E D : Type} [Finite V] [Finite E] [Finite D]
variable {a : E → Set V} {b : D → Set V}

/-- The distinct maximal edges, independent of label multiplicity. -/
def maximalEdges (a : E → Set V) : Set (Set V) :=
  {s | Maximal (· ∈ Set.range a) s}

omit [Finite V] [Finite D] in
theorem refines_of_maximalEdges (h : maximalEdges a ⊆ maximalEdges b) : Refines a b := by
  intro e _
  obtain ⟨s,hs,hs'⟩ := (Set.finite_range a).exists_le_maximal (Set.mem_range_self e)
  obtain ⟨d,hd⟩ := (h hs').1
  exact ⟨d,hd.symm ▸ hs⟩

theorem Refines.allowed (h : Refines a b) {q : ℕ+} {s : List V}
    (hs : (MHyp.mk V E a).Allowed q s) : (MHyp.mk V D b).Allowed q s := by
  intro t ht hn
  obtain ⟨e,he⟩ := hs t ht hn
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by rw [hn]; exact q.property)
  obtain ⟨d,hd⟩ := h e ⟨v,he v hv⟩
  exact ⟨d,fun v hv => hd (he v hv)⟩

variable (R : Type) [Field R] (regular : Bool) (q : ℕ+) (p : ℕ)

/-- Repetitions and empty edges are immaterial for every positive density. -/
theorem pathHomology_of_mutual_refinement (h : Refines a b) (k : Refines b a) :
    (MHyp.mk V E a).pathHomology R regular q p =
      (MHyp.mk V D b).pathHomology R regular q p := by
  have he : (MHyp.mk V E a).Allowed q = (MHyp.mk V D b).Allowed q :=
    funext fun _ => propext ⟨h.allowed,k.allowed⟩
  exact congrArg (fun P : List V → Prop => (Path.complex R regular P).homology p) he

/-- **Proposition 34.** On the same vertex set, the maximal edges determine
ordinary and regular path homology in all degrees and at all positive densities. -/
theorem pathHomology_of_maximalEdges (h : maximalEdges a = maximalEdges b) :
    (MHyp.mk V E a).pathHomology R regular q p =
      (MHyp.mk V D b).pathHomology R regular q p :=
  pathHomology_of_mutual_refinement R regular q p
    (refines_of_maximalEdges h.le) (refines_of_maximalEdges h.ge)

end TopComb.HypergraphClosure
