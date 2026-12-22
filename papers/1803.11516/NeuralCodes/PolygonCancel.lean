module

public import NeuralCodes.PolygonGraft
import NeuralCodes.TreeLift

/-!
# Filling freely trivial polygonal walks

A repeated vertex and a two-edge backtrack can each be shortened by deleting
one intermediate vertex. The deleted vertex is recovered by grafting a triangle
of zero signed chain. If neither deletion is available, the edge word is reduced.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain FreeGroup

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {a b c : V} {p q : List V}

private def Edges (K : AbstractSimplicialComplex V) (b : V) : V → List V → Prop
  | a, [] => K.IsEdge a b
  | a, c :: p => K.IsEdge a c ∧ Edges K b c p

omit [LinearOrder V] in
private theorem edges_append (h : Edges K b a p) (g : Edges K c b q) :
    Edges K c a (p ++ b :: q) := by
  induction p generalizing a with
  | nil => exact ⟨h, g⟩
  | cons x p ih => exact ⟨h.1, ih h.2⟩

private theorem fill_edges {z} (h : Fill K a b p z) : Edges K b a p := by
  induction h with
  | edge e => exact e
  | split _ _ _ ih ig => exact edges_append ih ig

private theorem repeat_fill (h : K.IsEdge a b) : Fill K a b [a] 0 := by
  have hz : oriented ℤ [a, a, b] = 0 := oriented_of_not_nodup ℤ (by simp)
  simpa only [hz, zero_add, List.nil_append] using
    Fill.split (.edge (K.isEdge_self a)) (.edge h) h.isTriangle_left

private theorem back_fill (h : K.IsEdge a c) : Fill K a a [c] 0 := by
  have hz : oriented ℤ [a, c, a] = 0 := oriented_of_not_nodup ℤ (by simp)
  simpa only [hz, zero_add, List.nil_append] using
    Fill.split (.edge h) (.edge h.symm) h.isTriangle_back

/-- The restoration works after any prefix ending at `a`. -/
private def Shorter (K : AbstractSimplicialComplex V) (a b : V) (p : List V) : Prop :=
  ∃ q : List V, q.length < p.length ∧ Edges K b a q ∧
    mk (spell a (p ++ [b])) = mk (spell a (q ++ [b])) ∧
    ∀ x (u : List V), u.getLast?.getD x = a →
      Fill K x b (u ++ q) 0 → Fill K x b (u ++ p) 0

private theorem remove_head (h : Edges K b a p) (hf : Fill K a (p.head?.getD b) [c] 0)
    (he : mk (spell a ((c :: p) ++ [b])) = mk (spell a (p ++ [b]))) :
    Shorter K a b (c :: p) := by
  refine ⟨p, by simp, h, he, ?_⟩
  intro x u hu hfill
  rw [← hu] at hf
  simpa only [List.append_assoc, List.singleton_append] using graft hfill hf

private theorem shorter_cons (e : K.IsEdge a c) (h : Shorter K c b p) :
    Shorter K a b (c :: p) := by
  obtain ⟨q, hq, hw, he, hr⟩ := h
  refine ⟨c :: q, by simpa using hq, ⟨e, hw⟩, ?_, ?_⟩
  · simp only [List.cons_append, spell, ← mul_mk, he]
  · intro x u _ hf
    have hu : (u ++ [c]).getLast?.getD x = c := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    simpa only [List.append_assoc, List.singleton_append] using hr x (u ++ [c]) hu
      (by simpa only [List.append_assoc, List.singleton_append] using hf)

private def Straight (a b : V) (p : List V) : Prop :=
  IsReduced (spell a (p ++ [b])) ∧ (p ≠ [] → dart a (p.head?.getD b) ≠ [])

private theorem reduced_pair (c : V) (hne : a ≠ b) :
    IsReduced (dart a c ++ dart c b) := by
  unfold dart
  split_ifs <;> simp [hne]

private theorem straight_cons (h : Straight c b p) (hc : a ≠ c)
    (hn : a ≠ p.head?.getD b) : Straight a b (c :: p) := by
  refine ⟨?_, fun _ => ?_⟩
  · cases p with
    | nil => simpa only [List.cons_append, List.nil_append, spell, List.append_nil]
        using reduced_pair (b := b) c hn
    | cons d p =>
      have hr : IsReduced (dart c d ++ spell d (p ++ [b])) := h.1
      have hd : dart c d ≠ [] := h.2 (List.cons_ne_nil _ _)
      have hne : a ≠ d := hn
      simpa only [List.cons_append, spell, List.append_assoc] using
        (reduced_pair c hne).append_overlap hr hd
  · change dart a c ≠ []
    rcases lt_or_gt_of_ne hc with hlt | hlt <;> simp [dart, hlt, hlt.not_gt]

private theorem spell_back (a c : V) (l : List V) :
    mk (spell a (c :: a :: l)) = mk (spell a (a :: l)) := by
  simp only [spell, ← mul_mk, dart_inv a c, ← mul_assoc, mul_inv_cancel,
    show dart a a = [] by simp [dart], List.nil_append, one_mul]

private theorem shorter_or_straight (h : Edges K b a p) : Shorter K a b p ∨ Straight a b p := by
  induction p generalizing a with
  | nil =>
    refine .inr ⟨?_, fun h => (h rfl).elim⟩
    simp only [List.nil_append, spell, List.append_nil, dart]
    split_ifs <;> simp
  | cons c p ih =>
    have hac : K.IsEdge a c := h.1
    have hp : Edges K b c p := h.2
    rcases ih hp with hs | hs
    · exact .inl (shorter_cons hac hs)
    by_cases hc : a = c
    · subst c
      have he : K.IsEdge a (p.head?.getD b) := by
        cases p with
        | nil => exact hp
        | cons _ _ => exact hp.1
      refine .inl (remove_head hp (repeat_fill he) ?_)
      simp only [List.cons_append, spell, show dart a a = [] by simp [dart], List.nil_append]
    by_cases he : a = p.head?.getD b
    · left
      cases p with
      | nil =>
        change a = b at he
        subst b
        exact remove_head (K.isEdge_self a) (back_fill hac) (spell_back a c [])
      | cons d p =>
        change a = d at he
        subst d
        have hw : Edges K b a (a :: p) := ⟨K.isEdge_self a, hp.2⟩
        exact remove_head hw (back_fill hac) (spell_back a c (p ++ [b]))
    exact .inr (straight_cons hs hc he)

private theorem edges_cancel {p : List V} (h : Edges K a a p) (he : mk (spell a (p ++ [a])) = 1) :
    Fill K a a p 0 := by
  rcases shorter_or_straight h with ⟨q, hq, hw, hf, hr⟩ | ⟨hs, hn⟩
  · exact hr a [] rfl (edges_cancel hw (hf.symm.trans he))
  obtain ⟨l, hl, hl'⟩ := (Red.exact (L₂ := [])).mp he
  have hnil : spell a (p ++ [a]) = [] := (hs.red_iff_eq.mp hl).symm.trans (Red.nil_iff.mp hl')
  cases p with
  | nil => exact .edge h
  | cons c p =>
    rw [List.cons_append, spell] at hnil
    exact (hn (List.cons_ne_nil _ _) (List.append_eq_nil_iff.mp hnil).1).elim
termination_by p.length

/-- A freely trivial polygonal loop admits a filling with zero signed chain. -/
theorem cancel_fill {z} (h : Fill K a a p z) (he : mk (spell a (p ++ [a])) = 1) :
    Fill K a a p 0 :=
  edges_cancel (fill_edges h) he

end NeuralCodes.Cells
