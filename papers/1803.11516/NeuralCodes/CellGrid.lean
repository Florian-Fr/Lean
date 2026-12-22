module

public import NeuralCodes.CellCode

/-!
# Enumerating the edges and cone triangles of a presentation complex

The grid has three rows, including both endpoints of the vertical edges.
Testing adjacency on pairs of grid points lists every edge in both directions.
A traversal of an attaching cycle lists the triangles at its apex.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex TopComb.GridCycles Primrec

/-- The points in columns zero through `N`. -/
def points (N : ℕ) : List Pt :=
  (List.range (N + 1)).flatMap fun x => (List.range 3).map fun y => (x, y)

private theorem mem_points (N : ℕ) (u : Pt) : u ∈ points N ↔ u.1 ≤ N ∧ u.2 ≤ 2 := by
  rcases u with ⟨x, y⟩
  simp [points, Nat.lt_succ_iff]

private theorem points_prim : Primrec points := by
  refine Primrec.list_flatMap (list_range.comp succ) ?_
  exact (Primrec.list_map (.const (List.range 3)) ((snd.comp fst).pair snd).to₂).to₂

private theorem adj_prim : PrimrecRel Adj := by
  have hx : Primrec (fun x : Pt × Pt => x.1.1) := fst.comp fst
  have hy : Primrec (fun x : Pt × Pt => x.1.2) := snd.comp fst
  have ha : Primrec (fun x : Pt × Pt => x.2.1) := fst.comp snd
  have hb : Primrec (fun x : Pt × Pt => x.2.2) := snd.comp snd
  exact ((Primrec.eq.comp hy hb).and
    ((Primrec.eq.comp ha (succ.comp hx)).or (Primrec.eq.comp hx (succ.comp ha)))).or
    ((Primrec.eq.comp hx ha).and
      ((Primrec.eq.comp hb (succ.comp hy)).or (Primrec.eq.comp hy (succ.comp hb))))

/-- Emit an edge exactly when its endpoints are adjacent. -/
def edgeAt (u v : Pt) : List (List U) :=
  letI : Decidable (Adj u v) := by unfold Adj; infer_instance
  if Adj u v then [[Sum.inl u, Sum.inl v]] else []

private theorem edgeAt_prim : Primrec₂ edgeAt := by
  let : DecidablePred (fun p : Pt × Pt => Adj p.1 p.2) := by
    intro p
    unfold Adj
    infer_instance
  exact Primrec.ite (adj_prim.comp fst snd)
    (list_cons.comp (list_cons.comp (sumInl.comp fst)
      (list_cons.comp (sumInl.comp snd) (.const []))) (.const [])) (.const [])

/-- Both orientations of every edge of the rectangular grid. -/
def edges (N : ℕ) : List (List U) :=
  (points N).flatMap fun u => (points N).flatMap (edgeAt u)

theorem edges_prim : Primrec edges :=
  list_flatMap points_prim
    (list_flatMap (points_prim.comp fst) (edgeAt_prim.comp (snd.comp fst) snd).to₂).to₂

theorem mem_edges (N : ℕ) (m : Finset U) :
    (∃ l ∈ edges N, l.toFinset = m) ↔
      ∃ u v : Pt, (u.1 ≤ N ∧ u.2 ≤ 2) ∧ (v.1 ≤ N ∧ v.2 ≤ 2) ∧
        Adj u v ∧ m = {Sum.inl u, Sum.inl v} := by
  simp only [edges, List.mem_flatMap, mem_points]
  constructor
  · rintro ⟨l, ⟨u, hu, v, hv, h⟩, rfl⟩
    refine ⟨u, v, hu, hv, ?_⟩
    unfold edgeAt at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by assumption, by simp⟩
    · contradiction
  · rintro ⟨u, v, hu, hv, ha, rfl⟩
    exact ⟨[Sum.inl u, Sum.inl v], ⟨u, hu, v, hv, by simp [edgeAt, ha]⟩, by simp⟩

/-- The triangles of the cone, in order around the attaching cycle. -/
def triangles (s : Spec) : List (List U) :=
  (List.range s.len).map fun i => [Sum.inr s, Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))]

theorem triangles_prim : Primrec triangles :=
  list_map (list_range.comp len_prim)
    (list_cons.comp (sumInr.comp fst)
      (list_cons.comp (sumInl.comp (cyc_prim.comp fst snd))
        (list_cons.comp (sumInl.comp (cyc_prim.comp fst (succ.comp snd))) (.const [])))).to₂

theorem mem_triangles (s : Spec) (m : Finset U) :
    (∃ l ∈ triangles s, l.toFinset = m) ↔
      ∃ i < s.len, m = {Sum.inr s, Sum.inl (s.cyc i), Sum.inl (s.cyc (i + 1))} := by
  simp only [triangles, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩

end NeuralCodes.Cells
