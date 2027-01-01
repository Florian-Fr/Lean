module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.RelIso.Basic

/-!
# The descending merge tree

Algorithm 3 of I. Obayashi, arXiv:1712.05103. Store a root pointer for every
node and a list of the labelled edges. An isolated node can be initialized
before the scan since no incident edge is encountered before its insertion.
The list of ridges is in increasing order and is processed from the right.
-/

@[expose] public section

namespace TopComb.VolumeTree

variable {N B : Type*} [LinearOrder N]

/-- Parent links are labelled by the ridge where two components meet. -/
structure Forest (B N : Type*) where
  /-- Representative of the current component of each node. -/
  root : N → N
  /-- Merges recorded as a label, the losing root and its parent. -/
  edges : List (B × N × N)

namespace Forest

variable {S : Forest B N} {x y u v : N} {b : B}

/-- A single edge. -/
def Link (S : Forest B N) (x y : N) : Prop := ∃ b, (b, x, y) ∈ S.edges

/-- Descendant, allowing equality. -/
abbrev Below (S : Forest B N) := Relation.ReflTransGen S.Link

/-- Invariants of the parent links and the root pointers. -/
structure Valid (S : Forest B N) : Prop where
  strict : ∀ ⦃x y⦄, S.Link x y → x < y
  same : ∀ ⦃x y⦄, S.Link x y → S.root x = S.root y
  reaches : ∀ x, S.Below x (S.root x)
  unique : ∀ ⦃b c x y z⦄, (b, x, y) ∈ S.edges → (c, x, z) ∈ S.edges → b = c ∧ y = z

theorem Valid.mono (h : S.Valid) (p : S.Below x y) : x ≤ y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (h.strict e).le

theorem Valid.eq (h : S.Valid) (p : S.Below x y) : S.root x = S.root y := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h.same e)

theorem Valid.fixed (h : S.Valid) (x : N) : S.root (S.root x) = S.root x :=
  (h.eq (h.reaches x)).symm

theorem Valid.not_root (h : S.Valid) (e : S.Link x y) : S.root x ≠ x := by
  intro he
  exact (h.strict e).not_ge ((h.mono (h.reaches y)).trans_eq ((h.same e).symm.trans he))

/-- Join two different roots, from the smaller to the larger. -/
def attach (S : Forest B N) (b : B) (u v : N) : Forest B N where
  root x := if S.root x = u then v else S.root x
  edges := (b, u, v) :: S.edges

theorem below_attach (p : S.Below x y) : (S.attach b u v).Below x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, List.mem_cons_of_mem _ hc⟩) _ _ p

theorem Valid.attach (h : S.Valid) (hu : S.root u = u) (hv : S.root v = v)
    (hlt : u < v) : (S.attach b u v).Valid := by
  constructor
  · rintro x y ⟨c, hc⟩
    rcases List.mem_cons.mp hc with he | he
    · cases he; exact hlt
    · exact h.strict ⟨c, he⟩
  · rintro x y ⟨c, hc⟩
    rcases List.mem_cons.mp hc with he | he
    · cases he; simp [Forest.attach, hu, hv, hlt.ne']
    · simp only [Forest.attach, h.same ⟨c, he⟩]
  · intro x
    have p : (S.attach b u v).Below x (S.root x) := below_attach (h.reaches _)
    by_cases hx : S.root x = u
    · rw [hx] at p
      have he : (S.attach b u v).Link u v := ⟨b, List.mem_cons_self⟩
      simpa [Forest.attach, hx] using p.tail he
    · simpa [Forest.attach, hx] using p
  · intro c d x y z hc hd
    rcases List.mem_cons.mp hc with hc | hc <;> rcases List.mem_cons.mp hd with hd | hd
    · cases hc; cases hd; exact ⟨rfl, rfl⟩
    · cases hc; exact (h.not_root ⟨d, hd⟩ hu).elim
    · cases hd; exact (h.not_root ⟨c, hc⟩ hu).elim
    · exact h.unique hc hd

/-- A nonroot keeps all its descendants when two other components merge. -/
theorem Valid.below_attach_iff (h : S.Valid) (hy : S.root y ≠ y) (u : N)
    (hv : S.root v = v) : (S.attach b u v).Below x y ↔ S.Below x y := by
  refine ⟨fun p => ?_, below_attach⟩
  induction p with
  | refl => exact .refl
  | @tail a z _ e ih =>
    obtain ⟨c, hc⟩ := e
    rcases List.mem_cons.mp hc with he | he
    · cases he; exact (hy hv).elim
    · exact (ih (h.not_root ⟨c, he⟩)).tail ⟨c, he⟩

end Forest
end TopComb.VolumeTree
