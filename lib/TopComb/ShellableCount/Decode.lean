module

public import TopComb.ShellableCount.Symbols

/-!
# Recovering the vertex identifications

A chosen parent already supplies one known edge from a facet to the preceding
union. For any other earlier neighbor, the two edges determine a polygon.
The earlier union identifies the common subface in the two neighbors. Reading
the last facet of its star from either end recovers the missing edge.
-/

@[expose] public section

open Finset TopComb.SphereReconstruction

namespace TopComb.ShellableCount.Net

variable {d : ℕ} {V W : Type} {A : Net V d} {B : Net W d} {e : V ≃ W} {u v : V}

/-- A bijection preserving the tree and the local data. -/
structure Sync (A : Net V d) (B : Net W d) (e : V ≃ W) : Prop where
  first : e A.root = B.root
  par : ∀ v, e (A.par v) = B.par (e v)
  data : ∀ v, A.symbol v = B.symbol (e v)

theorem Sync.agrees_parent (h : A.Sync B e) (hv : v ≠ A.root) :
    A.Agrees B e v (A.par v) := by
  apply Agrees.symm
  refine agrees_of_next (h.data _) (A.child v hv) ?_
  rw [h.par,port_eq (h.data v)]
  exact B.child _ (by rw [← h.first]; exact e.injective.ne hv)

/-- Agreements along earlier edges propagate through every earlier star. -/
theorem agrees_below [Finite V] {t : ℕ}
    (edges : ∀ x, A.rank x < t → ∀ y, A.graph.Adj x y → A.rank y < A.rank x →
      A.Agrees B e x y) (hu : A.rank u < t) (hv : A.rank v < t) : A.Agrees B e u v := by
  intro i j hij
  let R : Finset ℕ := {A.lab u i}
  have hmem (x : V) : x ∈ star A.face R ↔ A.lab u i ∈ A.face x :=
    singleton_subset_iff
  have hu' := (hmem u).mpr (A.mem_lab u i)
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image _ A.rank (Set.toFinite _) ⟨u,hu'⟩
  obtain ⟨k,hk⟩ := (A.onto _ _).mp ((hmem z).mp hz)
  have aux (x : V) (hx : A.rank x < t) (l : Fin d) (hl : A.lab x l = A.lab u i) :
      B.lab (e x) l = B.lab (e z) k := by
    induction x using WellFounded.induction (measure A.rank).wf generalizing l with
    | _ x ih =>
      by_cases hxz : x = z
      · subst x
        rw [A.inj z (hl.trans hk.symm)]
      have hx' := (hmem x).mpr ((A.onto _ _).mpr ⟨l,hl⟩)
      obtain ⟨y,hy,hxy,hr⟩ := A.shell.2 _ (mem_stars hz) x hx' z hz
        ((hmin x hx').lt_of_ne (A.shell.1.ne (Ne.symm hxz)))
      obtain ⟨m,hm⟩ := (A.onto _ _).mp ((hmem y).mp hy)
      exact (edges x hx y hxy hr l m (hl.trans hm.symm)).trans (ih y hr (hr.trans hx) m hm)
  exact (aux u hu i rfl).trans (aux v hv j hij.symm).symm

/-- Inducting over the shelling recovers the gluing across every ridge. -/
theorem Sync.agrees_edge [Finite V] (h : A.Sync B e) (v : V) :
    ∀ w, A.graph.Adj v w → A.rank w < A.rank v → A.Agrees B e v w := by
  induction v using WellFounded.induction (measure A.rank).wf with
  | _ v ih =>
    intro w hw hrw
    have hv : v ≠ A.root := by
      rintro rfl
      exact (A.first w).not_gt hrw
    by_cases hne : A.par v = w
    · subst w
      exact h.agrees_parent hv
    have hru := A.earlier v hv
    obtain ⟨R,hu',hw',hmax⟩ := A.shared_high (A.adj_par hv) hw hne hru hrw
    have hp := (h.agrees_parent hv).view_eq hmax.1 hu'
    have he := (agrees_below (t := A.rank v) (A := A) (B := B) (e := e) ih hru hrw).view_eq
      hu' hw'
    have hb : B.High (e v) (A.view B e v R) := by
      apply high_of_symbol (h.data v)
      rwa [image_slots hmax.1]
    rw [hp, he] at hb
    obtain ⟨i,hi⟩ := A.leads hw.symm
    have hb' : B.High (B.next (e w) i) (A.view B e w R) := by
      apply next_high_of_symbol (h.data w)
      rwa [hi,image_slots hw']
    exact (agrees_of_next (h.data w) hi (hb'.unique hb)).symm

/-- Synchronized nets identify each common vertex in corresponding local slots. -/
theorem Sync.agrees [Finite V] (h : A.Sync B e) (u v : V) : A.Agrees B e u v :=
  agrees_below (t := max (A.rank u) (A.rank v) + 1) (fun x _ => h.agrees_edge x)
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))

end TopComb.ShellableCount.Net
