module

public import TopComb.SphereReconstruction.Complexes
public import TopComb.ShellableCount.Basic

/-!
# Ports at the facets of a shellable sphere

A port at a facet corresponds to one vertex of that facet and leads to
the unique other facet across the opposite ridge. A shelling picks out a
root and a parent port for every nonroot facet.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.SphereReconstruction

namespace TopComb.ShellableCount

/-- A finite graph of facets with their shelling, local indices and parent choices. -/
structure Net (V : Type) (d : ℕ) where
  /-- The dual graph. -/
  graph : SimpleGraph V
  /-- The sets of vertex labels. -/
  face : V → Finset ℕ
  valid : IsFacetGraph graph face d
  /-- The shelling rank. -/
  rank : V → ℕ
  shell : Shells graph (stars face) rank
  /-- Index the vertices of each facet by a common set of ports. -/
  lab : V → Fin d → ℕ
  inj : ∀ v, Function.Injective (lab v)
  onto : ∀ v, ∀ x, x ∈ face v ↔ ∃ i, lab v i = x
  /-- Opposite facet across a port. -/
  next : V → Fin d → V
  step : ∀ v i, Across graph face v (lab v i) (next v i)
  /-- First facet. -/
  root : V
  first : ∀ v, rank root ≤ rank v
  /-- A chosen earlier neighbor for each facet except the root. -/
  par : V → V
  root_eq : par root = root
  earlier : ∀ v, v ≠ root → rank (par v) < rank v
  /-- The port at the parent that leads to this child. -/
  port : V → Fin d
  child : ∀ v, v ≠ root → next (par v) (port v) = v

namespace Net

variable {d : ℕ} {V : Type} (A : Net V d) {u v : V}

theorem mem_lab (v : V) (i : Fin d) : A.lab v i ∈ A.face v :=
  (A.onto v _).mpr ⟨i,rfl⟩

theorem leads (h : A.graph.Adj v u) : ∃ i, A.next v i = u := by
  obtain ⟨x,hx,ha⟩ := A.valid.adj _ _ h
  obtain ⟨i,rfl⟩ := (A.onto v _).mp hx
  exact ⟨i,(A.valid.across v _ (A.mem_lab v i)).unique (A.step v i) ha⟩

theorem adj_par (h : v ≠ A.root) : A.graph.Adj v (A.par v) := by
  have he := (A.step (A.par v) (A.port v)).1
  rw [A.child v h] at he
  exact he.symm

theorem port_unique (hu : u ≠ A.root) (hv : v ≠ A.root) (he : A.par u = A.par v)
    (hp : A.port u = A.port v) : u = v := by
  calc
    u = A.next (A.par u) (A.port u) := (A.child _ hu).symm
    _ = A.next (A.par v) (A.port v) := by rw [he,hp]
    _ = v := A.child _ hv

/-- Existence for any indexed facet graph with a shelling order. -/
theorem exists_net [Finite V] [Nonempty V] (hd : 0 < d) {G : SimpleGraph V}
    {F : V → Finset ℕ} (h : IsFacetGraph G F d) {r : V → ℕ} (hs : Shells G (stars F) r) :
    ∃ A : Net V d, A.face = F := by
  classical
  let e (v) := (F v).equivFinOfCardEq (h.card v)
  let lab := fun v i => ((e v).symm i).val
  have inj : ∀ v, Function.Injective (lab v) :=
    fun v _ _ he => (e v).symm.injective (Subtype.ext he)
  have surj : ∀ v x, x ∈ F v ↔ ∃ i, lab v i = x := by
    intro v x
    refine ⟨fun hx => ⟨e v ⟨x,hx⟩,by simp [lab]⟩,?_⟩
    rintro ⟨i,rfl⟩
    exact ((e v).symm i).property
  have mem (v i) := (surj v (lab v i)).mpr ⟨i,rfl⟩
  choose step hs' using fun v i => (h.across v _ (mem v i)).exists
  obtain ⟨z,_,hz⟩ := Set.exists_min_image Set.univ r (Set.finite_univ) Set.univ_nonempty
  have hz' (v) := hz v (Set.mem_univ v)
  have hall : star F ∅ ∈ stars F := mem_stars (v := z) (Finset.empty_subset _)
  have hex (v : V) : ∃ u : V, ∃ i : Fin d,
      (v = z → u = z) ∧ (v ≠ z → r u < r v ∧ step u i = v) := by
    by_cases hv : v = z
    · exact ⟨z,⟨0,hd⟩,fun _ => rfl,fun hne => (hne hv).elim⟩
    have hv' : r z < r v := lt_of_le_of_ne (hz' v) (hs.1.ne (Ne.symm hv))
    obtain ⟨u,_,ha,he⟩ := hs.2 _ hall v (Finset.empty_subset _) z (Finset.empty_subset _) hv'
    obtain ⟨x,hx,hh⟩ := h.adj u v ha.symm
    obtain ⟨i,rfl⟩ := (surj u x).mp hx
    exact ⟨u,i,fun e => (hv e).elim,fun _ => ⟨he,(h.across _ _ (mem u i)).unique
      (hs' u i) hh⟩⟩
  choose par port hp using hex
  exact ⟨⟨G,F,h,r,hs,lab,inj,surj,step,hs',z,hz',par,(hp z).1 rfl,
    fun v hv => ((hp v).2 hv).1,port,fun v hv => ((hp v).2 hv).2⟩,rfl⟩

end Net
end TopComb.ShellableCount
