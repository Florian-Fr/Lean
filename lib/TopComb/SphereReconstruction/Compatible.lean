module

public import TopComb.SphereReconstruction.ShellingCuts
public import TopComb.SphereReconstruction.Coloring

/-!
# Compatible families of frame systems

Definitions 4.4 and 4.6 of arXiv:2401.04220v2. A family specifies
the systems of ranks 2 through d−1. Inclusion for successive frames
implies inclusion for arbitrary nested frames. A rank-(d−1) member
can thus separate a polygon from any edge leaving it.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι : Type*}

/-- The systems in Definition 4.6. Compatibility is required only at
consecutive ranks, for nested frames with the same root. -/
structure Compatible (G : SimpleGraph V) (d : ℕ) (P : ℕ → Set (Set V)) : Prop where
  /-- Every frame of the specified rank is in exactly one regular member. -/
  system : ∀ k, 2 ≤ k → k < d → IsFrameSystem G k (P k)
  /-- Inclusion of frames of successive ranks forces inclusion of their members. -/
  step : ∀ k, 2 ≤ k → k+1 < d → ∀ U ∈ P k, ∀ T ∈ P (k+1), ∀ v ∈ U ∩ T,
    G.neighborSet v ∩ U ⊆ T → U ⊆ T

/-- Definition 4.4 for all the systems in the family. -/
def StarLike (G : SimpleGraph V) (F : V → Finset ι) (d : ℕ) (P : ℕ → Set (Set V)) : Prop :=
  ∀ O, Good G (stars F) O → ∀ k, 2 ≤ k → k < d →
    ∀ U ∈ P k, ∃! v, IsSink O U v

/-- All members of the family in the nontrivial ranks. -/
def members (d : ℕ) (P : ℕ → Set (Set V)) : Set (Set V) :=
  {U | ∃ k, 2 ≤ k ∧ k < d ∧ U ∈ P k}

variable [Finite V] {G : SimpleGraph V} {F : V → Finset ι} {P : ℕ → Set (Set V)}
  {d k l : ℕ} {r : V → ℕ} {U T Y : Set V} {v w u : V}

theorem StarLike.shells (b : StarLike G F d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) : Shells G (members d P) r := by
  have h : Good G (members d P) (toward G r) := by
    refine ⟨acyclic_toward G hs.1,?_⟩
    rintro X ⟨k,hk,hk',hX⟩
    exact b _ (hs.good a.isStarSystem) k hk hk' X hX
  exact h.shells hs.1 fun _ _ ht => ht.2

theorem Compatible.frame (b : Compatible G d P) (hk : 2 ≤ k) (hk' : k < d)
    (v : V) (R : Set V) (hR : R ⊆ G.neighborSet v) (hr : R.ncard = k) :
    ∃ T ∈ P k, v ∈ T ∧ G.neighborSet v ∩ T = R := by
  have h := b.system k hk hk'
  obtain ⟨T,⟨hT,hte⟩,_⟩ := h.existsUnique v R hR hr
  have hvT := hte (mem_insert v R)
  exact ⟨T,hT,hvT,(eq_of_subset_of_ncard_le
    (subset_inter hR ((subset_insert _ _).trans hte))
    (by rw [h.regular T hT v hvT,hr])).symm⟩

theorem Compatible.nested (b : Compatible G d P) (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : l < d) (hU : U ∈ P k) (hT : T ∈ P l) (hv : v ∈ U ∩ T)
    (hs : G.neighborSet v ∩ U ⊆ T) : U ⊆ T := by
  have hu := (b.system k hk (hkl.trans_lt hl)).regular U hU v hv.1
  induction l, hkl using Nat.le_induction generalizing T with
  | base =>
    have h := (b.system k hk hl).existsUnique v _ inter_subset_left hu
    have he : U = T := h.unique ⟨hU,insert_subset hv.1 inter_subset_right⟩
      ⟨hT,insert_subset hv.2 hs⟩
    exact he.le
  | succ l hkl ih =>
    have ht := (b.system _ (hk.trans (hkl.trans (Nat.le_succ _))) hl).regular T hT v hv.2
    obtain ⟨w,hw,hn⟩ := sdiff_nonempty_of_ncard_lt_ncard
      (s := G.neighborSet v ∩ U) (t := G.neighborSet v ∩ T) (by rw [hu,ht]; omega)
    have hc := ncard_sdiff_singleton_add_one hw
    rw [ht] at hc
    obtain ⟨R,hR,hvR,he⟩ := b.frame (hk.trans hkl) (by omega) v _
      (sdiff_subset.trans inter_subset_left) (Nat.add_right_cancel hc)
    have hsub : G.neighborSet v ∩ U ⊆ R := by
      intro i hi
      apply (he.symm.trans_subset inter_subset_right)
      exact ⟨⟨hi.1,hs hi⟩,fun e => hn ((show i = w from e) ▸ hi)⟩
    exact (ih (by omega) hR ⟨hv.1,hvR⟩ hsub).trans
      (b.step l (hk.trans hkl) hl _ hR _ hT v ⟨hvR,hv.2⟩
        (he.trans_subset (sdiff_subset.trans inter_subset_right)))

theorem Compatible.separate (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hd : 3 ≤ d) (hT : T ∈ P 2) (hv : v ∈ T) (hvw : G.Adj v w) (hw : w ∉ T) :
    ∃ Y ∈ P (d-1), T ⊆ Y ∧ w ∉ Y := by
  have hc := ncard_sdiff_singleton_add_one (show w ∈ G.neighborSet v from hvw)
  rw [a.ncard_neighborSet] at hc
  obtain ⟨Y,hY,hvY,he⟩ := b.frame (k := d-1) (by omega) (by omega) v
    (G.neighborSet v \ {w}) sdiff_subset (by omega)
  refine ⟨Y,hY,b.nested le_rfl (by omega) (by omega) hT hY ⟨hv,hvY⟩ ?_,fun h => ?_⟩
  · intro i hi
    exact (he.symm.trans_subset inter_subset_right) ⟨hi.1,fun h => hw (h ▸ hi.2)⟩
  · have : w ∈ G.neighborSet v ∩ Y := ⟨hvw,h⟩
    rw [he] at this
    exact this.2 rfl

theorem Compatible.other_neighbor (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hd : 3 ≤ d) (hY : Y ∈ P (d-1)) (hv : v ∈ Y)
    (hvw : G.Adj v w) (hw : w ∉ Y) (hvu : G.Adj v u) (hne : w ≠ u) : u ∈ Y := by
  have hc := (b.system (d-1) (by omega) (by omega)).regular _ hY _ hv
  have hsub : insert w (G.neighborSet v ∩ Y) ⊆ G.neighborSet v :=
    insert_subset hvw inter_subset_left
  have he := eq_of_subset_of_ncard_le hsub (by
    have hn : w ∉ G.neighborSet v ∩ Y := fun h => hw h.2
    rw [a.ncard_neighborSet,ncard_insert_of_notMem hn,hc]
    omega)
  have hu : u ∈ insert w (G.neighborSet v ∩ Y) := he.symm ▸ (show u ∈ G.neighborSet v from hvu)
  exact ((mem_insert_iff.mp hu).resolve_left hne.symm).2

end TopComb.SphereReconstruction
