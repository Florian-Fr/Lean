module

public import TopComb.SphereReconstruction.CycleCuts
public import TopComb.SphereReconstruction.Facets
import Mathlib.Tactic.Tauto

/-!
# Marking edges by a pair of dropped vertices

Compare two realizations of the same facet graph. Fix one vertex label
from each complex. Mark an edge if crossing it in some direction drops
both labels. On every common dual polygon this gives a cut. On a polygon
of the first system, a single marked edge detects a departure from a
star of the second system.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι κ : Type*}

/-- The label lost when crossing an edge of the facet graph. -/
def Drops (F : V → Finset ι) (x : ι) (v w : V) : Prop :=
  x ∈ F v ∧ x ∉ F w

/-- Both labels are dropped in the same direction along the edge. -/
def Mark (F : V → Finset ι) (J : V → Finset κ) (x : ι) (y : κ) (v w : V) : Prop :=
  (Drops F x v w ∧ Drops J y v w) ∨ (Drops F x w v ∧ Drops J y w v)

variable {G : SimpleGraph V} {F : V → Finset ι} {J : V → Finset κ}
  {d e : ℕ} {r : V → ℕ} {U : Set V} {u v w : V} {x : ι} {y : κ}

theorem mark_symm (a b : V) : Mark F J x y a b ↔ Mark F J x y b a := or_comm

theorem IsFacetGraph.drops_across (a : IsFacetGraph G F d) (h : G.Adj v w)
    (hx : Drops F x v w) : Across G F v x w := by
  obtain ⟨z,hz,hz'⟩ := a.adj v w h
  have he : x = z := by_contra fun hn => hx.2 (hz'.2.2 x hx.1 hn)
  exact he.symm ▸ hz'

theorem IsFacetGraph.drops_unique (a : IsFacetGraph G F d)
    (h : G.Adj v w) (hx : Drops F x v w)
    (h' : G.Adj v u) (hx' : Drops F x v u) : w = u :=
  (a.across v x hx.1).unique (a.drops_across h hx) (a.drops_across h' hx')

variable [Finite V]

/-- A label lost at an edge of a dual polygon occurs in precisely the
two consecutive facets at the other edge through its departure vertex. -/
theorem IsFacetGraph.drops_pair (a : IsFacetGraph G F d) (hs : Shells G (stars F) r)
    (hU : U ∈ regularPart G (stars F) 2) (hv : v ∈ U) (hw : w ∈ U)
    (hu : u ∈ U) (h : G.Adj v w) (h' : G.Adj v u) (hne : w ≠ u)
    (hx : Drops F x v w) : ∀ z ∈ U, x ∈ F z ↔ z = v ∨ z = u := by
  have hxu : x ∈ F u := by_contra fun hn => hne (a.drops_unique h hx h' ⟨hx.1,hn⟩)
  let W := U ∩ star F {x}
  have hvW : v ∈ W := ⟨hv,Finset.singleton_subset_iff.mpr hx.1⟩
  have huW : u ∈ W := ⟨hu,Finset.singleton_subset_iff.mpr hxu⟩
  have hwW : w ∉ W := fun hh => hx.2 (Finset.singleton_subset_iff.mp hh.2)
  have hW := a.isStarSystem.inter U hU.1 _ (mem_stars hvW.2) ⟨v,hvW⟩
  have hp : Polygon G U := hU.2.2
  have hvN : G.neighborSet v ∩ W = {u} := by
    refine (Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨h',huW⟩))
    intro z hz
    have hz' : z ∈ G.neighborSet v ∩ U := ⟨hz.1,hz.2.1⟩
    rw [hp.frame_pair hv ⟨h,hw⟩ ⟨h',hu⟩ hne] at hz'
    rcases hz' with he | he
    · exact (hwW (he ▸ hz.2)).elim
    · exact he
  have hdeg (z) (hz : z ∈ W) : (G.neighborSet z ∩ W).ncard ≤ 1 := by
    rw [a.isStarSystem.regular W hW z hz v hvW,hvN,ncard_singleton]
  obtain ⟨m,hm,hmin⟩ := W.toFinite.exists_minimalFor r _ ⟨v,hvW⟩
  have hu' := pair_subset_of_le_one hs hW hdeg hm fun z hz =>
    (le_total _ _).elim id (hmin hz)
  have hsub : W ⊆ insert m (G.neighborSet m ∩ W) := by
    intro z hz
    exact (mem_insert_iff.mp (hu' hz)).imp id (fun he => ⟨he,hz⟩)
  have hle : W.ncard ≤ 2 :=
    (ncard_le_ncard hsub).trans ((ncard_insert_le _ _).trans (Nat.add_le_add_right (hdeg m hm) _))
  have he : W = {v,u} :=
    (eq_of_subset_of_ncard_le (insert_subset hvW (singleton_subset_iff.mpr huW))
      (by rw [ncard_pair h'.ne]; exact hle)).symm
  intro z hz
  change x ∈ F z ↔ z ∈ ({v,u} : Set V)
  rw [← he]
  exact ⟨fun hzx => ⟨hz,Finset.singleton_subset_iff.mpr hzx⟩,
    fun hz' => Finset.singleton_subset_iff.mp hz'.2⟩

/-- On a common polygon, every paired marking is a cut. If there is a
mark, the two labels have identical occurrence sets on this polygon. -/
theorem mark_cut_common (a : IsFacetGraph G F d) (b : IsFacetGraph G J e)
    (hs : Shells G (stars F) r) (ht : Shells G (stars J) r)
    (hU : U ∈ regularPart G (stars F) 2) (hU' : U ∈ regularPart G (stars J) 2)
    (x : ι) (y : κ) : IsCut G U (Mark F J x y) := by
  by_cases h : ∃ v ∈ U, ∃ w ∈ U, G.Adj v w ∧ Drops F x v w ∧ Drops J y v w
  · obtain ⟨v,hv,w,hw,hvw,hx,hy⟩ := h
    obtain ⟨u,hu,hne⟩ : ∃ u ∈ G.neighborSet v ∩ U, w ≠ u := by
      by_contra! he
      have hle := (ncard_le_one_iff (toFinite (G.neighborSet v ∩ U))).mpr
        (fun ha hb => (he _ ha).symm.trans (he _ hb))
      rw [hU.2.2 _ hv] at hle
      omega
    have fx := a.drops_pair hs hU hv hw hu.2 hvw hu.1 hne hx
    have jy := b.drops_pair ht hU' hv hw hu.2 hvw hu.1 hne hy
    refine ⟨fun z => x ∈ F z,?_⟩
    intro i hi j hj _
    dsimp only [Mark,Drops]
    rw [fx _ hi,fx _ hj,jy _ hi,jy _ hj]
    tauto
  · refine ⟨fun _ => False,?_⟩
    intro i hi j hj hij
    refine ⟨fun _ hm => ?_,fun _ => Iff.rfl⟩
    rcases hm with hm | hm
    · exact h ⟨i,hi,j,hj,hij,hm⟩
    · exact h ⟨j,hj,i,hi,hij.symm,hm⟩

end TopComb.SphereReconstruction
