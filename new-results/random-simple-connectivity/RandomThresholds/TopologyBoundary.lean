import RandomThresholds.TopologySheets
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Actual boundary incidence in normalized weak triangular sheets. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds

open scoped BigOperators

/-- A finite connected graph with all degrees one or two has zero or two
degree-one vertices. In particular this applies to each genuine vertex link. -/
theorem connected_degree_one_count {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ x, G.degree x = 1 ∨ G.degree x = 2) :
    (Finset.univ.filter (fun x => G.degree x = 1)).card = 0 ∨
    (Finset.univ.filter (fun x => G.degree x = 1)).card = 2 := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdiff (x : A) : G.degree x + (if G.degree x = 1 then 1 else 0) = 2 := by
    rcases hd x with h | h <;> simp [h]
  have hsum' : (∑ x : A, G.degree x) +
      (Finset.univ.filter (fun x => G.degree x = 1)).card = 2 * Fintype.card A := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset A) = Finset.univ)
      (fun x _ => hdiff x)
    rw [Finset.sum_add_distrib] at h
    simpa [Finset.sum_boole, Nat.mul_comm] using h
  have he := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at he
  omega

namespace TriComplex
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

abbrev LinkGraph (c : Cell V E F) := edgeGraph (X.baryLink c)

noncomputable local instance (c : Cell V E F) :
    Fintype {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c} :=
  Fintype.ofFinite _

theorem linkGraph_connected (c : Cell V E F) (hc : IsConnectedComplex (X.baryLink c)) :
    (X.LinkGraph c).Connected := by
  classical
  obtain ⟨⟨x,hx⟩,hconn⟩ := hc
  let : Nonempty {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c} := ⟨⟨x,hx⟩⟩
  constructor
  intro u v
  have key : ∀ a (ha : ({a} : Finset (Cell V E F)) ∈ X.baryLink c) b,
    Relation.ReflTransGen (fun a b => ({a,b} : Finset (Cell V E F)) ∈ X.baryLink c) a b →
    ∀ hb, (X.LinkGraph c).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro a ha b hab
    induction hab with
    | refl => exact fun _ => .refl _
    | @tail b d _ hbd ih =>
      intro hd
      have hb := X.link_pair_singleton hbd
      refine (ih hb).trans ?_
      by_cases h : b = d
      · subst d; exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨fun e => h (congrArg Subtype.val e),hbd⟩
  exact key u.1 u.2 v.1 (hconn _ _ u.2 v.2) v.2

theorem linkGraph_degree_encard (c : Cell V E F)
    (u : {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c})
    [DecidableRel (X.LinkGraph c).Adj] :
    ((X.LinkGraph c).degree u : ℕ∞) =
      (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 {c,u.1}).encard := by
  classical
  have hu := (mem_link_singleton (by simp)).mp u.2
  rw [← encard_incidentFacets_link hu.1]
  rcases ncard_neighborSet_edgeGraph u with h | h
  · simpa [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card] using h
  · exact (h (Set.toFinite _)).elim

theorem linkGraph_degree_one_or_two
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (c : Cell V E F)
    (u : {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c})
    [DecidableRel (X.LinkGraph c).Adj] :
    (X.LinkGraph c).degree u = 1 ∨ (X.LinkGraph c).degree u = 2 := by
  classical
  have hu := (mem_link_singleton (by simp)).mp u.2
  have hr : X.barycentric.toPreAbstractSimplicialComplex.IsRidge 2 {c,u.1} :=
    isRidge_iff.mpr ⟨hu.2,Finset.card_pair (by simpa using hu.1)⟩
  have H := (isWeakPseudomanifold_iff.mp (X.barycentric_weak he hv hd)).2 hr
  rw [← X.linkGraph_degree_encard c u] at H
  have hle : (X.LinkGraph c).degree u ≤ 2 := by exact_mod_cast H
  obtain ⟨f,i,b,hs⟩ := X.face_subset_fullFlag he hv {c,u.1} hu.2
  have hmem : X.fullFlag f i b ∈
      X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 {c,u.1} :=
    mem_incidentFacets_iff.mpr ⟨X.fullFlag_face f i b,hs,X.fullFlag_card f i b⟩
  have hpos : 0 < (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 {c,u.1}).encard :=
    Set.encard_pos.mpr ⟨_,hmem⟩
  rw [← X.linkGraph_degree_encard c u] at hpos
  have hp : 0 < (X.LinkGraph c).degree u := by exact_mod_cast hpos
  omega

/-- In every genuine connected link of a weak sheet, the number of
boundary ridges through the central cell is zero or two. -/
theorem linkGraph_free_count
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (c : Cell V E F) (hc : IsConnectedComplex (X.baryLink c))
    [DecidableRel (X.LinkGraph c).Adj] :
    let N := (Finset.univ.filter (fun u => (X.LinkGraph c).degree u = 1)).card
    N = 0 ∨ N = 2 :=
  connected_degree_one_count (X.LinkGraph c) (X.linkGraph_connected c hc)
    (fun u => X.linkGraph_degree_one_or_two he hv hd c u)

theorem encard_vertexEdge_two
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (e : E) (b : Bool) (hdeg : X.degree e = 2) :
    (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b)).encard = 2 := by
  classical
  obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp hdeg
  have hfi : X.incident e f := by
    have hh : f ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  have hgi : X.incident e g := by
    have hh : g ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨i,hi⟩ := hfi
  obtain ⟨j,hj⟩ := hgi
  have heq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b) =
      {X.fullFlag f i b, X.fullFlag g j b} := by
    ext s
    rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,hsub,hc⟩
      obtain ⟨a,k,c,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
      obtain ⟨heq,hbc⟩ := (X.edgeFlag_sub_fullFlag_iff e b a k c).mp hsub
      subst c
      have hh : a ∈ Finset.univ.filter (fun a => X.incident e a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a,⟨k,heq.symm⟩⟩
      rw [hset] at hh
      simp at hh
      rcases hh with hfa | hga
      · subst a
        left
        have hk := X.edge_inj f (heq.symm.trans hi.symm)
        subst k
        rfl
      · subst a
        right
        have hk := X.edge_inj g (heq.symm.trans hj.symm)
        subst k
        rfl
    · rintro (rfl | rfl)
      · exact ⟨X.fullFlag_face _ _ _, (X.edgeFlag_sub_fullFlag_iff e b f i b).mpr ⟨hi.symm,rfl⟩, X.fullFlag_card _ _ _⟩
      · exact ⟨X.fullFlag_face _ _ _, (X.edgeFlag_sub_fullFlag_iff e b g j b).mpr ⟨hj.symm,rfl⟩, X.fullFlag_card _ _ _⟩
  rw [heq, Set.encard_pair]
  intro h
  have h' := X.fullFlag_injective (a₁ := (f,i,b)) (a₂ := (g,j,b)) h
  exact hfg (congrArg Prod.fst h')


/-- Exact free edge count at one normalized vertex, expressed on original
edge identities (parallel edges remain distinct). -/
theorem boundary_degree [DecidablePred (fun e : E => X.degree e = 1)]
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (v : V) (hc : IsConnectedComplex (X.baryLink (.vertex v))) :
    let N := (Finset.univ.filter (fun e : E => X.degree e = 1 ∧
       ∃ b, X.endpoint e b = v)).card
    N = 0 ∨ N = 2 := by
  classical
  let c : Cell V E F := .vertex v
  let G := X.LinkGraph c
  let P := {e : E // X.degree e = 1 ∧ ∃ b, X.endpoint e b = v}
  let Q := {u : {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c} // G.degree u = 1}
  have eq1 (e : E) (b : Bool) (hb : X.endpoint e b = v) (h : X.degree e = 1) :
      ∃ u : {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c},
        u.1 = Cell.edge e ∧ G.degree u = 1 := by
    have hmem : ({Cell.edge e} : Finset (Cell V E F)) ∈ X.baryLink c := by
      apply (mem_link_singleton (by simp)).mpr
      refine ⟨by simp [c],?_⟩
      obtain ⟨f,i,hi⟩ := he e
      exact (X.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces
        (X.fullFlag_face f i b)).2 (by simp [c,fullFlag,hi,hb]) (by simp)
    let u : {u // ({u} : Finset (Cell V E F)) ∈ X.baryLink c} := ⟨.edge e,hmem⟩
    refine ⟨u,rfl,?_⟩
    have h' := X.linkGraph_degree_encard c u
    rw [show ({c,u.1} : Finset (Cell V E F)) = X.edgeFlag e b by simp [c,u,edgeFlag,hb],
      X.encard_vertexEdge_free he hv e b h] at h'
    exact_mod_cast h'
  have eq2 (u : Q) : ∃ e : P, u.1.1 = Cell.edge e.1 := by
    have hdeg := X.linkGraph_degree_encard c u.1
    change ((G.degree u.1 : ℕ) : ℕ∞) = _ at hdeg
    rw [u.2] at hdeg
    have hu := (mem_link_singleton (by simp)).mp u.1.2
    obtain ⟨f,i,b,hs⟩ := X.face_subset_fullFlag he hv {c,u.1.1} hu.2
    have hcv := hs (show c ∈ ({c,u.1.1} : Finset (Cell V E F)) by simp)
    have huv := hs (show u.1.1 ∈ ({c,u.1.1} : Finset (Cell V E F)) by simp)
    simp [c,fullFlag] at hcv
    simp [fullFlag] at huv
    rcases huv with hh | hh | hh
    · exact (hu.1 (by simp [c,hh,hcv])).elim
    · let e := (X.boundary f i).1
      have hj : X.endpoint e b = v := hcv.symm
      have hc1 : X.degree e = 1 := by
        rcases hd e with h | h
        · exact h
        · rw [show ({c,u.1.1} : Finset (Cell V E F)) = X.edgeFlag e b by simp [c,hh,edgeFlag,hj,e],
            X.encard_vertexEdge_two he hv e b h] at hdeg
          norm_num at hdeg
      exact ⟨⟨e,hc1,b,hj⟩,hh⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      rw [show ({c,u.1.1} : Finset (Cell V E F)) = {Cell.vertex (X.corner f j),Cell.face f}
          by simp [c,hh,hj,hcv,corner], X.encard_vertexFace_ridge he hv f j] at hdeg
      norm_num at hdeg
  let map : P → Q := fun e =>
    let h := eq1 e.1 (Classical.choose e.2.2) (Classical.choose_spec e.2.2) e.2.1
    ⟨Classical.choose h,(Classical.choose_spec h).2⟩
  have hmap (e : P) : (map e).1.1 = Cell.edge e.1 := by
    exact (Classical.choose_spec (eq1 e.1 (Classical.choose e.2.2)
      (Classical.choose_spec e.2.2) e.2.1)).1
  have hb : Function.Bijective map := by
    refine ⟨?_,?_⟩
    · intro a b h
      have hh := congrArg (fun u : Q => u.1.1) h
      rw [hmap,hmap] at hh
      exact Subtype.ext (Cell.edge.inj hh)
    · intro u
      obtain ⟨e,heq⟩ := eq2 u
      exact ⟨e,Subtype.ext (Subtype.ext ((hmap e).trans heq.symm))⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective map hb)
  have hcount := X.linkGraph_free_count he hv hd c hc
  change (Finset.univ.filter (fun e : E => X.degree e = 1 ∧ ∃ b, X.endpoint e b = v)).card = 0 ∨ _ 
  simp only [P,Q,Fintype.card_subtype] at hcard
  rw [hcard]
  exact hcount

end TriComplex
end RandomThresholds
