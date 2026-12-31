import RandomThresholds.LocalGlobalCotree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Actual finite simple graph of the dual complement. The edge count is
identified with the number of non-tree domain sides using the fact that
in a simplicial triangulation two distinct triangles share at most one
edge. Combined with the sphere Euler count, complementary connectivity
makes this graph a tree. No graph tree theorem is assumed in the endpoint:
Mathlib's proved connected-and-cardinality criterion is applied. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E V : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq V]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- Actual complementary dual graph on the finite domain faces. -/
def dualGraph (tree : Finset E) : SimpleGraph ↥D.faces where
  Adj f g := f ≠ g ∧ D.ComplementAdj tree f g
  symm := ⟨by
    intro f g h
    obtain ⟨hne,hf,hg,e,he,hfe,hge⟩ := h
    exact ⟨hne.symm,hg,hf,e,he,hge,hfe⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Lifting finite dual connectivity to the actual graph. -/
theorem dualGraph_connected (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces) (hne : D.faces.Nonempty)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f)) :
    (D.dualGraph T.edges).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ?_⟩
  · intro f g
    -- The path endpoints all lie among actual faces.
    have hLift : ∀ {x : F}, Relation.ReflTransGen (D.ComplementAdj T.edges) f.val x →
        ∀ hx : x ∈ D.faces, (D.dualGraph T.edges).Reachable f ⟨x,hx⟩ := by
      intro x hp
      induction hp with
      | refl => intro _; exact SimpleGraph.Reachable.refl f
      | @tail a b hp hab ih =>
        intro hb
        have ha := hab.1
        have hprev := ih ha
        by_cases heq : a = b
        · subst b; exact hprev
        · exact hprev.trans (SimpleGraph.Adj.reachable (by
            change (⟨a,ha⟩ : ↥D.faces) ≠ ⟨b,hb⟩ ∧ D.ComplementAdj T.edges a b
            exact ⟨fun h => heq (congrArg Subtype.val h),hab⟩))
    exact hLift (D.complementary_dual_connected ends T hclosed hconn hfaces f.val f.property g.val g.property) g.property
  · exact ⟨⟨hne.choose,hne.choose_spec⟩⟩

/-- The two actual faces incident with one side in a closed triangulation. -/
structure IncidentPair (e : E) where
  left : ↥D.faces
  right : ↥D.faces
  distinct : left ≠ right
  complete : ∀ f : ↥D.faces, e ∈ D.sides f ↔ f = left ∨ f = right

theorem exists_incidentPair (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {e : E} (he : e ∈ D.edges) : Nonempty (D.IncidentPair e) := by
  obtain ⟨f,g,hfg,hpair⟩ := card_eq_two.mp (hclosed e he)
  have hfmem : f ∈ D.faces.filter (fun a => e ∈ D.sides a) := by rw [hpair]; simp
  have hgmem : g ∈ D.faces.filter (fun a => e ∈ D.sides a) := by rw [hpair]; simp
  have hf : f ∈ D.faces := (mem_filter.mp hfmem).1
  have hg : g ∈ D.faces := (mem_filter.mp hgmem).1
  refine ⟨⟨⟨f,hf⟩,⟨g,hg⟩,fun h => hfg (congrArg Subtype.val h),?_⟩⟩
  intro a
  have h : a.val ∈ D.faces.filter (fun f => e ∈ D.sides f) ↔ a.val = f ∨ a.val = g := by rw [hpair]; simp
  simpa [mem_filter,a.property,Subtype.ext_iff] using h

noncomputable def incidentPair (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {e : E} (he : e ∈ D.edges) : D.IncidentPair e := Classical.choice (D.exists_incidentPair hclosed he)

/-- Non-tree primal sides label actual dual graph edges. -/
noncomputable def dualEdgeMap (tree : Finset E) (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (e : ↥(D.edges \ tree)) : ↥(D.dualGraph tree).edgeSet := by
  let p := D.incidentPair hclosed (mem_sdiff.mp e.property).1
  refine ⟨s(p.left,p.right),(D.dualGraph tree).mem_edgeSet.mpr ?_⟩
  exact ⟨p.distinct,p.left.property,p.right.property,e.val,e.property,
    (p.complete p.left).mpr (Or.inl rfl), (p.complete p.right).mpr (Or.inr rfl)⟩

/-- Distinct common sides are excluded by the simplicial triangle condition.
With this condition, the complement-side labels correspond bijectively to
the actual dual graph edges. -/
noncomputable def dualEdgeEquiv (tree : Finset E)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hunique : ∀ f ∈ D.faces, ∀ g ∈ D.faces, f ≠ g →
      ∀ e e' : E, e ∈ D.sides f → e ∈ D.sides g → e' ∈ D.sides f → e' ∈ D.sides g → e = e') :
    ↥(D.edges \ tree) ≃ ↥(D.dualGraph tree).edgeSet := by
  classical
  apply Equiv.ofBijective (D.dualEdgeMap tree hclosed)
  constructor
  · intro e e' h
    let p := D.incidentPair hclosed (mem_sdiff.mp e.property).1
    let p' := D.incidentPair hclosed (mem_sdiff.mp e'.property).1
    have hp : s(p.left,p.right) = s(p'.left,p'.right) := congrArg Subtype.val h
    apply Subtype.ext
    have hne : p.left.val ≠ p.right.val := fun h => p.distinct (Subtype.ext h)
    have h₁ := (p.complete p.left).mpr (Or.inl rfl)
    have h₂ := (p.complete p.right).mpr (Or.inr rfl)
    rcases Sym2.eq_iff.mp hp with ⟨hL,hR⟩ | ⟨hL,hR⟩
    · exact hunique _ p.left.property _ p.right.property hne _ _ h₁ h₂
        ((p'.complete p.left).mpr (Or.inl hL)) ((p'.complete p.right).mpr (Or.inr hR))
    · exact hunique _ p.left.property _ p.right.property hne _ _ h₁ h₂
        ((p'.complete p.left).mpr (Or.inr hL)) ((p'.complete p.right).mpr (Or.inl hR))
  · intro y
    obtain ⟨f,g,hy⟩ : ∃ f g : ↥D.faces, y.val = s(f,g) :=
      Sym2.inductionOn y.val fun f g => ⟨f,g,rfl⟩
    have hAdj : (D.dualGraph tree).Adj f g := by
      apply (D.dualGraph tree).mem_edgeSet.mp
      exact hy ▸ y.property
    obtain ⟨hfg,hf,hg,e,he,hfe,hge⟩ := hAdj
    let a : ↥(D.edges \ tree) := ⟨e,he⟩
    refine ⟨a,?_⟩
    let p := D.incidentPair hclosed (mem_sdiff.mp he).1
    apply Subtype.ext
    change s(p.left,p.right) = y.val
    rw [hy,Sym2.eq_iff]
    have hf' := (p.complete f).mp hfe
    have hg' := (p.complete g).mp hge
    rcases hf' with hf' | hf' <;> rcases hg' with hg' | hg'
    · exact False.elim (hfg (hf'.trans hg'.symm))
    · exact Or.inl ⟨hf'.symm,hg'.symm⟩
    · exact Or.inr ⟨hg'.symm,hf'.symm⟩
    · exact False.elim (hfg (hf'.trans hg'.symm))

/-- The actual complementary dual graph is a tree once its Euler edge
count is supplied. The count in a triangulated sphere is E-(V-1)=F-1. -/
theorem dualGraph_isTree (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces) (hne : D.faces.Nonempty)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    (hunique : ∀ f ∈ D.faces, ∀ g ∈ D.faces, f ≠ g →
      ∀ e e' : E, e ∈ D.sides f → e ∈ D.sides g → e' ∈ D.sides f → e' ∈ D.sides g → e = e')
    (hEuler : (D.edges \ T.edges).card + 1 = D.faces.card) : (D.dualGraph T.edges).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨D.dualGraph_connected ends T hclosed hconn hne hfaces,?_⟩
  rw [← Nat.card_congr (D.dualEdgeEquiv T.edges hclosed hunique)]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe]
  exact hEuler

end TriangleIncidence
end RandomThresholds.LocalGlobal
