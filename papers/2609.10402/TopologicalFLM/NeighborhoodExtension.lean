module

public import TopologicalFLM.FiniteBoxes
public import TopologicalFLM.SkeletalExtension

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

open ContinuousMap
variable {K} {k : ℕ} (D : Boxes K k I) (hl : ∀ i,D.Live {i})
namespace Boxes
def nerve : AbstractSimplicialComplex I where
  faces := {s | s.Nonempty ∧ D.Live s}
  isRelLowerSet_faces := fun _ h => ⟨h.1,fun _ ht hn => ⟨hn,D.live_sub h.2 ht⟩⟩
  singleton_mem i := ⟨singleton_nonempty _,hl i⟩

/-- Faces with at most k vertices, together with faces whose boxes have a
common witness in the realization of K. -/
def domain (hk : 1 ≤ k) : AbstractSimplicialComplex I where
  faces := {s | s ∈ D.nerve hl ∧ (s.card ≤ k ∨ ∃ x : K.Realization,D.In s (coord K x))}
  isRelLowerSet_faces := by
    rintro s ⟨⟨hn,hh⟩,h⟩
    refine ⟨hn,fun t ht hne => ⟨⟨hne,D.live_sub hh ht⟩,?_⟩⟩
    rcases h with h|⟨x,h⟩
    · exact .inl ((card_le_card ht).trans h)
    exact .inr ⟨x,D.sub h ht⟩
  singleton_mem i := ⟨(D.nerve hl).singleton_mem i,.inl (by simpa using hk)⟩

variable [Fintype I]
theorem back [Nonempty V] (hk : 1 ≤ k) :
    ∃ b : C((D.domain hl hk).Realization,K.Realization),
      ∀ x p, p ∈ simplex V → D.In (supp (coord (D.domain hl hk) x)) p → supp (coord K (b x)) ⊆ supp p := by
  let L := D.domain hl hk
  let v : C(L.Realization,simplex I) := ⟨fun x => ⟨coord L x,coord_prob L x⟩,(coord L).continuous.subtype_mk _⟩
  obtain ⟨b,hb,hs,hg⟩ := D.map
  have ok (x : L.Realization) : Good K (supp (b (v x))) := by
    have h : supp (v x).val ∈ L := by change supp (coord L x) ∈ L; rw [supp_coord];exact L.support_mem x
    rcases h.2 with he|⟨y,he⟩
    · exact hg _ h.1.2 he
    exact (show Good K (supp (coord K y)) from .inr (by rw [supp_coord]; exact K.support_mem y)).sub
      (hs _ _ (coord_prob K y) he)
  exact ⟨lift K (b.comp v) (fun x => hb _) ok,fun x p h he => hs (v x) p h he⟩
end Boxes

variable (K) {T : Type*} [TopologicalSpace T] {r : ℕ}
/-- The closed-sublevel version of the extension assertion.
Small minimal nonfaces are only needed for the zero-set identity. -/
theorem extend_closed (ht : Truncated.IsType T r) (f : C(K.Realization,T)) :
    ∃ g : C(closedLow K (r+2),T), (g.comp (inclClosed K (r+2))).Homotopic f := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    have he (x : closedLow K (r+2)) : False := by simpa using x.2.1.2
    let g : C(closedLow K (r+2),T) := ⟨fun x => (he x).elim,continuous_iff_continuousAt.mpr (fun x => (he x).elim)⟩
    exact ⟨g,by rw [show g.comp (inclClosed K (r+2)) = f from ContinuousMap.ext (fun x => (he (inclClosed K _ x)).elim)]⟩
  | inr h =>
    let k := r+2
    have hk : 1 ≤ k := by omega
    let j := inclClosed K k
    obtain ⟨s,D,u,hl,hu,he⟩ := cover K k
    let N := D.nerve hl
    let L := D.domain hl hk
    have sub : ∀ t,t ∈ L → t ∈ N := fun _ h => h.1
    have low : ∀ t,t ∈ N → t.card ≤ r+2 → t ∈ L := fun _ h h' => ⟨h,.inl h'⟩
    have live (x) : supp (u x) ∈ N := ⟨supp_nonempty (hu x),x.val,x.2.1,he x⟩
    let U := lift N u hu (fun x => .inr (live x))
    let W := lift L (u.comp j) (fun x => hu _) (fun x => .inr ⟨live _,.inr ⟨x,he _⟩⟩)
    have eq : U.comp j = (into N L sub).comp W := ContinuousMap.ext (fun x => coord_ext N rfl)
    obtain ⟨b,hb⟩ := D.back hl hk
    have hom : (b.comp W).Homotopic (ContinuousMap.id _) := carried K _ (fun x => hb _ _ (coord_prob K x) (he (j x)))
    obtain ⟨g,hg⟩ := extension N L ht (f.comp b) sub low
    refine ⟨g.comp U,?_⟩
    rw [comp_assoc,eq]
    exact (hg.comp (Homotopic.refl W)).trans ((Homotopic.refl f).comp hom)

theorem extend_low (ht : Truncated.IsType T r) (f : C(K.Realization,T)) :
    ∃ g : C(low K (r+2),T), (g.comp (inclusion K (r+2))).Homotopic f := by
  obtain ⟨g,hg⟩ := extend_closed K ht f
  exact ⟨g.comp (toClosed K (r+2)),hg⟩

/-- Lemma 21 with the explicit threshold 1/(2^(k+1) k!), k = r+2. -/
theorem neighborhood_extension (h : Bounded K (r+2)) (ht : Truncated.IsType T r) :
    0 < epsilon (r+2) ∧ {p ∈ simplex V | energy K (r+2) p = 0} = Set.range (coord K) ∧
    ∀ f : C(K.Realization,T), ∃ g : C(low K (r+2),T), (g.comp (inclusion K (r+2))).Homotopic f :=
  ⟨epsilon_pos _,zero_set K h,extend_low K ht⟩
end TopologicalFLM.Neighborhood
