module

public import TopComb.MixedHelly.Trace
public import TopComb.Polytope.HalfspaceDescription

/-! # Infeasibility certificates for traces

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inequality `a.1 x ≤ a.2`. -/
abbrev Cut (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E →ₗ[ℝ] ℝ) × ℝ

/-- Points satisfying all inequalities in a finite system. -/
def feasible (F : Finset (Cut E)) := {x | ∀ a ∈ F, a.1 x ≤ a.2}

/-- Property (A), in contrapositive form. -/
def Certificates (f : X → E) (h : ℕ) :=
  ∀ F : Finset (Cut E), (∀ s ⊆ F, #s ≤ h → ∃ x, f x ∈ feasible s) →
    ∃ x, f x ∈ feasible F

theorem certificates_of_helly {f : X → E} {h : ℕ} (hh : HellyBound (geom f) h) :
    Certificates f h := by
  intro F hs
  exact helly_use hh (s := F) (U := fun a => f ⁻¹' {x | a.1 x ≤ a.2})
    (fun a _ => trace_mem (convex_halfSpace_le a.1.isLinear _)) hs

/-- An inclusion-minimal infeasible subsystem, with deletion witnesses. -/
theorem minimal_bad [Nonempty X] {f : X → E} {h : ℕ} (hc : ¬Certificates f h) :
    ∃ F : Finset (Cut E), h < #F ∧ (∀ x, f x ∉ feasible F) ∧
      ∃ p : Cut E → X, ∀ a ∈ F, ∀ b ∈ F, b ≠ a → b.1 (f (p a)) ≤ b.2 := by
  classical
  unfold Certificates at hc
  push Not at hc
  obtain ⟨F,hs,hf⟩ := hc
  let t := F.powerset.filter fun s => ∀ x, f x ∉ feasible s
  obtain ⟨G,hg,hm⟩ := t.exists_min_image card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩⟩
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  replace hg := mem_powerset.mp hg
  have hp (a) (ha : a ∈ G) : ∃ x, f x ∈ feasible (G.erase a) := by
    by_contra! hn
    have h' := hm (G.erase a)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hg),hn⟩)
    exact (card_erase_lt_of_mem ha).not_ge h'
  choose! p hp using hp
  refine ⟨G,?_,hg',p,fun a ha b hb he => hp a ha b (mem_erase.mpr ⟨he,hb⟩)⟩
  by_contra! h'
  obtain ⟨x,hx⟩ := hs G hg h'
  exact hg' x hx

variable [FiniteDimensional ℝ E]

theorem polyrep (s : Finset E) : ∃ F : Finset (Cut E),
    convexHull ℝ (s : Set E) = feasible F := by
  classical
  obtain ⟨r,l,b,h⟩ := (Polytope.isPolytope_iff_isBounded_and_exists_halfspaces.mp
    (Convex.isPolytope_convexHull_finset s)).2
  refine ⟨univ.image (fun i => ((l i).toLinearMap,b i)),?_⟩
  rw [h]
  ext x
  simp [feasible]

/-- Proposition 1.2, (H) iff (A). Each selected point is retained in all the
halfspaces representing its finite hull. -/
theorem helly_iff_certificates [Nonempty X] (f : X → E) (h : ℕ) :
    HellyBound (geom f) h ↔ Certificates f h := by
  classical
  refine ⟨certificates_of_helly,fun hc F hF ht => ?_⟩
  let t := F.powerset.filter fun s => #s ≤ h
  have hw (s) (hs : s ∈ t) : ∃ x, ∀ U ∈ s, x ∈ U :=
    ht s (mem_powerset.mp (mem_filter.mp hs).1) (mem_filter.mp hs).2
  choose! w hw using hw
  let pts (U : Set X) := (t.filter fun s => U ∈ s).image (fun s => f (w s))
  choose rep hrep using fun U => polyrep (pts U)
  have hs (s : Finset (Cut E)) (hs : s ⊆ F.biUnion rep) (hn : #s ≤ h) :
      ∃ x, f x ∈ feasible s := by
    have htag (a : Cut E) (ha : a ∈ s) : ∃ U ∈ F, a ∈ rep U := mem_biUnion.mp (hs ha)
    choose! tag htag hmem using htag
    let r := s.image tag
    have hr : r ∈ t := mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr htag),
      card_image_le.trans hn⟩
    refine ⟨w r,fun a ha => ?_⟩
    have h' : f (w r) ∈ feasible (rep (tag a)) := by
      rw [← hrep]
      exact subset_convexHull ℝ _ (mem_image_of_mem _
        (mem_filter.mpr ⟨hr,mem_image_of_mem tag ha⟩))
    exact h' a (hmem a ha)
  obtain ⟨x,hx⟩ := hc _ hs
  refine ⟨x,fun U hu => hull_closed (hF U hu) ?_⟩
  have h' : f x ∈ feasible (rep U) := fun a ha => hx a (mem_biUnion.mpr ⟨U,hu,ha⟩)
  rw [← hrep] at h'
  refine convexHull_mono ?_ h'
  intro z hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  exact ⟨w s,hw s (mem_filter.mp hs).1 U (mem_filter.mp hs).2,rfl⟩

end TopComb.MixedHelly
