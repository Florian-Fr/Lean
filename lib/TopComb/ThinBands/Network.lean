module

public import TopComb.ThinBands.Homology

/-!
# Elementary radial slabs on a metric graph

For the metric multigraphs in §§3–4 of arXiv:1903.08298 one finite
set of heights suffices for all bands, coefficient modules and positive
degrees. The basepoint may lie in the interior of any edge.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
variable {a b c : ℝ}

open CategoryTheory.Limits

theorem choose_center {C : Set ℝ} (hab : a ≤ b) (hs : (Icc a b ∩ C).Subsingleton) :
    ∃ t ∈ Icc a b, Disjoint (Ico a t) C ∧ Disjoint (Ioc t b) C := by
  by_cases h : (Icc a b ∩ C).Nonempty
  · obtain ⟨t,ht⟩ := h
    refine ⟨t,ht.1,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro r hr hC
      exact hr.2.ne (hs ⟨⟨hr.1,hr.2.le.trans ht.1.2⟩,hC⟩ ht)
    intro r hr hC
    exact hr.1.ne (hs ht ⟨⟨ht.1.1.trans hr.1.le,hr.2⟩,hC⟩)
  refine ⟨a,⟨le_rfl,hab⟩,by simp,disjoint_left.mpr ?_⟩
  intro r hr hC
  exact h ⟨r,⟨hr.1.le,hr.2⟩,hC⟩

variable (G : Network.{u}) (u : G.Space)

/-- Regular branches suffice on both half-open intervals. -/
theorem radial_split (hab : a ≤ b) (hs : (Icc a b ∩ G.exceptional u).Subsingleton) :
    ∃ c, Nonempty (Split (fun x => dist x u) a b c) := by
  obtain ⟨c,hc,h₁,h₂⟩ := choose_center hab hs
  exact ⟨c,⟨⟨continuous_id.dist continuous_const,hc,
    G.regular u isPreconnected_Ico h₁,G.regular u isPreconnected_Ioc h₂⟩⟩⟩

/-- A closed radial slab containing at most one exceptional height
deformation retracts onto a finite level. -/
theorem radial_equiv (hab : a ≤ b) (hs : (Icc a b ∩ G.exceptional u).Subsingleton) :
    ∃ c ∈ Icc a b, ∃ e : Level (fun x => dist x u) c ≃ₕ Slab (fun x => dist x u) a b,
      ∀ x, (e.toFun x).val = x.val := by
  obtain ⟨c,⟨S⟩⟩ := radial_split G u hab hs
  exact ⟨c,S.middle,S.equivalence,fun _ => rfl⟩

variable {R : Type u} [Ring R] (M : ModuleCat.{u} R)

/-- The radial vanishing assertion also allows empty bands. -/
theorem radial_vanish (hs : (Icc a b ∩ G.exceptional u).Subsingleton)
    {p : ℕ} (hp : 0 < p) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) p).obj M).obj
      (TopCat.of {x : G.Space | dist x u ∈ Icc a b})) := by
  by_cases hab : a ≤ b
  · obtain ⟨c,⟨S⟩⟩ := radial_split G u hab hs
    exact S.vanish M (G.finite_level u c) hp
  have : IsEmpty (Slab (fun x => dist x u) a b) :=
    ⟨fun x => hab (x.property.1.trans x.property.2)⟩
  exact finite_model M (ContinuousMap.HomotopyEquiv.refl (Slab (fun x => dist x u) a b)) hp

/-- A single finite exceptional set works uniformly for all coefficients,
all positive degrees and all closed bands. -/
theorem elementary :
    ∃ C : Set ℝ, C.Finite ∧ ∀ a b : ℝ, (Icc a b ∩ C).Subsingleton →
      ∀ (R : Type u) [Ring R] (M : ModuleCat.{u} R) (p : ℕ), 0 < p →
        IsZero (((singularHomologyFunctor (ModuleCat.{u} R) p).obj M).obj
          (TopCat.of {x : G.Space | dist x u ∈ Icc a b})) :=
  ⟨_,G.exceptional_finite u,fun _ _ hs _ _ M _ hp => radial_vanish G u M hs hp⟩

end TopComb.ThinBands
