module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Constructing a section near successive closed sets

For a relation between a base and a space of values, suppose local solutions
can be deformed to a chosen one through solutions. A solution near a closed
set can then be extended over a larger closed set if the difference lies in
such a patch. All cutoffs live on the parameter space.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

variable {X B E : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]

/-- A local solution together with deformations through solutions on overlaps. -/
def Patch (R : B → E → Prop) (T : Set B) : Prop :=
  ∃ g : C(T, E), (∀ z : T, R z (g z)) ∧
    ∀ (Z : Type u) [TopologicalSpace Z] (b : C(Z, T)) (f : C(Z, E)), (∀ z, R (b z) (f z)) →
      f.HomotopicWith (g.comp b) (fun h => ∀ z, R (b z) (h z))

variable {R : B → E → Prop} {U T : Set B}

/-- Interpolate between solutions at a continuously varying time. -/
lemma Patch.glue (p : Patch R T) (s : B → E) (hs : ContinuousOn s U)
    (rs : ∀ b ∈ U, R b (s b)) (t : C(B, I)) :
    ∃ h : B → E, ContinuousOn h (U ∩ T) ∧ (∀ b ∈ U ∪ T, R b (h b)) ∧
      EqOn h s (U ∩ t ⁻¹' {0}) ∧ ContinuousOn h (T ∩ t ⁻¹' {1}) := by
  classical
  obtain ⟨g, rg, deform⟩ := p
  let W := U ∩ T
  let b : C(W, T) := ⟨fun z => ⟨z.1, z.2.2⟩, by fun_prop⟩
  let f : C(W, E) := ⟨fun z => s z, continuousOn_iff_continuous_domRestrict.mp
    (hs.mono inter_subset_left)⟩
  obtain ⟨H⟩ := deform W b f (fun z => rs _ z.2.1)
  let h (x : B) := if m : x ∈ W then H (t x, ⟨x, m⟩) else
    if n : x ∈ T then g ⟨x, n⟩ else s x
  have overlap (z : W) : h z = H (t z, z) := dite_eq_left z.2
  have endpt (x : B) (n : x ∈ T) (e : t x = 1) : h x = g ⟨x, n⟩ := by
    by_cases m : x ∈ W
    · rw [show h x = _ from overlap ⟨x, m⟩]
      change H (t x, _) = _
      rw [e, HomotopyWith.apply_one]
      rfl
    · simp only [h, dite_eq_right m, dite_eq_left n]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : W => h z)
    simp only [overlap]
    exact H.continuous.comp ((t.continuous.comp continuous_subtype_val).prodMk continuous_id)
  · intro x m
    by_cases n : x ∈ W
    · rw [show h x = _ from overlap ⟨x, n⟩]
      exact H.prop (t x) ⟨x, n⟩
    by_cases k : x ∈ T
    · simp only [h, dite_eq_right n, dite_eq_left k]
      exact rg ⟨x, k⟩
    simp only [h, dite_eq_right n, dite_eq_right k]
    exact rs x (m.resolve_right k)
  · rintro x ⟨m, e⟩
    change t x = 0 at e
    by_cases n : x ∈ T
    · rw [show h x = _ from overlap ⟨x, m, n⟩]
      change H (t x, _) = _
      rw [e, HomotopyWith.apply_zero]
      rfl
    · simp only [h, dite_eq_right (show x ∉ W from fun k => n k.2), dite_eq_right n]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (g.continuous.comp (show Continuous
      (fun z : ↥(T ∩ t ⁻¹' {1}) => (⟨z.1, z.2.1⟩ : T)) by fun_prop)).congr
      (fun z => (endpt _ z.2.1 z.2.2).symm)

variable [NormalSpace X]

/-- A cutoff vanishing and taking the value one on open neighborhoods. -/
lemma cutoff {K L : Set X} (hk : IsClosed K) (hl : IsClosed L) (dis : Disjoint K L) :
    ∃ (t : C(X, I)) (A D : Set X), IsOpen A ∧ IsOpen D ∧ K ⊆ A ∧ L ⊆ D ∧
      (∀ x ∈ A, t x = 0) ∧ ∀ x ∈ D, t x = 1 := by
  obtain ⟨A, oa, ka, ha⟩ := normal_exists_closure_subset hk hl.isOpen_compl
    (disjoint_left.mp dis)
  obtain ⟨D, od, ld, hd⟩ := normal_exists_closure_subset hl
    (isClosed_closure (s := A)).isOpen_compl (fun _ m n => ha n m)
  obtain ⟨t, h, k, ht⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_closure (disjoint_left.mpr fun _ m n => hd n m)
  exact ⟨⟨fun x => ⟨t x, ht x⟩, by fun_prop⟩, A, D, oa, od, ka, ld,
    fun _ m => Subtype.ext (h (subset_closure m)),
    fun _ m => Subtype.ext (k (subset_closure m))⟩

end TopComb.HSpaceComplexity
