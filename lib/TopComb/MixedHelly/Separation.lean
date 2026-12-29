module

public import TopComb.MixedHelly.Trace

/-! # Separation from a finite hull

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → E} {p : E} {S A : Finset X}

theorem strict_separator (hp : p ∉ convexHull ℝ (f '' (S : Set X))) :
    ∃ l : E →ₗ[ℝ] ℝ, ∀ i ∈ S, l p < l (f i) := by
  obtain ⟨l,b,hp,hS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((S.finite_toSet.image f).isCompact_convexHull (𝕜 := ℝ)).isClosed hp
  exact ⟨l.toLinearMap,fun i hi => hp.trans (hS _ (subset_convexHull ℝ _ ⟨i,hi,rfl⟩))⟩

theorem above (hp : p ∈ convexHull ℝ (f '' (S : Set X))) (l : E →ₗ[ℝ] ℝ) :
    ∃ i ∈ S, l p ≤ l (f i) := by
  by_contra! hc
  have h : l p < l p := convexHull_min (s := f '' (S : Set X)) (by
    rintro _ ⟨i,hi,rfl⟩
    exact hc i hi) (convex_halfSpace_lt l.isLinear (l p)) hp
  exact h.false

theorem below (hp : p ∈ convexHull ℝ (f '' (S : Set X))) (l : E →ₗ[ℝ] ℝ) :
    ∃ i ∈ S, l (f i) ≤ l p := by
  simpa using above hp (-l)

open Filter Topology

theorem generic_separator (hp : p ∉ convexHull ℝ (f '' (S : Set X)))
    (ha : ∀ i ∈ A, f i ≠ p) :
    ∃ l : E →ₗ[ℝ] ℝ, (∀ i ∈ S, l p < l (f i)) ∧ ∀ i ∈ A, l (f i) ≠ l p := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨l,hl⟩ := strict_separator hp
    exact ⟨l,hl,by simp⟩
  | @insert a A _ ih =>
    simp only [forall_mem_insert] at ha ⊢
    obtain ⟨l,hl,hn⟩ := ih ha.2
    by_cases he : l (f a) = l p
    · obtain ⟨g,hg⟩ := strict_separator (f := f) (S := {a}) (p := p) (by
        simp [Ne.symm ha.1])
      specialize hg a (by simp)
      let L (t : ℝ) := l + t • g
      have h (i : X) : Tendsto (fun t => L t (f i) - L t p) (𝓝[>] 0)
          (𝓝 (l (f i) - l p)) := by
        have h' : Continuous (fun t => L t (f i) - L t p) := by
          simp only [L,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
          fun_prop
        simpa [L] using h'.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
      have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ S, L t p < L t (f i) :=
        (eventually_all_finset S).mpr fun i hi =>
          ((h i).eventually (lt_mem_nhds (sub_pos.mpr (hl i hi)))).mono
            fun _ ht => sub_pos.mp ht
      have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ A, L t (f i) ≠ L t p :=
        (eventually_all_finset A).mpr fun i hi =>
          ((h i).eventually (eventually_ne_nhds (sub_ne_zero.mpr (hn i hi)))).mono
            fun _ ht => sub_ne_zero.mp ht
      obtain ⟨t,⟨ht,h'⟩,htp⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
      refine ⟨L t,ht,?_,h'⟩
      simp only [L,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he]
      exact ne_of_gt (by gcongr)
    · exact ⟨l,hl,he,hn⟩

end TopComb.MixedHelly
