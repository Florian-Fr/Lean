module

public import TopComb.TolerantTverberg.Hyperplanes.Retraction
public import Mathlib.Topology.TietzeExtension

/-!
# A map from the simplex into regression hulls

The vertices of a simplex are indexed by the hyperplanes `a i ⬝ᵥ x = b i`, `i : ι`.

* `TopComb.TolerantTverberg.exists_continuous_forall_image_face_subset_regressionHull`: there is a
  continuous map to `ℝ^d` that sends every face `Δ(Y)` into the regression hull `D(Y)`.

The map is constructed by induction on the number of vertices of the faces. If the faces with at
most `k` vertices are sent into their hulls, then on each face `Δ(Y)` with `k + 1` vertices the map
is composed with a retraction onto `D(Y)`. This changes no value on the smaller faces, because
`D(Z) ⊆ D(Y)` for `Z ⊆ Y`. The result is extended by Tietze's theorem.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, proof of Corollary 1.4.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The step of the induction: from the faces with at most `k` vertices to those with at most
`k + 1` vertices. -/
private theorem exists_extension_step (a : ι → Fin d → ℝ) (b : ι → ℝ) {k : ℕ}
    (f : C(ι → ℝ, Fin d → ℝ))
    (hf : ∀ Y : Finset ι, #Y ≤ k → ∀ x ∈ face (Y : Set ι), f x ∈ regressionHull a b Y) :
    ∃ g : C(ι → ℝ, Fin d → ℝ),
      ∀ Y : Finset ι, #Y ≤ k + 1 → ∀ x ∈ face (Y : Set ι), g x ∈ regressionHull a b Y := by
  classical
  have hρ : ∀ Y : Finset ι, ∃ ρ : (Fin d → ℝ) → Fin d → ℝ, Continuous ρ ∧ (Y.Nonempty →
      (∀ p, ρ p ∈ regressionHull a b Y) ∧ ∀ p ∈ regressionHull a b Y, ρ p = p) := by
    intro Y
    by_cases hY : Y.Nonempty
    · obtain ⟨ρ, h1, h2⟩ := exists_continuous_retraction_regressionHull (Y := (Y : Set ι)) a b hY
      exact ⟨ρ, h1, fun _ => h2⟩
    · exact ⟨id, continuous_id, fun h => (hY h).elim⟩
  choose ρ hρc hρ using hρ
  let S : (ι → ℝ) → Finset ι := fun x => {v | x v ≠ 0}
  have hSY : ∀ {Y : Finset ι} {x : ι → ℝ}, x ∈ face (Y : Set ι) → S x ⊆ Y := by
    intro Y x hx v hv
    by_contra h
    exact (mem_filter.1 hv).2 (hx.2 v h)
  have hxS : ∀ {x : ι → ℝ}, x ∈ simplex ι → x ∈ face (S x : Set ι) := fun hx =>
    ⟨hx, fun v hv => by simpa [S] using hv⟩
  have hSne : ∀ {x : ι → ℝ}, x ∈ simplex ι → (S x).Nonempty := fun hx => by
    simpa using face_nonempty_iff.1 ⟨_, hxS hx⟩
  let h : (ι → ℝ) → Fin d → ℝ := fun x => ρ (S x) (f x)
  let I : Type _ := {Y : Finset ι // #Y ≤ k + 1}
  let K : Set (ι → ℝ) := ⋃ Y : I, face (Y.1 : Set ι)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun Y => isClosed_face _
  have hh : ContinuousOn h K := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun Y => isClosed_face _) ?_
    rintro ⟨Y, hY⟩
    refine ((hρc Y).comp f.continuous).continuousOn.congr fun x hx => ?_
    have hxY := hSY hx
    rcases hxY.eq_or_ssubset with h1 | h1
    · simp [h, h1]
    · have h2 := hf (S x) (Nat.lt_succ_iff.1 ((card_lt_card h1).trans_le hY)) x (hxS hx.1)
      have h3 := (hSne hx.1).mono hxY
      simp only [h, Function.comp_apply]
      rw [(hρ _ (hSne hx.1)).2 _ h2, (hρ Y h3).2 _ (regressionHull_mono (coe_subset.2 hxY) h2)]
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict h, hh.domRestrict⟩
  refine ⟨g, fun Y hY x hx => ?_⟩
  have hxK : x ∈ K := Set.mem_iUnion.2 ⟨⟨Y, hY⟩, hx⟩
  have : g x = h x := congrArg (fun F => F ⟨x, hxK⟩) hg
  rw [this]
  exact regressionHull_mono (coe_subset.2 (hSY hx)) ((hρ _ (hSne hx.1)).1 _)

/-- **A continuous map that sends every face `Δ(Y)` into the regression hull `D(Y)`** (proof of
Corollary 1.4 of arXiv:2612.30206). Vectors `a i = 0` are allowed. -/
theorem exists_continuous_forall_image_face_subset_regressionHull (a : ι → Fin d → ℝ) (b : ι → ℝ) :
    ∃ f : (ι → ℝ) → Fin d → ℝ, Continuous f ∧
      ∀ Y : Set ι, f '' face Y ⊆ regressionHull a b Y := by
  classical
  have key : ∀ k : ℕ, ∃ f : C(ι → ℝ, Fin d → ℝ),
      ∀ Y : Finset ι, #Y ≤ k → ∀ x ∈ face (Y : Set ι), f x ∈ regressionHull a b Y := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun Y hY x hx => ?_⟩
      obtain rfl : Y = ∅ := by simpa using hY
      simp at hx
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      exact exists_extension_step a b f hf
  obtain ⟨f, hf⟩ := key (Fintype.card ι)
  refine ⟨f, f.continuous, fun Y => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hf Y.toFinset (card_le_univ _) x (by simpa using hx)
  simpa using this

end TopComb.TolerantTverberg
