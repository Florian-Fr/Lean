module

public import TopComb.TransformationGroups.ConformalAutomorphisms.SphereAutomorphisms

/-!
# Chapter I, Section 2: the group of the conformal automorphisms of the sphere

This file belongs to Section I.2 of T. tom Dieck, *Transformation Groups*, (2.19), Exercise 16
(p. 21): `O(n,1)⁺` is the group of the conformal automorphisms of `Sⁿ⁻¹`. We write `n + 1` for the
`n` of the book, so that `O(n+1,1)⁺` acts on `Sⁿ`, and assume `n ≥ 2`; each diffeomorphism of `S¹`
is conformal. The action is described in the file on conformal groups.

A conformal automorphism is a diffeomorphism of class `C^∞` whose derivative multiplies the
Riemannian metric induced from `ℝⁿ⁺¹` by a positive function. Orientation-reversing maps are
included. Bijective maps of class `C³` with this property suffice.
-/

@[expose] public section

open Bundle Metric Module Matrix TopComb
open scoped Manifold ContDiff

namespace TomDieck

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊 " n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **Exercise I.(2.19).16** (p. 21), all conformal automorphisms of the sphere. Let `n ≥ 2`. The
group `O(n+1,1)⁺` is isomorphic to the group of the diffeomorphisms `f` of `Sⁿ` with
`⟨df u, df v⟩ = c(x) ⟨u, v⟩`, `c > 0`. Under the isomorphism `Φ` one has `Φ(A) x = y` exactly if
`A (x, 1)` is a multiple of `(y, 1)`. -/
theorem exercise_I_2_19_16_automorphisms {n : ℕ} (hn : 2 ≤ n) :
    (∀ f : (𝕊 n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (𝕊 n), f ∈ conformalGroup (𝓡 n) (𝕊 n) ↔
      ∃ c : (𝕊 n) → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = c x * inner ℝ u v) ∧
    ∃ Φ : orthochronousGroup (n + 1) ≃* conformalGroup (𝓡 n) (𝕊 n),
      ∀ (A : orthochronousGroup (n + 1)) (x y : 𝕊 n), (Φ A).1 x = y ↔
        ∃ t : ℝ, A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector y.1 1 :=
  ⟨fun _ => mem_conformalGroup_iff, lorentzConformalEquiv hn,
    fun A _ _ => lorentzSphere_smul_eq_iff (A := orthochronousInclusion (n + 1) A)⟩

/-- **Exercise I.(2.19).16** (p. 21), maps of class `C³`. Let `n ≥ 2`, and let `f : Sⁿ → Sⁿ` be a
bijective map of class `C³` with `⟨df u, df v⟩ = c(x) ⟨u, v⟩`, `c > 0`. Then there is exactly one
`A ∈ O(n+1,1)⁺` such that `A (x, 1)` is a multiple of `(f(x), 1)` for all `x`. -/
theorem exercise_I_2_19_16_automorphisms_differentiable {n : ℕ} (hn : 2 ≤ n) {f : 𝕊 n → 𝕊 n}
    (hf : ContMDiff (𝓡 n) (𝓡 n) 3 f) (hb : Function.Bijective f)
    (hc : ∃ c : (𝕊 n) → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = c x * inner ℝ u v) :
    ∃! A : orthochronousGroup (n + 1), ∀ x : 𝕊 n,
      ∃ t : ℝ, A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector (f x).1 1 := by
  obtain ⟨c, hc, h⟩ := hc
  obtain ⟨A, hA⟩ := exists_orthochronous_smul_eq hn hf hb hc h
  refine ⟨A, fun x => lorentzSphere_smul_eq_iff.1 (hA x), fun B hB => ?_⟩
  refine lorentzConformalHom_injective (by omega) (Subtype.ext (Diffeomorph.ext fun x => ?_))
  exact (lorentzSphere_smul_eq_iff (A := orthochronousInclusion (n + 1) B).2 (hB x)).trans
    (hA x).symm

end TomDieck
