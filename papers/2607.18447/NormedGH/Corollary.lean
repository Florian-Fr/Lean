module

public import NormedGH.Cylindrical
public import NormedGH.Strong

/-!
# Corollary 6.2

Corollary 6.2 of arXiv:2607.18447: if the norm of a finite-dimensional normed space `V` with
`dim V ≥ 1` is cylindrical or `dim V = 2`, then `d_GH(X, V) ≥ d_H(X, V) / (2 J(V))` for every
`X ⊆ V` with `d_H(X, V) < ∞`. It follows from Theorem 6.1 with Lemma 4.3 or Lemma 4.4.

A norm on `V` is cylindrical (`IsCylindrical V`) if `V` is linearly isometric to `P × ℝᵏ` with a
two-dimensional normed space `P` and the maximum norm, the encoding of `ℝⁿ` with unit ball
`B² × K^{n-2}` used for Lemma 4.4. The intersection property is invariant under linear isometries
(`IntersectionProperty.of_linearIsometryEquiv`).
-/

@[expose] public section

noncomputable section

open Metric Set Module

namespace NormedGH

/-- The norm of `V` is **cylindrical**: `V` is linearly isometric to `P × ℝᵏ` for a
two-dimensional real normed space `P` and some `k`, where `ℝᵏ = Fin k → ℝ` has the sup-norm and
the product has the maximum norm; that is, in suitable linear coordinates `V = ℝ^{k+2}`, the unit
ball of `V` is the product of the unit ball of a norm on the plane with the cube `[-1, 1]ᵏ`. -/
def IsCylindrical (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (k : ℕ),
    finrank ℝ P = 2 ∧ Nonempty (V ≃ₗᵢ[ℝ] P × (Fin k → ℝ))

/-- The intersection property is invariant under linear isometries. -/
theorem IntersectionProperty.of_linearIsometryEquiv {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W)
    (hW : IntersectionProperty W) : IntersectionProperty V := by
  classical
  intro ρ hρ
  obtain ⟨t, ht, h⟩ := hW ρ hρ
  refine ⟨t, ht, fun t' ht' B hB hBρ ↦ ?_⟩
  set B' := B.image fun p : V × ℝ ↦ (e p.1, p.2)
  set S := (⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : V) t'
  set S' := (⋂ p ∈ B', ball p.1 p.2) \ closedBall (0 : W) t'
  have hS : S = e ⁻¹' S' := by
    ext y
    simp only [S, S', B', mem_preimage, mem_sdiff, mem_iInter₂, mem_ball, mem_closedBall,
      dist_zero_right, Finset.mem_image, forall_exists_index, and_imp, Prod.forall,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun w s x r hxr hw hs ↦ ?_, by rwa [LinearIsometryEquiv.norm_map]⟩
      subst hw hs
      rw [LinearIsometryEquiv.dist_map]
      exact h₁ x r hxr
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun x r hxr ↦ ?_, by rwa [LinearIsometryEquiv.norm_map] at h₂⟩
      have := h₁ (e x) r x r hxr rfl rfl
      rwa [LinearIsometryEquiv.dist_map] at this
  have himage : e.toHomeomorph '' S = S' := by
    rw [hS]
    exact e.toHomeomorph.image_preimage S'
  have hBρ' : ∀ q ∈ B', q.2 ≤ ρ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact hBρ p hp
  rcases h t' ht' B' (hB.image _) hBρ' with h' | h'
  · left
    have h'' : S' = ∅ := h'
    change S = ∅
    rw [hS, h'', preimage_empty]
  · right
    have : ContractibleSpace S' := h'
    exact ((e.toHomeomorph.image S).trans (Homeomorph.setCongr himage)).contractibleSpace

/-- Corollary 6.2 of arXiv:2607.18447 without the hypothesis `d_H(X, V) < ∞` (then both sides
are `∞`), from `theorem_6_1_general`. -/
theorem corollary_6_2_general {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 1 ≤ finrank ℝ V) (hnorm : IsCylindrical V ∨ finrank ℝ V = 2)
    (X : Set V) :
    hausdorffEDist X univ ≤ 2 * ENNReal.ofReal (jungConst V) * correspondenceEGHDist X V := by
  refine theorem_6_1_general hV ?_ X
  rcases hnorm with ⟨P, _, _, k, hP, ⟨e⟩⟩ | h2
  · exact (lemma_4_4 P hP k).of_linearIsometryEquiv e
  · exact lemma_4_3 V h2

/-- **Corollary 6.2 of arXiv:2607.18447.** Let `V` be a finite-dimensional real normed space with
`dim V ≥ 1` whose norm is cylindrical or with `dim V = 2`. For every `X ⊆ V` with
`d_H(X, V) < ∞`, `d_GH(X, V) ≥ d_H(X, V) / (2 J(V))`, stated as
`d_H(X, V) ≤ 2 J(V) d_GH(X, V)` in `[0, ∞]`. -/
theorem corollary_6_2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : 1 ≤ finrank ℝ V) (hnorm : IsCylindrical V ∨ finrank ℝ V = 2) (X : Set V)
    (_h : hausdorffEDist X univ ≠ ⊤) :
    hausdorffEDist X univ ≤ 2 * ENNReal.ofReal (jungConst V) * correspondenceEGHDist X V :=
  corollary_6_2_general hV hnorm X

end NormedGH
