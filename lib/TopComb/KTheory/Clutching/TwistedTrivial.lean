module

public import TopComb.KTheory.Clutching.TwistedPoly

@[expose] public section

/-!
# Clutching data with class zero

Atiyah, *K-Theory*, §2.4 and §2.6. Let `V` be a complex line bundle over a compact Hausdorff space
`X`. If clutching data `(p, q, U)` over the sphere bundle `S(V)` has the class zero in
`K(D(V), S(V))`, then after adding an identity block its clutching function is homotopic, through
partial isometries from `p ⊕ 1` to `q ⊕ 1`, to a clutching function that does not depend on the
point of the fibre (`TopComb.KTheory.SIso.exists_homotopy_const_of_cls_eq_zero`).

The proof follows the description of `K(X, A)` by difference elements: a difference element
`(p, q, U)` with class zero becomes trivial after adding a trivial difference element
`(p_E, q_E, v_E)`, whose isomorphism extends to `w_E` over `D(V)`. Composing with `1 ⊕ w_Eᴴ` and
adding `0 ⊕ (1 - p_E)` gives an extension of `U ⊕ 1` to a family of partial isometries over
`D(V)`, and the radial contraction of `D(V)` onto the zero section gives the homotopy.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

section Algebra

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Adding a partial isometry with orthogonal initial and final spaces. -/
theorem add_partialIsometry_of_orth {G e : Matrix β α ℂ} (h₁ : Gᴴ * e = 0) (h₂ : G * eᴴ = 0) :
    (G + e)ᴴ * (G + e) = Gᴴ * G + eᴴ * e ∧ (G + e) * (G + e)ᴴ = G * Gᴴ + e * eᴴ := by
  have h₁' : eᴴ * G = 0 := by
    rw [← conjTranspose_conjTranspose (eᴴ * G), conjTranspose_mul, conjTranspose_conjTranspose,
      h₁, conjTranspose_zero]
  have h₂' : e * Gᴴ = 0 := by
    rw [← conjTranspose_conjTranspose (e * Gᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
      h₂, conjTranspose_zero]
  constructor
  · rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₁, h₁', add_zero,
      zero_add]
  · rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₂, h₂', add_zero,
      zero_add]

end Algebra

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {N : ℕ} {P : Proj X N}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace SIso

/-- **Clutching data with class zero.** If clutching data `(p, q, U)` over `S(V)` has the class
zero, then for some `μ` the clutching function `U ⊕ 1` is homotopic, through partial isometries
from `p ⊕ 1` to `q ⊕ 1`, to one that depends only on the base point. (The argument does not use
that `V` is a line bundle.) -/
theorem exists_homotopy_const_of_cls_eq_zero (_hP : P.IsLine) (L : SIso P ι κ) (h : L.cls = 0) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
      (H : C(unitInterval × P.sphereBundle, Matrix (κ ⊕ μ) (ι ⊕ μ) ℂ)),
      (∀ s, H (1, s) = fromBlocks (L.U s) 0 0 1) ∧
      (∃ C : C(X, Matrix (κ ⊕ μ) (ι ⊕ μ) ℂ), ∀ s, H (0, s) = C s.1.1) ∧
      ∀ t s, (H (t, s))ᴴ * H (t, s) = fromBlocks (L.p s.1.1) 0 0 1 ∧
        H (t, s) * (H (t, s))ᴴ = fromBlocks (L.q s.1.1) 0 0 1 := by
  obtain ⟨⟨⟨n, m⟩, E⟩, hE, hLE⟩ := (Triple.cls_eq_zero_iff P.isClosed_discRel L.toTriple).1 h
  obtain ⟨wE, hwEc, hwE1, hwE2, hwEv⟩ := hE
  obtain ⟨w, hwc, hw1, hw2, hwv⟩ := hLE
  -- `1 ⊕ w_Eᴴ` composed with the extension `w` of `U ⊕ v_E`, plus `0 ⊕ (1 - p_E)`
  let V : P.discBundle → Matrix (κ ⊕ Fin n) (κ ⊕ Fin m) ℂ := fun d =>
    fromBlocks (L.q d.1.1) 0 0 (wE d)ᴴ
  let e : P.discBundle → Matrix (κ ⊕ Fin n) (ι ⊕ Fin n) ℂ := fun d =>
    fromBlocks 0 0 0 (1 - E.p d)
  let F : C(P.discBundle, Matrix (κ ⊕ Fin n) (ι ⊕ Fin n) ℂ) :=
    ⟨fun d => V d * w d + e d, by
      refine ((Continuous.matrix_fromBlocks (L.q.continuous.comp P.discProj.continuous)
        continuous_const continuous_const hwEc.matrix_conjTranspose).matrix_mul hwc).add ?_
      exact Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
        (continuous_const.sub E.continuous_p)⟩
  have hpE : ∀ d, (1 - E.p d) * (1 - E.p d) = 1 - E.p d := fun d => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, E.p_mul_self, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, sub_self, sub_zero]
  have hpEsa : ∀ d, (1 - E.p d)ᴴ = 1 - E.p d := fun d => by
    rw [conjTranspose_sub, conjTranspose_one, E.p_conjTranspose]
  have hF : ∀ d, (F d)ᴴ * F d = fromBlocks (L.p d.1.1) 0 0 1 ∧
      F d * (F d)ᴴ = fromBlocks (L.q d.1.1) 0 0 1 := fun d => by
    have hV1 : (V d)ᴴ * V d = fromBlocks (L.q d.1.1) 0 0 (E.q d) := by
      change (fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _ = _
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [L.q_conjTranspose, L.q_mul_self, hwE2]
    have hV2 : V d * (V d)ᴴ = fromBlocks (L.q d.1.1) 0 0 (E.p d) := by
      change fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ = _
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [L.q_conjTranspose, L.q_mul_self, hwE1]
    have hr : fromBlocks (L.q d.1.1) 0 0 (E.p d) * fromBlocks (L.q d.1.1) 0 0 (E.p d) =
        fromBlocks (L.q d.1.1) 0 0 (E.p d) := by
      rw [fromBlocks_multiply]; simp [L.q_mul_self, E.p_mul_self]
    have hG := comp_partialIsometry ((L.toTriple.sum E).p_mul_self d) hr (hw1 d) (hw2 d) hV1 hV2
    set G := V d * w d with hGdef
    have hGa : G * (L.toTriple.sum E).p d = G :=
      mul_eq_of_conjTranspose_mul_self hG.1 ((L.toTriple.sum E).p_mul_self d)
    have hGb : fromBlocks (L.q d.1.1) 0 0 (E.p d) * G = G :=
      mul_eq_of_mul_conjTranspose_self hG.2 hr
    have h₁ : Gᴴ * e d = 0 := by
      rw [← hGb, conjTranspose_mul, Matrix.mul_assoc, fromBlocks_conjTranspose]
      change _ * (fromBlocks _ _ _ _ * fromBlocks _ _ _ _) = 0
      rw [fromBlocks_multiply]
      simp [L.q_conjTranspose, E.p_conjTranspose, Matrix.mul_sub, E.p_mul_self]
    have h₂ : G * (e d)ᴴ = 0 := by
      rw [← hGa, Matrix.mul_assoc]
      change _ * (fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ) = 0
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [hpEsa, Matrix.mul_sub, E.p_mul_self]
    have hs := add_partialIsometry_of_orth h₁ h₂
    have he1 : (e d)ᴴ * e d = fromBlocks 0 0 0 (1 - E.p d) := by
      change (fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _ = _
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [hpEsa, hpE]
    have he2 : e d * (e d)ᴴ = fromBlocks 0 0 0 (1 - E.p d) := by
      change fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ = _
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [hpEsa, hpE]
    change (G + e d)ᴴ * (G + e d) = _ ∧ (G + e d) * (G + e d)ᴴ = _
    rw [hs.1, hs.2, hG.1, hG.2, he1, he2]
    change fromBlocks _ _ _ _ + fromBlocks _ _ _ _ = _ ∧ fromBlocks _ _ _ _ + _ = _
    rw [fromBlocks_add, fromBlocks_add]
    simp [toTriple]
  -- the radial contraction
  refine ⟨Fin n, inferInstance, inferInstance, F.comp P.radial, fun s => ?_,
    ⟨F.comp P.zeroSection, fun s => ?_⟩, fun t s => hF (P.radial (t, s))⟩
  · set a := P.sphereToDiscRel s
    have ha : P.radial (1, s) = a.1 := Subtype.ext (Proj.radial_one s)
    have hwa : w a = fromBlocks (L.U s) 0 0 (E.v a) := hwv a
    change V (P.radial (1, s)) * w (P.radial (1, s)) + e (P.radial (1, s)) = _
    rw [ha]
    change fromBlocks (L.q s.1.1) 0 0 (wE a)ᴴ * w a + fromBlocks 0 0 0 (1 - E.p a) = _
    rw [hwa, hwEv a, fromBlocks_multiply, E.v_left, L.q_mul_U, fromBlocks_add]
    simp
  · change F (P.radial (0, s)) = F (P.zeroSection s.1.1)
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp [Proj.radial]))

end SIso

end TopComb.KTheory
