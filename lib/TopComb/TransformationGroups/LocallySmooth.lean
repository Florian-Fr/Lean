module

public import TopComb.TransformationGroups.TubesSlices
public import TopComb.TransformationGroups.OrthogonalAction

/-!
# Locally smooth actions

The definitions of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Sections IV.1 and IV.3, in the form of linear slices.

* `TopComb.IsLinearSlice G x S`: `S` is a slice at `x` (`TopComb.IsSlice`) together with a
  continuous orthogonal representation `ρ : G_x →* O(m)` and a homeomorphism `S ≃ₜ ℝᵐ` carrying
  the action of `G_x` on `S` to `ρ`. The book's linear tubes `G ×_{G_x} ℝᵐ → X` (p. 170) are the
  tubes `[g, s] ↦ g • s` of such slices.
* `TopComb.IsLocallySmooth G X`: every point has a linear slice (p. 170).
* `TopComb.IsPrincipalIsotropy G X H`: `H` is an isotropy group and every isotropy group contains
  a conjugate of `H`, that is, `G/H` is the maximum orbit type (p. 179). In PaperLib's preorder on
  `OrbitType G` (subconjugacy) this is the minimum, so the condition is stated explicitly.
-/

@[expose] public section

noncomputable section

open MulAction Set

namespace TopComb

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [TopologicalSpace X]

/-- **Linear slice** (Bredon, *Introduction to Compact Transformation Groups*, p. 170). A slice
`S` at `x` with a continuous orthogonal representation `ρ : G_x →* O(m)` and a homeomorphism
`e : S ≃ₜ ℝᵐ` such that `e⁻¹(ρ(h) v) = h • e⁻¹(v)` for `h ∈ G_x` and `v ∈ ℝᵐ`. -/
def IsLinearSlice (x : X) (S : Set X) : Prop :=
  IsSlice G x S ∧ ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m)), Continuous ρ ∧
    ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X)

/-- **Locally smooth action** (Bredon, *Introduction to Compact Transformation Groups*, p. 170).
Every point of `X` has a linear slice. -/
def IsLocallySmooth (X : Type*) [MulAction G X] [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ S : Set X, IsLinearSlice G x S

/-- **Principal isotropy group** (Bredon, *Introduction to Compact Transformation Groups*,
p. 179). `H` is the isotropy group of some point, and every isotropy group contains a conjugate
`g H g⁻¹` of `H`: `G/H` is the maximum orbit type. -/
def IsPrincipalIsotropy (X : Type*) [MulAction G X] (H : Subgroup G) : Prop :=
  (∃ x : X, stabilizer G x = H) ∧
    ∀ x : X, ∃ g : G, H.map (MulAut.conj g).toMonoidHom ≤ stabilizer G x

end TopComb
