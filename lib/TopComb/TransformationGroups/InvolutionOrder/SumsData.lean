module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsCircle
public import TopComb.TransformationGroups.InvolutionOrder.FillingCollar
public import TopComb.TransformationGroups.SphereInvolutions.Model

@[expose] public section

/-!
# Page data of a phased manifold

Let `T` be a smooth involution of a manifold `S` with fixed set `K` of codimension two.

* `TopComb.IsDefiningFunction T γ`: a smooth function `γ : S → ℂ` with connected zero set `K` that
  is regular along `K`; it gives a phase `γ/|γ|` on the complement of `K`;
* `TopComb.IsAdaptedChart γ ℓ φ`: a chart `φ : ℝⁿ → S` with `γ(φ(v)) = r(v) ℓ(v)`, `r > 0`, for a
  linear map `ℓ : ℝⁿ → ℂ`, for example the pair of the last two coordinates or its complex
  conjugate;
* `TopComb.PageData P m a θ β ι`: the description of the rational cohomology of the pages of a
  phased space `P` of dimension `2m + 1` by copies of a vector space `V`, indexed by `ι`, with an
  endomorphism `θ` for the monodromy and a bilinear form `β` for the pairing. These are the
  assumptions on `P` in `TopComb.PhasedCollar.subsingleton_page_of_arcs`.
-/

noncomputable section

open Set Filter Topology Module

open scoped Manifold ContDiff

namespace TopComb

section Functions

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc n) S]

/-- **Functions that define the fixed set** of a map `T`: a smooth complex function whose zero set
is the fixed set of `T` and which is regular at its zeros; the zero set is connected. -/
structure IsDefiningFunction (T : S → S) (γ : S → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ
  eq_zero_iff : ∀ x, γ x = 0 ↔ T x = x
  surjective_mfderiv : ∀ x, γ x = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x)
  isConnected : IsConnected {x | γ x = 0}

/-- **Charts adapted to a function** `γ : S → ℂ`: diffeomorphisms `φ` of `ℝⁿ` onto an open set of
`S` such that `γ(φ(v))` is a positive multiple `r(v) ℓ(v)` of a given linear function `ℓ`, with a
smooth factor `r`. -/
structure IsAdaptedChart (γ : S → ℂ) (ℓ : Euc n →L[ℝ] ℂ) (φ : Euc n → S) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ
  injective : Function.Injective φ
  exists_factor : ∃ r : Euc n → ℝ, ContDiff ℝ ∞ r ∧ (∀ v, 0 < r v) ∧ ∀ v, γ (φ v) = r v * ℓ v

end Functions

/-- **Page data.** Let `P` be a phased structure on a compact space `S`, `V` a rational vector space
with an endomorphism `θ` and a bilinear form `β`, and `a` an angle. Page data of `P` with index set
`ι` consist of an isomorphism `Θ : Ȟᵐ(S_a; ℚ) ≅ (ι → V)` and a linear form `ev` on `Ȟ²ᵐ⁺¹(S; ℚ)`
such that

* `Ȟᵐ(S_{[b, b']}; ℚ) → Ȟᵐ(S_u; ℚ)` is bijective for `b ≤ u ≤ b' < b + 2π`;
* `Θ(y|_a) = θ Θ(x|_a)` if `x ∈ Ȟᵐ(S_{[a, a + π]}; ℚ)` and `y ∈ Ȟᵐ(S_{[a + π, a + 2π]}; ℚ)` agree on
  the page over `a + π`;
* `ev(δ(x ∪ y)) = ∑ β(Θ(x|_a)ᵢ, Θ(y|_a)ᵢ)` for all such `x`, `y`. -/
structure PageData {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (P : PhasedSpace S) (m : ℕ) (a : ℝ) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (θ : V →ₗ[ℚ] V) (β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (ι : Type*) [Fintype ι] where
  /-- The coordinates of the cohomology of the page over `a`. -/
  coord : FieldCohomology ℚ m (P.sector {Circle.exp a}) ≃ₗ[ℚ] (ι → V)
  /-- The linear form on the top cohomology of `S`. -/
  ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ
  bijective_restrictSector : ∀ (b b' u : ℝ) (hu : u ∈ Icc b b'), b' < b + 2 * Real.pi →
    Function.Bijective (P.restrictSector ℚ m (singleton_subset_circleArc hu))
  monodromy : ∀ (x : FieldCohomology ℚ m (P.sector (circleArc a (a + Real.pi))))
    (y : FieldCohomology ℚ m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
    P.restrictSector ℚ m (singleton_subset_circleArc
        (right_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x =
      P.restrictSector ℚ m (singleton_subset_circleArc
        (left_mem_Icc.2 (PhasedCollar.pi_lt_add_two_pi a).le)) y →
      ∀ i, coord (P.restrictSector ℚ m
          (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y) i =
        θ (coord (P.restrictSector ℚ m (singleton_subset_circleArc
          (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i)
  ev_pairing : ∀ (x : FieldCohomology ℚ m (P.sector (circleArc a (a + Real.pi))))
    (y : FieldCohomology ℚ m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
    ev (P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) x y) =
      ∑ i, β (coord (P.restrictSector ℚ m (singleton_subset_circleArc
          (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i)
        (coord (P.restrictSector ℚ m
          (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y) i)

end TopComb
