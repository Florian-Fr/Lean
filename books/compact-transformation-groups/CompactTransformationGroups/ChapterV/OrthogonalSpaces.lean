module

public import TopComb.TransformationGroups.OrthogonalSpaceOver
public import TopComb.TransformationGroups.OrthogonalSpaceFixed

/-!
# Actions with three orbit types: Sections V.10 and V.11

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Proposition V.10.1 (p. 282) and Theorem V.11.3 (p. 290).

Encodings. A compact Lie group is `TopologicalGroup.IsFiniteDimRealLieGroup G` with
`[CompactSpace G]`; orbit types are `OrbitType G`, the type of a point being `orbitTypeOf G x`,
and the type `G/G` of a fixed point is `OrbitType.mk ⊤`. An orbit structure on `X` is a function
`σ : X → OrbitType G`. A `G`-space over `X` is `TopComb.SpaceOver σ W`: a homeomorphism
`W/G ≃ₜ X` carrying the orbit structure of `W` to `σ` (Bredon, p. 249); two of them are
equivalent over `X` (`TopComb.SpaceOver.Equivalent`) when an `EquivariantHomeomorph` commutes
with the projections to `X`. `X - F` is the subspace `TopComb.SpaceOver.Regular σ` of the points
not of type `G/G`, with the restricted orbit structure `TopComb.SpaceOver.regularStructure σ`,
and deleting the fixed point set of `W` gives the `G`-space `W - W^G` over `X - F`
(`TopComb.SpaceOver.delete`, the invariant subspace `TopComb.nonFixed G W`). `G`-spaces and
orbit spaces are Hausdorff.

`O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ` and `O(n - k) ⊆ O(n)` is the subgroup
`TopComb.orthogonalStabilizer n k` of the matrices fixing the first `k` basis vectors of `ℝⁿ`;
"isotropy groups conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`" is
`TopComb.HasOrthogonalIsotropy n M`. The fixed point set `Σ = M^{O(n)}` is
`MulAction.fixedPoints`. A mod `2` cohomology sphere is a mod `2` Čech cohomology `r`-sphere
`TopComb.Cech.IsModCohomologySphere 2 X r` and an integral cohomology sphere is
`TopComb.Cech.IsIntCohomologySphere X r`, for some `r`; the sphere of dimension `-1` is the empty
set. "Finitistic" is `TopComb.Cech.Finitistic`.

* Proposition V.10.1: `proposition_V_10_1`.
* Theorem V.11.3: `theorem_V_11_3`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix TopComb TopComb.Cech

namespace CompactTransformationGroups

universe u

/-- **Proposition V.10.1** (p. 282). Let `G` be a compact Lie group. Let `X` be a locally compact
space with a given orbit structure `σ : X → 𝒪_G` and let `F` be the closed subspace of `X`
consisting of fixed points (points having type `G/G`). Then deletion of fixed point sets gives a
one-one correspondence between equivalence classes of `G`-spaces over `X` and those over
`X - F`: two `G`-spaces over `X` are equivalent over `X` exactly when their deletions are
equivalent over `X - F`, and every `G`-space over `X - F` is equivalent over `X - F` to the
deletion of a `G`-space over `X`. -/
theorem proposition_V_10_1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (_hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (σ : X → OrbitType G)
    (hF : IsClosed {x | σ x = OrbitType.mk ⊤}) :
    (∀ {W W' : Type u} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
      [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W'] [T2Space W']
      (s : SpaceOver σ W) (s' : SpaceOver σ W'), s.Equivalent s' ↔ s.delete.Equivalent s'.delete) ∧
    ∀ {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
      (t : SpaceOver (SpaceOver.regularStructure σ) Y),
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : MulAction G W) (_ : ContinuousSMul G W)
        (_ : T2Space W) (s : SpaceOver σ W), t.Equivalent s.delete :=
  ⟨fun s s' => SpaceOver.equivalent_iff_delete s s',
    fun t => SpaceOver.exists_delete_equivalent hF t⟩

/-- **Theorem V.11.3** (p. 290), for a compact finitistic `O(n)`-space `M`, `n ≥ 2`, whose
isotropy groups are conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`, with `Σ = M^{O(n)}`. If `M`
is a mod `2` cohomology sphere then `Σ` is a mod `2` cohomology sphere. If `n` is even and `M` is
an integral cohomology sphere, then `Σ` is an integral cohomology sphere (when `Ȟ*(Σ; ℤ)` has
finite type). -/
theorem theorem_V_11_3 {n : ℕ} (hn : 2 ≤ n) {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] (hX : Finitistic M)
    (hM : HasOrthogonalIsotropy n M) :
    (∀ {m : ℕ}, IsModCohomologySphere 2 M m →
      IsEmpty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∨
        ∃ r, IsModCohomologySphere 2 (fixedPoints (orthogonalGroup (Fin n) ℝ) M) r) ∧
    (Even n → ∀ {m : ℕ}, IsIntCohomologySphere M m →
      (∀ i, Module.Finite ℤ (cohomology PUnit.{1} (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∅
        intCoeff.{u} i)) →
      IsEmpty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∨
        ∃ r, IsIntCohomologySphere (fixedPoints (orthogonalGroup (Fin n) ℝ) M) r) := by
  refine ⟨fun hS => ?_, fun he _ hS hfg => fixed_isIntCohomologySphere (by omega) he hM hX hS hfg⟩
  rcases fixed_isModCohomologySphere_two (by omega) hM hX hS with h | ⟨r, -, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr⟩

end CompactTransformationGroups
