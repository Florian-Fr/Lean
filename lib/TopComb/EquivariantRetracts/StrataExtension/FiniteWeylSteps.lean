module

public import TopComb.EquivariantRetracts.StrataExtension.LocallySmoothPairs

/-!
# Equivariant homotopies and strata with finite Weyl group

Let `G` be a compact Lie group and `(M, A)` a pair of compact `G`-ENRs such that the action on
`M ∖ A` is locally smooth. In the classification of equivariant maps `M → Y` by induction over the
orbit types there are two kinds of steps. If `WK = NK/K` is infinite and `πᵢ(Y^K) = 0` for
`i < dim M^K`, there is no obstruction. If `WK` is finite, other methods have to be used, for
example degrees.

* `TopComb.HomotopyExtends`: an equivariant homotopy between the restrictions of two maps extends to
  a larger subspace.
* `TopComb.IsGENR.homotopyExtends_of_finite_steps`: an equivariant homotopy on `A` extends to `M` if
  it can be extended over the strata with finite `WK`, one after the other.

This is the form in which the infinite Weyl groups are treated in T. tom Dieck, *Transformation
Groups*, Section II.4, for `G`-complexes.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

local notation "I" => unitInterval

/-- The groups `NH/H` and `NK/K` are isomorphic if `G/H` and `G/K` have the same orbit type. -/
theorem nonempty_mulEquiv_normalizerQuotient {G : Type*} [Group G] {H K : Subgroup G}
    (h : OrbitType.mk H = OrbitType.mk K) :
    Nonempty (NormalizerQuotient H ≃* NormalizerQuotient K) := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h
  let e : Subgroup.normalizer (H : Set G) ≃* Subgroup.normalizer (K : Set G) :=
    ((MulAut.conj g).subgroupMap _).trans (MulEquiv.subgroupCongr (by
      rw [← hg]
      exact Subgroup.map_equiv_normalizer_eq H (MulAut.conj g)))
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  ext y
  refine (Subgroup.mem_map_equiv (f := e)).trans ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  have h1 : (y : G) ∈ K ↔ (y : G) ∈ H.map (MulAut.conj g).toMonoidHom := by rw [hg]
  exact (h1.trans (Subgroup.mem_map_equiv (f := MulAut.conj g))).symm

universe u v

variable {G : Type u} [Group G] {M : Type v} [TopologicalSpace M] [MulAction G M]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- An equivariant homotopy `h` on `A` between the restrictions of `f₀, f₁ : M → Y` extends to an
equivariant homotopy on the invariant subspace `B` between the restrictions of `f₀` and `f₁`. -/
def HomotopyExtends (f₀ f₁ : C(M, Y)) {A : SubMulAction G M} (h : C(A × I, Y))
    (B : SubMulAction G M) : Prop :=
  ∃ H : C(B × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
    (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) (ha : (a : M) ∈ B) t, H (⟨a, ha⟩, t) = h (a, t)

variable [TopologicalSpace G] [CompactSpace G] [CompactSpace M] [ContinuousSMul G Y]

/-- **Reduction to the strata with finite Weyl group.** Let `G` be a compact Lie group and `(M, A)`
a pair of compact `G`-ENRs such that the action on `M ∖ A` is locally smooth. For the isotropy
groups `K` of the points of `M ∖ A` with `WK` infinite let `dim (M^K ∖ A) ≤ N(K)`, `Y^K` nonempty
and `πᵢ(Y^K) = 0` for `i < N(K)`. Let `h` be an equivariant homotopy on `A` between the
restrictions of two equivariant maps `f₀, f₁ : M → Y`.

Suppose that extensions of `h` can be constructed over the strata with finite `WK`: whenever
`A ⊆ B' ⊆ B` are closed `G`-ENRs in `M` such that `B` consists of `B'` and the points of the orbit
type of some `x ∉ A` with `WG_x` finite, `B'` contains the points with larger isotropy groups and no
points of this type outside `A`, and `h` extends to `B'`, then `h` extends to `B`. The extension to
`B` need not restrict to the given one on `B'`. Then `h` extends to an equivariant homotopy from
`f₀` to `f₁`. -/
theorem IsGENR.homotopyExtends_of_finite_steps
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) (A : SubMulAction G M)
    (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) (hs : IsLocallySmooth G (complSubMulAction A))
    (N : Subgroup G → ℕ)
    (hN : ∀ x ∉ A, Infinite (NormalizerQuotient (stabilizer G x)) → HasCoveringDimLE
      (MulAction.fixedPoints (stabilizer G x) M \ A : Set M) (N (stabilizer G x)))
    (hY : ∀ x ∉ A, Infinite (NormalizerQuotient (stabilizer G x)) →
      IsConnBelow (N (stabilizer G x)) (MulAction.fixedPoints (stabilizer G x) Y))
    (f₀ f₁ : C(M, Y)) (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) (h : C(A × I, Y))
    (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t)) (h0 : ∀ a, h (a, 0) = f₀ a)
    (h1 : ∀ a, h (a, 1) = f₁ a)
    (step : ∀ (x : M) (B' B : SubMulAction G M), x ∉ A →
      Finite (NormalizerQuotient (stabilizer G x)) → A ≤ B' → IsClosed (B' : Set M) →
      IsClosed (B : Set M) → IsGENR G B' → IsGENR G B →
      (∀ y, y ∈ B ↔ y ∈ B' ∨ orbitTypeOf G y = orbitTypeOf G x) →
      (∀ y ∈ B', orbitTypeOf G y = orbitTypeOf G x → y ∈ A) →
      (∀ y, orbitTypeOf G x < orbitTypeOf G y → y ∈ B') →
      HomotopyExtends f₀ f₁ h B' → HomotopyExtends f₀ f₁ h B) :
    ∃ H : C(M × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  obtain ⟨H, h2, h3, h4, h5⟩ := hM.orbitType_induction hG hA hAG
    (P := HomotopyExtends f₀ f₁ h) ⟨h, hh, h0, h1, fun _ _ _ ↦ rfl⟩ (by
    intro x B' B hx hAB' hB' hB hB'G hBG hBi hB'A hB'x hP
    rcases finite_or_infinite (NormalizerQuotient (stabilizer G x)) with hW | hW
    · exact step x B' B hx hW hAB' hB' hB hB'G hBG hBi hB'A hB'x hP
    obtain ⟨H', h2, h3, h4, h5⟩ := hP
    have hB'B : B' ≤ B := fun y hy ↦ (hBi y).2 (Or.inl hy)
    have hAy : ∀ y, y ∉ B' → y ∉ A := fun y hy h ↦ hy (hAB' h)
    have hWy : ∀ y ∈ B, y ∉ B' → Infinite (NormalizerQuotient (stabilizer G y)) :=
      fun y hy hy' ↦ by
        have h6 : orbitTypeOf G y = orbitTypeOf G x := ((hBi y).1 hy).resolve_left hy'
        obtain ⟨e⟩ := nonempty_mulEquiv_normalizerQuotient h6
        exact e.toEquiv.infinite_iff.2 hW
    obtain ⟨H, h6, h7, h8, h9⟩ := hM.exists_homotopy_extension_of_infinite hG hAB' hB'B hB' hB
      hB'G hBG hs N (fun y hy hy' ↦ hN y (hAy y hy') (hWy y hy hy')) hWy
      (fun y hy hy' ↦ hY y (hAy y hy') (hWy y hy hy'))
      (f₀.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (f₁.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun g y ↦ hf₀ g y) (fun g y ↦ hf₁ g y) H'
      h2 h3 h4
    exact ⟨H, h6, h7, h8, fun a _ t ↦ (h9 ⟨a, hAB' a.2⟩ t).trans (h5 a _ t)⟩)
  exact ⟨H.comp ⟨fun p ↦ (⟨p.1, trivial⟩, p.2), by fun_prop⟩, fun g x t ↦ h2 g ⟨x, trivial⟩ t,
    fun x ↦ h3 ⟨x, trivial⟩, fun x ↦ h4 ⟨x, trivial⟩, fun a t ↦ h5 a trivial t⟩

end TopComb
