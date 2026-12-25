module

public import KushkuleyBalanov.Chapter3.DegreeCorollaries
public import TopComb.Index.OrbitDegree.Concordance

/-!
# Chapter 3, Corollary 3.10 for a target manifold

Corollary 3.10 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 53), for equivariant maps from a closed manifold `M` to a closed manifold `N` with a fixed point
of the finite abelian group `A`. The statement for the unit sphere of a representation is
`corollary_3_10`. As in `corollary_3_6` the target `N` is compared with the unit sphere of `ℝ ⊕ T`
by the equivariant collapse, where `T` is the representation of a linear chart at the fixed point.

* `TargetConcordant`: orientations of `M^H` and `N^H` which are concordant with the action of the
  normalizer of `H`;
* `normalizerConcordant_toFixedRow`: the orientations of `M^H` and of the unit sphere of `(ℝ ⊕ T)^H`
  are concordant too;
* `corollary_3_10_target`: Corollary 3.10 for maps to `N`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

section Concordance

variable {G : Type*} [Group G] {M N T : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [MulAction G N] [ContinuousConstSMul G N] {H : Subgroup G}

/-- **Concordant orientations** (p. 44) for a target manifold: each element of the normalizer of `H`
acts on `M^H` and on `N^H` by homeomorphisms of the same degree. -/
def TargetConcordant (r : DegreeRow M N H) : Prop :=
  ∀ (n : G) (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H),
    r.o.degree r.o r.finrank_eq (fixTranslate M hn) =
      r.o'.degree r.o' r.finrank_eq' (fixTranslate N hn)

variable [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N}

/-- The collapse has degree one on `N^H`, so concordant orientations of `M^H` and `N^H` give
concordant orientations of `M^H` and of the unit sphere of `(ℝ ⊕ T)^H`. -/
theorem normalizerConcordant_toFixedRow (τ : LinearTube N T (⊤ : Subgroup G) y)
    {r : DegreeRow M N H} (hr : TargetConcordant r) : (r.toFixedRow τ).NormalizerConcordant := by
  refine (r.toFixedRow τ).normalizerConcordant_of_degree_eq fun n hn => ?_
  let _ : Fact (finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1) :=
    ⟨r.finrank_fixedVec_collapseRep τ⟩
  have := r.connectedSpace'
  have : ConnectedSpace (sphere (0 : fixedVec τ.collapseRep H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  have hs := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := r.m + 1)
  let oS := (r.exists_orientation τ).choose
  let c := fixedMap H τ.collapse τ.isEquiv_collapse
  have hc : r.o'.degree oS r.finrank_eq' c = 1 := (r.exists_orientation τ).choose_spec
  let S := sphere (0 : fixedVec τ.collapseRep H) 1
  let L : C(S, S) := FixedRow.sphereTranslate τ.collapseRep hn
  have h₁ : L.comp c = c.comp (fixTranslate N hn : C(_, _)) :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (τ.isEquiv_collapse n x).symm)
  have h₂ := r.o'.degree_comp oS oS r.finrank_eq' hs hs (g := L) (f := c)
    (FixedRow.sphereTranslate τ.collapseRep hn).isProperMap c.continuous.isProperMap
  rw [h₁, r.o'.degree_comp r.o' oS r.finrank_eq' r.finrank_eq' hs c.continuous.isProperMap
    (fixTranslate N hn).isProperMap, hc, one_mul, mul_one] at h₂
  exact (hr n hn).trans h₂

end Concordance

variable {A : Type*} [CommGroup A] [Finite A] {M N T : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction A M] [ContinuousConstSMul A M] [TopologicalSpace N] [T2Space N]
  [CompactSpace N] [MulAction A N] [ContinuousConstSMul A N]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N}

/-- **Corollary 3.10** (p. 53) for finite groups and a target manifold `N` as in `corollary_3_6`.
Let the finite abelian group `A` act locally linearly on the closed manifolds `M` and `N`, let `T`
be a linear chart at a fixed point of `A` in `N`, let the fixed sets in `N` of the isotropy groups
be connected, and let `dim M^J ≤ dim N^J` for the isotropy groups `J` of the points of `M`. Let the
orbit types in `O_*(M, N)` be those of a chain of subgroups `H 0 > H 1 > … > H n` such that all
fixed sets `M^{H i}` and `N^{H i}` are connected oriented manifolds of the same positive dimension,
with orientations which are concordant with the action of `A`, and let each isotropy group in `H 0`
be comparable with the groups `H j`, see `ComparableIsotropy`. There are integers
`a 0, …, a (n - 1)`, which do not depend on the maps, such that for any two equivariant maps `Φ` and
`Ψ` from `M` to `N` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is congruent to `α(H l, H l) α(H l, H (l + 1))` modulo
`|H l / H (l + 1)|` for each normal map for `H l`, and `α(H l, H l) = ± 1`. -/
theorem corollary_3_10_target (τ : LinearTube N T (⊤ : Subgroup A) y) (hN : IsLocallyLinear A N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer A x) N : Set N))
    (hM : IsLocallyLinear A M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) N))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M N (⊥ : Subgroup A) = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropy M N (H j) (H 0))
    (r : ∀ i, DegreeRow M N (H i)) (hr : ∀ i, TargetConcordant (r i)) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), ∃ b : Fin (n + 1) → ℤ, ∀ i,
          (r i).deg Φ hΦ - (r i).deg Ψ hΨ =
            ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap τ.collapseRep M (H l.castSucc)),
        a l ≡ alpha X ((r l.castSucc).toFixedRow τ) * alpha X ((r l.succ).toFixedRow τ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  let _ := sphereAction τ.collapseRep
  rw [equalDimensionTypes_target τ hN hc] at hO
  obtain ⟨a, h₁, h₂⟩ := corollary_3_10 (ρ := τ.collapseRep) (fun _ _ => rfl) hM
    (fun x => (hd x).trans (coveringDim_target τ hN hc _).ge) H hH hO
    (fun j x hx => by
      rw [coveringDim_target τ hN hc]
      exact hcmp j x hx) (fun i => (r i).toFixedRow τ)
    fun i => normalizerConcordant_toFixedRow τ (hr i)
  refine ⟨a, fun Φ Ψ hΦ hΨ => ?_, h₂⟩
  obtain ⟨b, hb⟩ := h₁ (τ.collapse.comp Φ) (τ.collapse.comp Ψ)
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΦ g x))
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΨ g x))
  refine ⟨b, fun i => ?_⟩
  rw [← hb i, (r i).deg_toFixedRow τ hΦ, (r i).deg_toFixedRow τ hΨ]

end KushkuleyBalanov
