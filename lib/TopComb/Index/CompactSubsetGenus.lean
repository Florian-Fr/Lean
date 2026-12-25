module

public import TopComb.Index.SphereSubsetGenus

/-!
# Compact invariant subsets of large genus

Let `G` be a nontrivial compact Lie group acting freely on an `(N - 1)`-connected space `X`, where
`N = r (dim G + 1)`. By Dold's theorem the genus of `X` is at least `r + 1`. This file shows that
`X` contains a compact invariant subset `K` whose genus is at least `r + 1`. The proof takes the
saturation of the image of a finite complex on which a subgroup of prime order acts freely.

* `TopComb.PrincipalGenus.exists_isCompact_lt_genus`: the subset of a highly connected space;
* `TopComb.PrincipalGenus.exists_isCompact_lt_genus_of_sphere`: the case of the complement of a
  closed subset of a sphere, as in the proof of Theorem 5.2 of A. Kushkuley and Z. Balanov,
  *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 96–97.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module Metric TopologicalSpace
open scoped Manifold ContDiff

namespace TopComb.PrincipalGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
include J

/-- **Compact subsets of large genus.** If a nontrivial compact Lie group `G` acts freely on a
space `X` which is `(N - 1)`-connected for `N = r (dim G + 1)`, there is a compact invariant subset
of `X` of genus greater than `r`. -/
theorem exists_isCompact_lt_genus [Nontrivial G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hfree : IsFreeAction G X) {r : ℕ}
    (hX : IsConnBelow (r * (finrank ℝ E + 1)) X) :
    ∃ K : SubMulAction G X, IsCompact (K : Set X) ∧ (r : ℕ∞) < genus G K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  have := hG.t2Space
  obtain ⟨g, hg⟩ := exists_prime_orderOf_of_isFiniteDimRealLieGroup hG
  let S := Subgroup.zpowers g
  have : Finite S := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hg.ne_zero)
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [Nat.card_zpowers]; exact hg.one_lt)
  let e : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have : Finite (Shrink.{0} S) := Finite.of_equiv S e.symm.toEquiv
  have : Nontrivial (Shrink.{0} S) := e.toEquiv.nontrivial
  let _ : MulAction (Shrink.{0} S) X := MulAction.compHom X e.toMonoidHom
  have : ContinuousConstSMul (Shrink.{0} S) X := ⟨fun s => continuous_const_smul (e s : G)⟩
  set N := r * (finrank ℝ E + 1)
  let Z := GIndex.EG (Shrink.{0} S) N
  obtain ⟨f⟩ : Nonempty (EquivariantMap (Shrink.{0} S) Z X) :=
    GIndex.nonempty_equivariantMap_of_isConnBelow (GIndex.E (Shrink.{0} S) N)
      (GIndex.isFreeAction_E _ N) (GIndex.dimension_E_le _ N) hX
  let K : SubMulAction G X := ⟨(fun p : G × Z => p.1 • f p.2) '' univ, by
    rintro h _ ⟨⟨k, z⟩, -, rfl⟩
    exact ⟨(h * k, z), mem_univ _, mul_smul h k _⟩⟩
  have hK : IsCompact (K : Set X) :=
    isCompact_univ.image (continuous_fst.smul (f.continuous.comp continuous_snd))
  refine ⟨K, hK, lt_of_not_ge fun hle => ?_⟩
  have hKf : IsFreeAction G K := fun {_ _} h => hfree (congrArg Subtype.val h)
  have hS := (genus_le_iff.1 hle).groupGenus hKf S
    (genusLE_subgroup (coveringDim_le_iff.1 (coveringDim_eq_finrank_of_lieGroup J).le) S)
  obtain ⟨n, hn, hZ⟩ : ∃ n, n = N ∧ GroupGenus.GenusLE (Shrink.{0} S) Z n := by
    let j : C(Z, K) := ⟨fun z => ⟨f z, (1, z), mem_univ _, one_smul _ _⟩, by fun_prop⟩
    have hj (s : Shrink.{0} S) (z : Z) : j (s • z) = (e s : S) • j z :=
      Subtype.ext (f.map_smul s z)
    obtain ⟨V, hV, hc⟩ := hS
    refine ⟨N, rfl, fun i => j ⁻¹' V i, fun i => ⟨(hV i).1.preimage j.continuous,
      fun s x hx hsx => ?_⟩, fun x => ?_⟩
    · rw [mem_preimage, hj] at hsx
      exact e.injective (((hV i).2 (e s) (j x) hx hsx).trans (map_one e).symm)
    · obtain ⟨i, s, hs⟩ := hc (j x)
      refine ⟨i, e.symm s, ?_⟩
      rwa [mem_preimage, hj, e.apply_symm_apply]
  have h2 := GIndex.natCast_le_gIndex_of_isConnBelow (G := Shrink.{0} S)
    (GIndex.isConnBelow_E (Shrink.{0} S) N)
  cases n with
  | zero => exact (GroupGenus.genusLE_zero_iff.1 hZ).false (GIndex.isConnBelow_E _ N).1.some
  | succ n =>
    have h3 := h2.trans (GroupGenus.genus_le_succ_iff_gIndex_le.1 (GroupGenus.genus_le_iff.2 hZ))
    have h4 : N ≤ n := by exact_mod_cast h3
    omega

/-- **Compact subsets of the free part of a sphere.** Let a nontrivial compact Lie group `G` act on
the unit sphere of `V`, freely outside the closed invariant subset `A`, whose cone is a
differentiable image of dimension `d`. If `r (dim G + 1) + d < dim V`, the complement of `A`
contains a compact invariant subset of genus greater than `r`. -/
theorem exists_isCompact_lt_genus_of_sphere [Nontrivial G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
    {A : Set (sphere (0 : V) 1)} {C : SubMulAction G (sphere (0 : V) 1)}
    (hC : (C : Set (sphere (0 : V) 1)) = Aᶜ) (hfree : IsFreeAction G C) (hA : IsClosed A) {d : ℕ}
    (hd : IsDiffImage d (linearCone A)) {r : ℕ}
    (hr : r * (finrank ℝ E + 1) + d < finrank ℝ V) :
    ∃ K : SubMulAction G (sphere (0 : V) 1), IsCompact (K : Set (sphere (0 : V) 1)) ∧
      Disjoint (K : Set (sphere (0 : V) 1)) A ∧ (r : ℕ∞) < genus G K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have hX : IsConnBelow (r * (finrank ℝ E + 1)) C := by
    have h1 := hd.isConnBelow_sphere_compl hA (n := r * (finrank ℝ E + 1)) (by omega)
    rw [← hC] at h1
    exact h1
  obtain ⟨K, hK, hg⟩ := exists_isCompact_lt_genus J hfree hX
  let L : SubMulAction G (sphere (0 : V) 1) := ⟨Subtype.val '' (K : Set C), by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, K.smul_mem g hx, rfl⟩⟩
  have hLC (x : L) : (x : sphere (0 : V) 1) ∈ C := by
    obtain ⟨y, -, hy⟩ := x.2
    exact hy ▸ y.2
  refine ⟨L, hK.image continuous_subtype_val, disjoint_left.2 fun x hx hxA => ?_, hg.trans_le ?_⟩
  · have h1 : x ∈ (C : Set (sphere (0 : V) 1)) := hLC ⟨x, hx⟩
    rw [hC] at h1
    exact h1 hxA
  · let i : EquivariantMap G K L :=
      { toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩
        continuous_toFun := by fun_prop
        map_smul' := fun _ _ => rfl }
    have hL : IsFreeAction G L := fun {g x} h => by
      have h1 : g • (x : sphere (0 : V) 1) = x := congrArg Subtype.val h
      exact hfree (g := g) (x := ⟨x.1, hLC x⟩) (Subtype.ext h1)
    exact genus_le_of_map hL i

end TopComb.PrincipalGenus
