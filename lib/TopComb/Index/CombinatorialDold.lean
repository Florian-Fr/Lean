module

public import TopComb.LefschetzFixedPoint.EquivariantChainMaps
public import TopComb.Morse.CombinatorialConnectivity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# A combinatorial theorem of Dold

Dold's theorem says that there is no equivariant map from an `n`-connected `G`-space to a free
`G`-space of dimension at most `n`, for a finite group `G ≠ 1`. In the combinatorial form, the
spaces are simplicial complexes, the maps are simplicial, and the connectivity is replaced by a
condition on a gradient vector field.

* `TopComb.not_exists_equivariant_simplicialMap`: **the combinatorial Dold theorem** for all finite
  groups `G ≠ 1`: there is no equivariant simplicial map from a combinatorially `n`-connected finite
  free `G`-simplicial complex to a free `G`-simplicial complex of dimension at most `n`.
* `TopComb.not_exists_equivariant_simplicialMap_zmod`: the case of the cyclic group `ℤ/p` for a
  prime number `p`.
* `TopComb.not_exists_equivariant_simplicialMap_of_isAcyclicBelow`: the same if the reduced homology
  of the first complex vanishes in the dimensions `0, …, n`.

The proof is an argument with finite chains. Let `f : K → L` be an equivariant simplicial map. By
the acyclicity lemma every cycle of `K` in the dimensions `0, …, n` is a boundary, with the
augmentation in dimension `0`. So there is an equivariant chain map `φ` from `L` to `K`, and the
composition of the chain map of `f` with `φ` is an equivariant chain map from `K` to itself, which
is zero in the dimensions above `n`. Its Lefschetz number is `1`, because `K` has a contraction in
the dimensions up to `n`, and it is divisible by the order of `G`, because `G` acts freely on the
faces.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068.
* A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983), 65–69.
-/

public section

open Finset Finsupp PreAbstractSimplicialComplex TauCeti.SetLike
open scoped Pointwise

namespace TopComb

open SetChain

variable {G : Type*} [Group G] [Finite G] [Nontrivial G] {ι κ : Type*}
  [MulAction G ι] [MulAction G κ] [Finite ι] [DecidableEq ι] [DecidableEq κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ} {n : ℕ}

/-- **Dold's theorem for simplicial maps.** Let `G ≠ 1` be a finite group, let `K` be a finite free
`G`-simplicial complex whose reduced homology vanishes in the dimensions `0, …, n`, and let `L` be a
free `G`-simplicial complex of dimension at most `n`. There is no equivariant simplicial map from
`K` to `L`. -/
theorem not_exists_equivariant_simplicialMap_of_isAcyclicBelow
    (hac : IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex (n + 2))
    (hK : IsFreeSimplicialGComplex G K.toPreAbstractSimplicialComplex)
    (hL : IsFreeSimplicialGComplex G L.toPreAbstractSimplicialComplex) (hdim : L.dimension ≤ n) :
    ¬ ∃ f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex,
      ∀ (g : G) v, f (g • v) = g • f v := by
  rintro ⟨f, hf⟩
  obtain ⟨oι⟩ := exists_linearOrder ι
  obtain ⟨oκ⟩ := exists_linearOrder κ
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› oι.toDecidableEq
  obtain rfl := Subsingleton.elim ‹DecidableEq κ› oκ.toDecidableEq
  have hfin : K.faces.Finite := Set.toFinite _
  obtain ⟨φ, hφs, hφb, hφG, hφ₀⟩ := hL.exists_equivariant_chainMap hK.smul_mem hac
  -- the chain map of `f`
  have hfs : ∀ {q c}, supp ℤ (augFaces K.toPreAbstractSimplicialComplex) q c →
      supp ℤ (augFaces L.toPreAbstractSimplicialComplex) q (chainMap ℤ f c) := by
    refine fun hc => supp_chainMap_of_map ℤ (fun s hs => ?_) hc
    rcases hs with rfl | hs
    · exact .inl (image_empty _)
    · exact .inr (f.map_face hs)
  have hfG : ∀ (g : G) c, chainMap ℤ f (smulChain ℤ g c) = smulChain ℤ g (chainMap ℤ f c) := by
    intro g c
    rw [smulChain, smulChain, chainMap_comp, chainMap_comp]
    exact congrArg (fun h => chainMap ℤ h c) (funext (hf g))
  have hftop : ∀ {q c}, n + 1 < q → supp ℤ (augFaces K.toPreAbstractSimplicialComplex) q c →
      chainMap ℤ f c = 0 := by
    intro q c hq hc
    ext s
    by_contra hs
    obtain ⟨hsL, hsq⟩ := (supp_iff ℤ).1 (hfs hc) s hs
    have hsL := (mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 hsL
    have := AbstractSimplicialComplex.dimension_le_iff.1 hdim s hsL
    have : s.card - 1 ≤ n := by exact_mod_cast this
    omega
  -- the composition
  obtain ⟨T, hT⟩ : ∃ T : ℕ → (Finset ι →₀ ℤ) →ₗ[ℤ] (Finset ι →₀ ℤ),
      ∀ q c, T q c = φ (q + 1) (chainMap ℤ f c) :=
    ⟨fun q => φ (q + 1) ∘ₗ chainMap ℤ f, fun _ _ => rfl⟩
  have hTmap : IsSimplicialChainMap K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex T := by
    refine ⟨fun q c hc => ?_, fun q c hc => ?_⟩
    · have hc := supp_augFaces_succ.2 hc
      rw [hT]
      by_cases hq : q ≤ n
      · exact supp_augFaces_succ.1 (hφs _ (by omega) _ (hfs hc))
      · rw [hftop (by omega) hc, map_zero]
        exact supp_zero ℤ _ _
    · have hc := supp_augFaces_succ.2 hc
      rw [hT, hT, ← bd_chainMap_of_map]
      by_cases hq : q ≤ n
      · exact hφb _ (by omega) _ (hfs hc)
      · rw [hftop (by omega) hc]
        simp only [map_zero]
  have hone := sum_chainTrace_eq_one hfin hac hTmap (fun c hc => ?_) fun c hc => ?_
  · have hdvd : (Nat.card G : ℤ) ∣ 1 := by
      rw [← hone]
      refine Finset.dvd_sum fun q _ => Dvd.dvd.mul_left (hK.card_dvd_chainTrace hfin ?_) _
      intro g c _
      rw [hT, hT, hfG, hφG]
    have hG : Nat.card G = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd
    exact Finite.one_lt_card.ne' hG
  · have hc := supp_augFaces_succ.2 hc
    have hbd : bd ℤ c = single ∅ (bd ℤ c ∅) := by
      ext s
      by_cases hs : s = ∅
      · rw [hs, single_eq_same]
      · rw [single_eq_of_ne hs]
        by_contra h
        exact hs (card_eq_zero.1 ((supp_iff ℤ).1 (supp_bd ℤ augFaces_down hc) s h).2)
    rw [hT, hφb 0 (by omega) _ (hfs hc), bd_chainMap_of_map, hbd]
    rw [chainMap_single, sort_empty, List.map_nil, oriented_nil, map_smul, hφ₀, smul_single_one]
  · rw [hT, hftop (by omega) (supp_augFaces_succ.2 hc), map_zero]

/-- **The combinatorial Dold theorem**, for all finite groups `G ≠ 1`. Let `K` be a finite free
`G`-simplicial complex that is combinatorially `n`-connected: it has a gradient vector field with
exactly one critical vertex and without critical simplices of the dimensions `1, …, n`. Let `L` be a
free `G`-simplicial complex of dimension at most `n`. There is no equivariant simplicial map from
`K` to `L`. Theorem 1.3 of arXiv:2612.13068, there for the groups `ℤ/p` with `p` prime. -/
theorem not_exists_equivariant_simplicialMap
    (hKn : IsCombinatoriallyConnected K.toPreAbstractSimplicialComplex n)
    (hK : IsFreeSimplicialGComplex G K.toPreAbstractSimplicialComplex)
    (hL : IsFreeSimplicialGComplex G L.toPreAbstractSimplicialComplex) (hdim : L.dimension ≤ n) :
    ¬ ∃ f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex,
      ∀ (g : G) v, f (g • v) = g • f v :=
  not_exists_equivariant_simplicialMap_of_isAcyclicBelow (hKn.isAcyclicBelow ℤ) hK hL hdim

omit [Group G] [Finite G] [Nontrivial G] [MulAction G ι] [MulAction G κ] in
/-- **The combinatorial Dold theorem** for the cyclic group `ℤ/p` of prime order: there is no
equivariant simplicial map from a combinatorially `n`-connected finite free `ℤ/p`-simplicial complex
to a free `ℤ/p`-simplicial complex of dimension at most `n`. Theorem 1.3 of arXiv:2612.13068. -/
theorem not_exists_equivariant_simplicialMap_zmod {p : ℕ} [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p)) ι] [MulAction (Multiplicative (ZMod p)) κ]
    (hKn : IsCombinatoriallyConnected K.toPreAbstractSimplicialComplex n)
    (hK : IsFreeSimplicialGComplex (Multiplicative (ZMod p)) K.toPreAbstractSimplicialComplex)
    (hL : IsFreeSimplicialGComplex (Multiplicative (ZMod p)) L.toPreAbstractSimplicialComplex)
    (hdim : L.dimension ≤ n) :
    ¬ ∃ f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex,
      ∀ (g : Multiplicative (ZMod p)) v, f (g • v) = g • f v :=
  not_exists_equivariant_simplicialMap hKn hK hL hdim

end TopComb
