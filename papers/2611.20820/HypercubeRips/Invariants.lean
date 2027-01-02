module

public import HypercubeRips.Basic

@[expose] public section

/-!
# Invariants of independence complexes: Theorem 1.2

The inequalities of Theorem 1.2 of arXiv:2611.20820 for a finite graph `G`, with `Ind(G)` the
complex `TopComb.Leray.independentFaces G`. The general results are in the library:
`TopComb.Leray.ThetaNumber`, `TopComb.Leray.ThetaIntersection`, `TopComb.Leray.LewNumber`,
`TopComb.Combinatorics.InducedMatching` and `TopComb.Combinatorics.CochordalCover`.

* `HypercubeRips.theorem_1_2`:
  `im(G) ≤ L_k(Ind G) ≤ C(Ind G) ≤ θ(Ind G) ≤ min {d'(Ind G), cochord(G)}`.
* `HypercubeRips.theorem_1_2_dim`: `d'(Ind G) ≤ dim Ind G + 1`.
* `HypercubeRips.le_leray_rips`, `HypercubeRips.chain_rips`: the same inequalities for `VR(Y; r)`.
* `HypercubeRips.proposition_3_1_chain`: the inequalities for `VR(I_n; r)` with the regularity of
  the face ring and `cochord(H_{n,r})`.
-/

open Finset TopComb TopComb.Leray

namespace HypercubeRips

/-- **Theorem 1.2 of arXiv:2611.20820**, the inequalities between the invariants of a finite graph:
`im(G) ≤ L_k(Ind G) ≤ C(Ind G) ≤ θ(Ind G) ≤ min {d'(Ind G), cochord(G)}` for every field `k`. The
linear order of the vertices gives the signs of the boundary maps. -/
theorem theorem_1_2 {V : Type*} [LinearOrder V] [Finite V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    inducedMatchingNumber G ≤ lerayNumber k (independentFaces G) ∧
      lerayNumber k (independentFaces G) ≤ collapsibilityNumber (independentFaces G) ∧
      collapsibilityNumber (independentFaces G) ≤ thetaNumber (independentFaces G) ∧
      thetaNumber (independentFaces G) ≤
        min (lewNumber (independentFaces G)) (cochordalCoverNumber G) :=
  ⟨inducedMatchingNumber_le_lerayNumber k G,
    lerayNumber_le_collapsibilityNumber k (isLowerSet_independentFaces G),
    collapsibilityNumber_le_thetaNumber (isLowerSet_independentFaces G),
    le_min (thetaNumber_le_lewNumber (isLowerSet_independentFaces G) (Set.toFinite _)
      (empty_mem_independentFaces G)) (thetaNumber_le_cochordalCoverNumber G)⟩

/-- **Theorem 1.2 of arXiv:2611.20820**, `d'(Ind G) ≤ dim Ind G + 1`. -/
theorem theorem_1_2_dim {V : Type*} (G : SimpleGraph V) :
    lewNumber (independentFaces G) ≤ kappa (independentFaces G) := lewNumber_le_kappa _

variable {n r : ℕ}

/-- The chain of inequalities for an induced matching `{aᵢ, bᵢ}` of `H_{n,r}` in a set `Y` of
points: its size is at most `L_k(VR(Y; r)) ≤ C(VR(Y; r)) ≤ θ(VR(Y; r))`. -/
theorem le_leray_rips (k : Type*) [CommRing k] [Nontrivial k] {Y : Finset (Point n)} {m : ℕ}
    {a b : Fin m → Point n} (ha : ∀ i, a i ∈ Y) (hb : ∀ i, b i ∈ Y)
    (hab : ∀ i, r < hammingDist (a i) (b i))
    (h : ∀ i j, i ≠ j → hammingDist (a i) (a j) ≤ r ∧ hammingDist (a i) (b j) ≤ r ∧
      hammingDist (b i) (b j) ≤ r) : (m : ℕ∞) ≤ leray k (rips Y r) := by
  refine @le_lerayNumber_of_isInducedMatching (Point n) (farGraph n r) (Point.order n) k _ _ _
    (isLowerSet_rips Y r) m a b hab (fun i j hij => ?_) (fun s hs hs' => ?_) fun i hi => ?_
  · simpa only [farGraph_adj, not_lt] using h i j hij
  · refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, rfl | rfl⟩ := hs x hx
      · exact ha i
      · exact hb i
    · simpa only [mem_independentFaces, farGraph_adj, not_lt] using hs'
  · exact absurd (hi.2 (a i) (by simp) (b i) (by simp)) (not_le.2 (hab i))

/-- `L_k(VR(Y; r)) ≤ C(VR(Y; r)) ≤ θ(VR(Y; r)) ≤ d'(VR(Y; r)) ≤ dim VR(Y; r) + 1`. -/
theorem chain_rips (k : Type*) [CommRing k] (Y : Finset (Point n)) (r : ℕ) :
    leray k (rips Y r) ≤ collapsibilityNumber (rips Y r) ∧
      collapsibilityNumber (rips Y r) ≤ thetaNumber (rips Y r) ∧
      thetaNumber (rips Y r) ≤ lewNumber (rips Y r) ∧ lewNumber (rips Y r) ≤ kappa (rips Y r) := by
  have h := isLowerSet_rips Y r
  exact ⟨@lerayNumber_le_collapsibilityNumber (Point n) (Point.order n) k _ _ h,
    collapsibilityNumber_le_thetaNumber h,
    thetaNumber_le_lewNumber h (Set.toFinite _) (empty_mem_rips Y r), lewNumber_le_kappa _⟩

/-- **Proposition 3.1 of arXiv:2611.20820**, the chain: over every field `k`,
`reg(S/I) = L_k(Δ) ≤ C(Δ) ≤ θ(Δ) ≤ min {d'(Δ), cochord(H_{n,r})}` for `Δ = VR(I_n; r)`. -/
theorem proposition_3_1_chain (k : Type*) [Field k] (n r : ℕ) :
    faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤
        min (lewNumber (cubeRips n r)) (cochordalCoverNumber (farGraph n r)) := by
  have h := chain_rips k (univ : Finset (Point n)) r
  refine ⟨faceRingRegularity_eq k _ (empty_mem_rips _ _), h.1, h.2.1, le_min h.2.2.1 ?_⟩
  rw [proposition_3_1_flag]
  exact thetaNumber_le_cochordalCoverNumber _

/-- Induced subcomplexes do not have larger theta-numbers: `θ(VR(Y; r)) ≤ θ(VR(Y'; r))` for
`Y ⊆ Y'`. -/
theorem thetaNumber_rips_mono {Y Y' : Finset (Point n)} (h : Y ⊆ Y') :
    thetaNumber (rips Y r) ≤ thetaNumber (rips Y' r) := by
  rw [rips_eq_induced_of_subset h]
  exact thetaNumber_induced_le (isLowerSet_rips Y' r) Y

end HypercubeRips
