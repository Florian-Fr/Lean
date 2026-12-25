module

public import KushkuleyBalanov.Chapter3.Comparison
public import TopComb.Index.SphereDegree

/-!
# Chapter 5, Remark 5.11. The dimensions of the fixed sets

Remark 5.11 (p. 119) concerns equivariant maps `f : X → Y` between manifolds with an action of a
finite `p`-group `G`: if the degree of `f` is not divisible by `p`, then `dim X^H = dim Y^H` for all
subgroups `H`. This is proved here for the unit sphere `Y = S(V)` of an orthogonal representation
under the inequalities `dim X^H ≤ dim Y^H` which occur in Chapter 3. The manifold `X` is a closed
topological manifold and the action on it is continuous. For two representation spheres see
`KushkuleyBalanov.lemma_5_3_real`, where the inequalities are not needed.

If the fixed sets of `X` are not connected, a condition of this kind is needed. The equivariant
connected sum of a sphere `S(V)` with `S(W)` along a free orbit, for representations `V` and `W` of
the same dimension of a cyclic group of odd prime order `p` with `2 ≤ dim V^G < dim W^G`, has an
equivariant map to `S(V)` of degree congruent to `1` modulo `p`, and the dimension of its fixed set
is that of `S(W)^G`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb

namespace KushkuleyBalanov

/-- The fixed sets of a subgroup `L` of a subgroup `H` and of its image in `G` have the same
dimension. -/
theorem coveringDim_fixed_map_subtype {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {H : Subgroup G} (L : Subgroup H) : coveringDim (fixedSubMulAction L X) =
      coveringDim (fixedSubMulAction (L.map H.subtype) X) := by
  refine (Homeomorph.setCongr (s := (fixedSubMulAction L X : Set X))
    (t := (fixedSubMulAction (L.map H.subtype) X : Set X)) ?_).coveringDim_congr
  ext x
  constructor
  · rintro hx _ ⟨g, hg, rfl⟩
    exact hx g hg
  · exact fun hx g hg => hx g ⟨g, hg, rfl⟩

variable {G : Type*} [Group G] [Finite G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [MulAction G M] [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)

include hρ

/-- **Remark 5.11** (p. 119) for maps from a manifold to a representation sphere. Let `G` be a
finite `p`-group and let `f : M → S(V)` be an equivariant map whose degree is not divisible by `p`.
If `dim M^H ≤ dim S(V)^H` for all subgroups `H`, then equality holds for all subgroups `H`. -/
theorem remark_5_11 {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (f : C(M, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hle : ∀ H : Subgroup G, coveringDim (fixedSubMulAction H M) ≤
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)))
    (hd : ¬ o.degree oS hE f ≡ 0 [ZMOD (p : ℤ)]) (H : Subgroup G) :
    coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) := by
  by_contra hne
  have hlt := lt_of_le_of_ne (hle H) hne
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : Nontrivial (sphere (0 : V) 1) := SphereDegree.nontrivial_sphere
  obtain ⟨y⟩ : Nonempty (fixedSubMulAction H (sphere (0 : V) 1)) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [coveringDim_eq_bot_iff.mpr hn] at hlt
    exact not_lt_bot hlt
  have : ContinuousConstSMul H M := ⟨fun g => continuous_const_smul (g : G)⟩
  have : ContinuousConstSMul H (sphere (0 : V) 1) := ⟨fun g => continuous_const_smul (g : G)⟩
  have ht : (⊤ : Subgroup H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine hd ((corollary_3_2_a_of_coveringDim (G := H) (ρ.comp H.subtype) (fun g => hρ g) oS o hE f
    (ContinuousMap.const M y.1) (fun g => hf g) (fun g _ => (y.2 g g.2).symm) (fun x => ?_)
    (hG.to_subgroup H) (Or.inr ?_)).trans ?_)
  · dsimp only
    rw [coveringDim_fixed_map_subtype, coveringDim_fixed_map_subtype]
    exact hle _
  · rw [coveringDim_fixed_map_subtype, coveringDim_fixed_map_subtype, ht]
    exact hlt
  · rw [SphereDegree.degree_eq_zero_of_homotopic_const o oS hE finrank_euclideanSpace_fin
      (y := y.1) (.refl _)]

end KushkuleyBalanov
