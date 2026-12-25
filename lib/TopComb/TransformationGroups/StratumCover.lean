module

public import TopComb.Dimension.StratifiedFrontier
public import TopComb.TransformationGroups.MixedCover
public import TopComb.TransformationGroups.StrataDimension

/-!
# Slice covers with small frontiers in each orbit type

For a finite group acting on a compact metrizable space, a compact set is covered by the translates
of finitely many slices such that the frontiers of the translates meet the set of the points of each
orbit type in a set of smaller dimension. The bounds may depend on the orbit type, and only the
points outside a given closed invariant set are considered. This is used for the comparison of
degrees in Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Lemma 2.2 (pp. 33–35).

* `TopComb.isLocallyClosed_pointsOfType_of_finite`: the points of one orbit type form a locally closed set.
* `TopComb.exists_cover_small_frontier_orbitTypes`: the cover.
-/

@[expose] public section

open Set Pointwise Topology TopologicalSpace MulAction

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- For a finite group the points of one orbit type form a locally closed set. -/
theorem isLocallyClosed_pointsOfType_of_finite (H : Subgroup G) :
    IsLocallyClosed (pointsOfType G H : Set X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact isLocallyClosed_pointsOfType
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) H

/-- **Finite slice cover with small frontiers in each orbit type.** Let `A` be a closed invariant
set and let the points outside `A` of the orbit type `(H)` form a set of dimension at most
`n(H) + 1`. A compact set `K` is covered by the translates of finitely many slices `U i` such that
the frontiers of all translates meet this set in a set of dimension at most `n(H)`. -/
theorem exists_cover_small_frontier_orbitTypes [CompactSpace X] {A K : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hk : IsCompact K) (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x) + 1)) :
    ∃ (k : ℕ) (a : Fin k → X) (U : Fin k → Set X),
      (∀ i, a i ∈ K) ∧ (∀ i, IsOpen (U i)) ∧ (K ⊆ ⋃ i, (univ : Set G) • U i) ∧
      (∀ i (g : G), g ∈ stabilizer G (a i) → ∀ x ∈ U i, g • x ∈ U i) ∧
      (∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g ∈ stabilizer G (a i)) ∧
      (let B := ⋃ i, (univ : Set G) • frontier (U i)
       IsClosed B ∧ (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ ∀ x ∉ A,
         HasCoveringDimLE (B ∩ (pointsOfType G (stabilizer G x) \ A) : Set X)
           (n (orbitTypeOf G x))) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : Finite (OrbitType G) := by
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    exact Finite.of_surjective _ orbitType_mk_surjective
  -- the sets of the points outside `A` of one orbit type
  let F (t : OrbitType G) : Set X := {x | orbitTypeOf G x = t} \ A
  have hF (t : OrbitType G) (g : G) : (g • ·) ⁻¹' F t = F t := by
    ext x
    refine and_congr (by simp only [mem_ofPred_eq, orbitTypeOf_smul])
      (not_congr ⟨fun h => ?_, hi g x⟩)
    simpa using hi g⁻¹ _ h
  have hc (t) : IsLocallyClosed (F t) := by
    obtain ⟨H, rfl⟩ := orbitType_mk_surjective t
    exact (isLocallyClosed_pointsOfType_of_finite H).inter ha.isOpen_compl.isLocallyClosed
  have hdisj : Pairwise fun s t => Disjoint (F s) (F t) := fun s t hst =>
    disjoint_left.mpr fun x hx hx' => hst (hx.1.symm.trans hx'.1)
  have hf (t) : HasCoveringDimLE (F t) (n t + 1) := by
    rcases (F t).eq_empty_or_nonempty with h | ⟨x, rfl, hx⟩
    · have : IsEmpty (F t) := isEmpty_coe_sort.mpr h
      exact (hasCoveringDimLT_zero_iff.mpr this).mono (Nat.zero_le _)
    · exact hd x hx
  choose S ho hS using fun x : K => exists_isSlice_of_finite_orbit
    (show (orbit G (x : X)).Finite from finite_range fun g : G => g • (x : X))
  choose V hv hx hs hdim using fun x : K =>
    exists_open_stratified_frontier F hc hdisj (fun t => n t + 1) hf isClosed_singleton
      (ho x) (singleton_subset_iff.mpr (hS x).mem)
  obtain ⟨s, hcov⟩ := hk.elim_finite_subcover V hv fun x hxK =>
    mem_iUnion.mpr ⟨⟨x, hxK⟩, hx _ (mem_singleton x)⟩
  let e := (Fintype.equivFin s).symm
  let a (i) : X := (e i).val
  let U (i) := (univ : Set (stabilizer G (a i))) • V (e i)
  have hsub (i) : U i ⊆ S (e i) := by
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact (hS _).smul_mem g.2 (hs _ (subset_closure hy))
  refine ⟨_, a, U, fun i => (e i).val.2, fun i => (hv _).smul_left, ?_, ?_, ?_,
    isClosed_iUnion_of_finite (fun _ => isClosed_univ_smul_of_compactSpace isClosed_frontier),
    ?_, ?_⟩
  · intro x hxK
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hxK)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have hm : x ∈ V (e i) := by rw [hi]; exact hxy
    exact mem_iUnion.mpr ⟨i, subset_saturation _ (subset_saturation _ hm)⟩
  · intro i g hg x h
    exact (saturation (stabilizer G (a i)) (V (e i))).smul_mem ⟨g, hg⟩ h
  · intro i g x hx hg
    exact (hS _).mem_stabilizer (hsub i hx) (hsub i hg)
  · intro g x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (saturation G (frontier (U i))).smul_mem g hi⟩
  · intro x₀ _
    refine hasCoveringDimLE_inter_of_subset_saturation (G := G) (F := F (orbitTypeOf G x₀))
      (A := fun i => frontier (V (e i))) (fun _ => isClosed_frontier) ?_
      (fun i g => by rw [hF]; exact hdim (e i) (orbitTypeOf G x₀))
    intro x hx
    obtain ⟨i, g, -, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨h, -, z, hz, rfl⟩ :=
      frontier_saturation_subset (stabilizer G (a i)) (hv (e i)) hy
    exact mem_iUnion.mpr ⟨i, g * h.val, mem_univ _, z, hz, mul_smul _ _ _⟩

end TopComb
