module

public import TopComb.TransformationGroups.StratumCover

/-!
# Slice covers of the complement of a closed invariant set

Let a finite group act on a compact metrizable space and let `A` be a closed invariant set. The
complement of `A` is covered by the translates of countably many slices which accumulate only at
`A`, such that the frontiers of the translates meet the set of the points of each orbit type outside
`A` in a set of smaller dimension. The union of `A` and these frontiers is closed.

This is used for the comparison of degrees in Theorem 2.1 of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, pp. 32–35.

* `TopComb.LocallyConnectedComparison.exists_cover_small_frontier_within`: finitely many slices
  which cover a compact set, inside a given invariant open set.
* `TopComb.LocallyConnectedComparison.exists_invariant_function_zero_iff`: an invariant continuous
  function whose zero set is a given closed invariant set.
* `TopComb.LocallyConnectedComparison.exists_countable_cover_small_frontier`: the countable cover of
  the complement.
-/

@[expose] public section

open Set Pointwise Topology TopologicalSpace MulAction

namespace TopComb.LocallyConnectedComparison

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Finite slice cover with small frontiers inside an open set.** Let `A` be a closed invariant
set and let the points outside `A` of the orbit type `(H)` form a set of dimension at most
`n(H) + 1`. A compact subset `K` of an invariant open set `O` is covered by the translates of
finitely many slices `U i` such that the closures of the translates lie in `O` and the frontiers
meet the set of the points of type `(H)` outside `A` in a set of dimension at most `n(H)`. -/
theorem exists_cover_small_frontier_within [CompactSpace X] {A K O : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hk : IsCompact K) (hO : IsOpen O)
    (hiO : ∀ g : G, ∀ x ∈ O, g • x ∈ O) (hKO : K ⊆ O) (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x) + 1)) :
    ∃ (k : ℕ) (a : Fin k → X) (U : Fin k → Set X),
      (∀ i, a i ∈ K) ∧ (∀ i, IsOpen (U i)) ∧ (K ⊆ ⋃ i, (univ : Set G) • U i) ∧
      (∀ i (g : G), g ∈ stabilizer G (a i) → ∀ x ∈ U i, g • x ∈ U i) ∧
      (∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g ∈ stabilizer G (a i)) ∧
      (∀ i, closure (U i) ⊆ O) ∧
      ∀ i, ∀ x ∉ A, HasCoveringDimLE
        ((univ : Set G) • frontier (U i) ∩ (pointsOfType G (stabilizer G x) \ A) : Set X)
        (n (orbitTypeOf G x)) := by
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
      ((ho x).inter hO) (singleton_subset_iff.mpr ⟨(hS x).mem, hKO x.2⟩)
  obtain ⟨s, hcov⟩ := hk.elim_finite_subcover V hv fun x hxK =>
    mem_iUnion.mpr ⟨⟨x, hxK⟩, hx _ (mem_singleton x)⟩
  let e := (Fintype.equivFin s).symm
  let a (i) : X := (e i).val
  let U (i) := (univ : Set (stabilizer G (a i))) • V (e i)
  have hsub (i) : U i ⊆ S (e i) := by
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact (hS _).smul_mem g.2 (hs _ (subset_closure hy)).1
  refine ⟨_, a, U, fun i => (e i).val.2, fun i => (hv _).smul_left, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxK
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hxK)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have hm : x ∈ V (e i) := by rw [hi]; exact hxy
    exact mem_iUnion.mpr ⟨i, subset_saturation _ (subset_saturation _ hm)⟩
  · intro i g hg x h
    exact (saturation (stabilizer G (a i)) (V (e i))).smul_mem ⟨g, hg⟩ h
  · intro i g x hx hg
    exact (hS _).mem_stabilizer (hsub i hx) (hsub i hg)
  · intro i
    refine (closure_minimal (smul_subset_smul_left subset_closure)
      (isClosed_univ_smul_of_compactSpace isClosed_closure)).trans ?_
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact hiO g.val _ (hs _ hy).2
  · intro i x₀ _
    refine hasCoveringDimLE_inter_of_subset_saturation (G := G) (F := F (orbitTypeOf G x₀))
      (A := fun _ : Unit => frontier (V (e i))) (fun _ => isClosed_frontier) ?_
      (fun _ g => by rw [hF]; exact hdim (e i) (orbitTypeOf G x₀))
    rintro _ ⟨g, -, y, hy, rfl⟩
    obtain ⟨h, -, z, hz, rfl⟩ :=
      frontier_saturation_subset (stabilizer G (a i)) (hv (e i)) hy
    exact mem_iUnion.mpr ⟨(), g * h.val, mem_univ _, z, hz, mul_smul _ _ _⟩

/-- A closed invariant set is the zero set of a nonnegative invariant continuous function. -/
theorem exists_invariant_function_zero_iff {A : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) :
    ∃ ρ : C(X, ℝ), (∀ (g : G) x, ρ (g • x) = ρ x) ∧ (∀ x, 0 ≤ ρ x) ∧ ∀ x, ρ x = 0 ↔ x ∈ A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ContinuousMap.const X 1, fun _ _ => rfl, fun _ => zero_le_one, by simp⟩
  let _ := metrizableSpaceMetric X
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨⟨fun x => ∑ g : G, Metric.infDist (g • x) A, continuous_finsetSum _ fun g _ =>
    (Metric.continuous_infDist_pt A).comp (continuous_const_smul g)⟩, fun g x => ?_,
    fun x => Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg, fun x => ?_⟩
  · refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    simp [mul_smul]
  · change ∑ g : G, Metric.infDist (g • x) A = 0 ↔ x ∈ A
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Metric.infDist_nonneg]
    refine ⟨fun h => (ha.mem_iff_infDist_zero hne).mpr (by simpa using h 1 (Finset.mem_univ _)),
      fun h g _ => (ha.mem_iff_infDist_zero hne).mp (hi g x h)⟩

/-- **Countable slice cover of a complement.** Let a finite group act on a compact metrizable space,
let `A` be a closed invariant set and let the points outside `A` of the orbit type `(H)` form a set
of dimension at most `n(H) + 1`. The complement of `A` is covered by the translates of countably
many slices `U i` such that the union of `A` and the frontiers of all translates is closed, and the
frontiers meet the set of the points of type `(H)` outside `A` in a set of dimension at most `n(H)`.
-/
theorem exists_countable_cover_small_frontier [CompactSpace X] {A : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (n : OrbitType G → ℕ)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x) + 1)) :
    ∃ (ι : Type) (_ : Countable ι) (a : ι → X) (U : ι → Set X),
      (∀ i, a i ∉ A) ∧ (∀ i, IsOpen (U i)) ∧ (Aᶜ ⊆ ⋃ i, (univ : Set G) • U i) ∧
      (∀ i (g : G), g ∈ stabilizer G (a i) → ∀ x ∈ U i, g • x ∈ U i) ∧
      (∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g ∈ stabilizer G (a i)) ∧
      (let B := ⋃ i, (univ : Set G) • frontier (U i)
       IsClosed (A ∪ B) ∧ (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ ∀ x ∉ A,
         HasCoveringDimLE (B ∩ (pointsOfType G (stabilizer G x) \ A) : Set X)
           (n (orbitTypeOf G x))) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  obtain ⟨ρ, hρG, hρ0, hρA⟩ := exists_invariant_function_zero_iff ha hi
  have hpos {x : X} (hx : x ∉ A) : 0 < ρ x := (hρ0 x).lt_of_ne fun h => hx ((hρA x).mp h.symm)
  -- the layers and their neighbourhoods
  let K (j : ℕ) : Set X := {x | 1 / ((j : ℝ) + 2) ≤ ρ x ∧ (j = 0 ∨ ρ x ≤ 1 / ((j : ℝ) + 1))}
  let O (j : ℕ) : Set X := {x | 0 < ρ x ∧ (j = 0 ∨ ρ x < 1 / (j : ℝ))}
  have hK (j) : IsCompact (K j) := by
    have h1 : IsClosed {x | 1 / ((j : ℝ) + 2) ≤ ρ x} := isClosed_le continuous_const ρ.continuous
    have h2 : IsClosed {x | j = 0 ∨ ρ x ≤ 1 / ((j : ℝ) + 1)} :=
      (isClosed_const (p := j = 0)).union (isClosed_le ρ.continuous continuous_const)
    exact (h1.inter h2).isCompact
  have hO (j) : IsOpen (O j) :=
    (isOpen_lt continuous_const ρ.continuous).inter
      ((isOpen_const (p := j = 0)).union (isOpen_lt ρ.continuous continuous_const))
  have hKO (j) : K j ⊆ O j := by
    rintro x ⟨h1, h2⟩
    refine ⟨lt_of_lt_of_le (by positivity) h1, h2.elim Or.inl fun h => ?_⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl h0
    · have : (0 : ℝ) < j := Nat.cast_pos.mpr h0
      exact Or.inr (h.trans_lt (one_div_lt_one_div_of_lt this (lt_add_one _)))
  have hiO (j) (g : G) (x : X) (hx : x ∈ O j) : g • x ∈ O j := by
    simpa only [O, mem_ofPred_eq, hρG] using hx
  choose k a U haK hU hcov hst hun hcl hdim using fun j =>
    exists_cover_small_frontier_within ha hi (hK j) (hO j) (hiO j) (hKO j) n hd
  let B (i : Σ j, Fin (k j)) : Set X := (univ : Set G) • frontier (U i.1 i.2)
  have hB (i) : IsClosed (B i) := isClosed_univ_smul_of_compactSpace isClosed_frontier
  have hBO (i) : B i ⊆ O i.1 := by
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact hiO _ g y (hcl _ _ (frontier_subset_closure hy))
  refine ⟨Σ j, Fin (k j), inferInstance, fun i => a i.1 i.2, fun i => U i.1 i.2,
    fun i h => ?_, fun i => hU _ _, fun x hx => ?_, fun i => hst _ _, fun i => hun _ _, ?_, ?_, ?_⟩
  · exact (hKO _ (haK i.1 i.2)).1.ne' ((hρA _).mpr h)
  · have hx' := hpos hx
    obtain ⟨j, hj⟩ : ∃ j, x ∈ K j := by
      by_cases h : 1 / 2 ≤ ρ x
      · exact ⟨0, by simpa using h, Or.inl rfl⟩
      · have hex : ∃ j : ℕ, 1 / ((j : ℝ) + 2) ≤ ρ x := by
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hx'
          exact ⟨j, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hj.le⟩
        classical
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · exact Or.inl h0
        · have hm := Nat.find_min hex (Nat.sub_lt h0 one_pos)
          rw [not_le, Nat.cast_pred h0] at hm
          refine Or.inr (hm.le.trans_eq ?_)
          ring
    obtain ⟨i, h⟩ := mem_iUnion.mp (hcov j hj)
    exact mem_iUnion.mpr ⟨⟨j, i⟩, h⟩
  · -- the frontiers accumulate only at `A`
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    have hxA : x ∉ A := fun h => hx (Or.inl h)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos (hpos hxA))
    let I : Set (Σ j, Fin (k j)) := {i | i.1 < N + 1}
    have hI : I.Finite := by
      have : I = ⋃ j ∈ Iio (N + 1), range fun i : Fin (k j) => (⟨j, i⟩ : Σ j, Fin (k j)) := by
        ext ⟨j, i⟩
        simp [I]
      rw [this]
      exact (finite_Iio _).biUnion fun _ _ => finite_range _
    have h1 : IsOpen {y | ρ x / 2 < ρ y} := isOpen_lt continuous_const ρ.continuous
    have h2 : IsOpen (⋃ i ∈ I, B i)ᶜ := (hI.isClosed_biUnion fun i _ => hB i).isOpen_compl
    refine Filter.mem_of_superset ((h1.inter h2).mem_nhds
      ⟨half_lt_self (hpos hxA), fun h => hx (Or.inr ?_)⟩) ?_
    · obtain ⟨i, -, h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion.mpr ⟨i, h⟩
    · rintro y ⟨hy, hyB⟩ (h | h)
      · have : ρ x / 2 < 0 := by simpa only [mem_ofPred_eq, (hρA y).mpr h] using hy
        linarith [hpos hxA]
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        refine hyB (mem_iUnion₂.mpr ⟨i, ?_, hi⟩)
        change i.1 < N + 1
        rcases (hBO i hi).2 with h0 | h0
        · omega
        · by_contra hc
          have h3 : ((N : ℝ) + 1) ≤ i.1 := by exact_mod_cast not_lt.mp hc
          have h4 := one_div_le_one_div_of_le (by positivity) h3
          have h5 : ρ x / 2 < ρ y := hy
          linarith
  · intro g x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (saturation G (frontier (U i.1 i.2))).smul_mem g hi⟩
  · intro x hx
    let C := ⋃ i, B i
    let T := pointsOfType G (stabilizer G x) \ A
    refine hasCoveringDimLE_of_countable_isClosed_cover
      (F := fun i : Σ j, Fin (k j) => (Subtype.val ⁻¹' B i : Set ↥(C ∩ T)))
      (fun i => (hB i).preimage continuous_subtype_val)
      (eq_univ_of_forall fun y => by simpa using mem_iUnion.mp y.2.1) fun i => ?_
    exact ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict (B i ∩ T)
      fun y => ⟨y.2, y.1.2.2⟩).hasCoveringDimLE (hdim i.1 i.2 x hx)

end TopComb.LocallyConnectedComparison
