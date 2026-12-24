module

public import TopComb.CompactClassifyingFiltration.SimplexUnionExtension
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import TopComb.EquivariantRetracts.Products

/-!
# Maps to and from compact Euclidean neighbourhood retracts

Let `Z` be a compact Euclidean neighbourhood retract.

* `IsENR.exists_polyhedral_approximation`: for each `n` there are a finite simplicial complex `S` of
  dimension at most `n` and one map `r : |S| → Z` such that every map `f : K → Z` of a compact
  Hausdorff space of covering dimension at most `n` is homotopic to a composite `r ∘ p` with
  `p : K → |S|`.
* `SpheresNull.nullhomotopic_of_isENR`: a map from `Z` to a space in which all maps of spheres are
  null-homotopic is null-homotopic.
* `IsENR.exists_finite_spheres`: if the maps `S^{k-1} → Z`, `k ≤ n`, are null-homotopic, there are
  finitely many maps `ψ_j : Sⁿ → Z` such that for every map `i : Z → X` for which all `i ∘ ψ_j` are
  null-homotopic, `i ∘ a` is null-homotopic for all maps `a : Sⁿ → Z`. This replaces the finite
  generation of `π_n(Z)`; no homology groups are used.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

local notation "I" => unitInterval

namespace TopComb

/-- **Approximation by one polyhedron.** Let `Z` be a compact Euclidean neighbourhood retract and
`n` a natural number. There are a finite simplicial complex `S` of dimension at most `n` and a map
`r : |S| → Z` such that every map `f : K → Z` of a compact Hausdorff space `K` of covering dimension
at most `n` is homotopic to `r ∘ p` for a map `p : K → |S|`. -/
theorem IsENR.exists_polyhedral_approximation {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    [CompactSpace Z] (hZ : IsENR Z) (n : ℕ) :
    ∃ (m : ℕ) (S : Set (Finset (Fin m))) (r : (Fin m → ℝ) → Z)
      (hr : ContinuousOn r (simplexUnion S)), (∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1) ∧
      (∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧
      ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K], HasCoveringDimLE K n →
        ∀ f : C(K, Z), ∃ p : C(K, simplexUnion S),
          f.Homotopic ((⟨(simplexUnion S).domRestrict r, hr.domRestrict⟩ : C(_, Z)).comp p) := by
  classical
  obtain ⟨N, e, U, ρ, he, hU, heU, hρ, hρe⟩ := hZ.resolve_left (not_isEmpty_iff.2 ‹_›)
  have hec := he.continuous
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ z, ball (e z) ε ⊆ U := by
    obtain ⟨ε, hε, h⟩ := (isCompact_range hec).exists_thickening_subset_open hU heU
    exact ⟨ε, hε, fun z ↦ (ball_subset_thickening (mem_range_self z) _).trans h⟩
  -- a finite covering by small sets
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun c : Z ↦ {z : Z | e z ∈ ball (e c) ε})
    (fun c ↦ isOpen_ball.preimage hec) fun z _ ↦ mem_iUnion.2 ⟨z, mem_ball_self hε⟩
  let b : Fin t.card → Z := fun i ↦ (t.equivFin.symm i : Z)
  have hb : ∀ z, ∃ i, e z ∈ ball (e (b i)) ε := fun z ↦ by
    obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    refine ⟨t.equivFin ⟨c, hc⟩, ?_⟩
    change e z ∈ ball (e (t.equivFin.symm (t.equivFin ⟨c, hc⟩) : Z)) ε
    rw [Equiv.symm_apply_apply]
    exact hz
  let q : (Fin t.card → ℝ) → EuclideanSpace ℝ (Fin N) := fun w ↦ ∑ i, w i • e (b i)
  have hq : Continuous q := by fun_prop
  let S : Set (Finset (Fin t.card)) :=
    {σ | (σ.Nonempty ∧ σ.card ≤ n + 1) ∧ ∃ z, ∀ i ∈ σ, e (b i) ∈ ball (e z) ε}
  have hqball : ∀ {σ : Finset (Fin t.card)} {z : Z}, (∀ i ∈ σ, e (b i) ∈ ball (e z) ε) →
      ∀ w ∈ simplexFace σ, q w ∈ ball (e z) ε := fun {σ z} h w hw ↦ by
    change ∑ i, w i • e (b i) ∈ _
    rw [← Finset.sum_subset (Finset.subset_univ σ) fun i _ hi ↦ by rw [hw.2.1 i hi, zero_smul]]
    exact (convex_ball (e z) ε).sum_mem (fun i _ ↦ hw.1 i) hw.2.2 h
  have hqU : MapsTo q (simplexUnion S) U := fun w hw ↦ by
    obtain ⟨σ, ⟨-, z, hz⟩, hw⟩ := mem_simplexUnion.1 hw
    exact hεU z (hqball hz w hw)
  have hr : ContinuousOn (fun w ↦ ρ (q w)) (simplexUnion S) := hρ.comp hq.continuousOn hqU
  refine ⟨t.card, S, fun w ↦ ρ (q w), hr, fun σ hσ ↦ hσ.1, fun σ ⟨⟨_, hc⟩, z, hz⟩ τ hτ hne ↦
    ⟨⟨hne, (Finset.card_le_card hτ).trans hc⟩, z, fun i hi ↦ hz i (hτ hi)⟩, fun {K} _ _ _ hK f ↦ ?_⟩
  obtain ⟨l, hl, hlc⟩ := exists_partitionOfUnity_card_finsupport_le hK
    (fun i ↦ {x : K | e (f x) ∈ ball (e (b i)) ε})
    (fun i ↦ isOpen_ball.preimage (hec.comp f.continuous))
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 (hb (f x)))
  let s : K → Finset (Fin t.card) := fun x ↦ Finset.univ.filter fun i ↦ l i x ≠ 0
  have hs : ∀ x, ∀ i ∈ s x, e (b i) ∈ ball (e (f x)) ε := fun x i hi ↦
    mem_ball_comm.1 (hl i (subset_tsupport _ (Finset.mem_filter.1 hi).2))
  have hps : ∀ x, (fun i ↦ l i x) ∈ simplexFace (s x) := fun x ↦ by
    have h0 : ∀ i ∉ s x, l i x = 0 := fun i hi ↦ by
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    refine ⟨fun i ↦ l.nonneg i x, h0, ?_⟩
    have h1 := l.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ h0 i hi
  have hsS : ∀ x, s x ∈ S := fun x ↦ by
    refine ⟨⟨simplexFace_nonempty_of_mem (hps x), (Finset.card_le_card fun i hi ↦ ?_).trans
      (hlc x)⟩, f x, hs x⟩
    rw [PartitionOfUnity.mem_finsupport]
    exact (Finset.mem_filter.1 hi).2
  let p : C(K, simplexUnion S) :=
    ⟨fun x ↦ ⟨fun i ↦ l i x, mem_simplexUnion.2 ⟨s x, hsS x, hps x⟩⟩, by fun_prop⟩
  let κ : I × K → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (1 - (x.1 : ℝ)) • e (f x.2) + (x.1 : ℝ) • q (p x.2)
  have hκ : Continuous κ := by fun_prop
  have hκball : ∀ x, κ x ∈ ball (e (f x.2)) ε := fun x ↦
    (convex_ball _ _) (mem_ball_self hε) (hqball (hs x.2) _ (hps x.2))
      (by linarith [x.1.2.2]) x.1.2.1 (by ring)
  refine ⟨p, ⟨⟨⟨fun x ↦ ρ (κ x), hρ.comp_continuous hκ fun x ↦ hεU _ (hκball x)⟩, fun x ↦ ?_,
    fun x ↦ ?_⟩⟩⟩
  · have : κ (0, x) = e (f x) := by simp [κ]
    exact (congrArg ρ this).trans (hρe _)
  · have : κ (1, x) = q (p x) := by simp [κ]
    exact congrArg ρ this

/-- **Maps from compact Euclidean neighbourhood retracts.** If all maps of spheres to `W` are
null-homotopic, every map from a compact Euclidean neighbourhood retract to `W` is null-homotopic.
-/
theorem SpheresNull.nullhomotopic_of_isENR {W K : Type*} [TopologicalSpace W] [TopologicalSpace K]
    [CompactSpace K] (hK : IsENR K) (hW : ∀ k, SpheresNull W k) (f : C(K, W)) :
    f.Nullhomotopic := by
  rcases isEmpty_or_nonempty K with h | h
  · obtain ⟨w⟩ := zero_iff.1 (hW 0)
    refine ⟨w, ?_⟩
    rw [show f = .const _ w from ContinuousMap.ext fun x ↦ (h.false x).elim]
  have := hK.metrizableSpace
  obtain ⟨n, hn⟩ := hK.exists_hasCoveringDimLE
  obtain ⟨m, S, r, hr, -, hS, h⟩ := hK.exists_polyhedral_approximation n
  obtain ⟨p, hp⟩ := h hn (.id K)
  obtain ⟨w, hw⟩ := (nullhomotopic_of_spheresNull hS hW
    (f.comp ⟨(simplexUnion S).domRestrict r, hr.domRestrict⟩)).comp_left p
  exact ⟨w, ((ContinuousMap.Homotopic.refl f).comp hp).trans hw⟩

/-- **Finitely many maps of the `n`-sphere.** Let `Z` be a nonempty compact Euclidean neighbourhood
retract such that the maps `S^{k-1} → Z` are null-homotopic for `k ≤ n`. There are finitely many
maps `ψ_j : Sⁿ → Z` such that for every map `i : Z → X` for which all `i ∘ ψ_j` are null-homotopic,
`i ∘ a` is null-homotopic for every map `a : Sⁿ → Z`. -/
theorem IsENR.exists_finite_spheres {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (hZ : IsENR Z) {n : ℕ} (hn : ∀ k ≤ n, SpheresNull Z k) :
    ∃ (J : Type) (_ : Finite J) (ψ : J → C(sphere (0 : Fin (n + 1) → ℝ) 1, Z)),
      ∀ {X : Type*} [TopologicalSpace X] (i : C(Z, X)), (∀ j, (i.comp (ψ j)).Nullhomotopic) →
        ∀ a : C(sphere (0 : Fin (n + 1) → ℝ) 1, Z), (i.comp a).Nullhomotopic := by
  have := SpheresNull.zero_iff.1 (hn 0 (Nat.zero_le n))
  obtain ⟨m, S, r, hr, hcard, hS, h⟩ := hZ.exists_polyhedral_approximation n
  obtain ⟨J, ψ, hψ⟩ := exists_finite_obstruction_nullhomotopic hS (fun σ hσ ↦ (hcard σ hσ).2)
    (fun k hk ↦ hn k (Nat.lt_succ_iff.1 hk)) hr
  refine ⟨J, inferInstance, ψ, fun {X} _ i hi a ↦ ?_⟩
  have hdim : HasCoveringDimLE (sphere (0 : Fin (n + 1) → ℝ) 1) n := by
    simpa using hasCoveringDimLE_unitSphere (Fin (n + 1) → ℝ)
  obtain ⟨p, hp⟩ := h hdim a
  obtain ⟨x, hx⟩ := (hψ i hi).comp_left p
  exact ⟨x, ((ContinuousMap.Homotopic.refl i).comp hp).trans hx⟩

end TopComb
