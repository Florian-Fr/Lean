module

public import TopComb.Index.InvolutionDegree.LinearChart
public import TopComb.TransformationGroups.LinearOrbitSpace
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCollar

/-!
# Degrees modulo two of equivariant maps of manifolds with involutions

Let `t` and `t'` be smooth involutions of closed connected manifolds `M` and `N` of the same
dimension, and let the fixed set of `t'` be connected of dimension `k`. If all components of the
fixed set of `t` have dimension at most `k`, then the degree modulo two of an equivariant map
`f : M → N` is the sum of the degrees modulo two of the restrictions of `f` to the components of
dimension `k` (`TopComb.InvolutionDegree.degreeModTwo_eq_sum`). The manifolds may be nonorientable.

The statement is a form of Corollary 3.11 of Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (p. 53). In the proof the transfer of the fundamental class of `M` to
the fixed set is compared with that of `N`. The component of degree `k` of the first is the sum of
the fundamental classes of the components of dimension `k`, and that of the second is the
fundamental class of the fixed set.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Metric Module Topology
open scoped Manifold ContDiff

namespace TopComb.InvolutionDegree

noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### The degree modulo two -/

open Classical in
/-- **The degree modulo two** of a map of closed connected manifolds of dimension `n`: it is `1` if
the map is not zero on homology modulo two in degree `n`, and `0` otherwise. -/
def degreeModTwo (n : ℕ) (f : C(X, Y)) : ZMod 2 := if hmap f n = 0 then 0 else 1

/-- `μ` is the only nonzero class. -/
def IsFundamental {n : ℕ} (μ : H X n) : Prop := μ ≠ 0 ∧ ∀ a, a ≠ 0 → a = μ

/-- The degree modulo two is the factor on the nonzero classes of the top degree. -/
theorem hmap_eq_degreeModTwo_smul {n : ℕ} (f : C(X, Y)) {μ : H X n} {ν : H Y n}
    (hμ : IsFundamental μ) (hν : IsFundamental ν) : hmap f n μ = degreeModTwo n f • ν := by
  by_cases h : hmap f n = 0
  · rw [degreeModTwo, ite_eq_left h, h, LinearMap.zero_apply, zero_smul]
  · rw [degreeModTwo, ite_eq_right h, one_smul]
    refine hν.2 _ fun h1 => h (LinearMap.ext fun a => ?_)
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, map_zero]
    · rw [hμ.2 a ha, h1, LinearMap.zero_apply]

theorem isFundamental_of_linearEquiv {n : ℕ} (e : H X n ≃ₗ[ZMod 2] ZMod 2) :
    IsFundamental (e.symm 1) := by
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨e.symm.map_ne_zero_iff.2 one_ne_zero, fun a ha => e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact h1 _ (e.map_ne_zero_iff.2 ha)

/-- A closed connected manifold of dimension `n` has exactly one nonzero class modulo two of
degree `n`. -/
theorem exists_isFundamental [T2Space X] [CompactSpace X] [ConnectedSpace X] {n : ℕ}
    (h : ∀ x : X, IsLocallyEuclideanAt x n) : ∃ μ : H X n, IsFundamental μ := by
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h).some
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact ⟨_, isFundamental_of_linearEquiv (singularHomologyZModTwoEquiv X
    (EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin x)⟩

theorem isZero_H_of_isLocallyEuclideanAt [T2Space X] {n k : ℕ}
    (h : ∀ x : X, IsLocallyEuclideanAt x n) (hk : n < k) : IsZero (H X k) := by
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h).some
  exact isZero_singularHomology_of_lt (M := X) (E := EuclideanSpace ℝ (Fin n)) coeffTwo
    finrank_euclideanSpace_fin hk

/-- A map of a one-point space has degree `1` in dimension `0`. -/
theorem degreeModTwo_of_subsingleton [Nonempty X] [Subsingleton X] (f : C(X, Y)) :
    degreeModTwo 0 f = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  have hX : ∀ x : X, IsLocallyEuclideanAt x 0 := fun x => by
    refine ⟨fun _ => x, ⟨?_, ?_⟩, 0, rfl⟩
    · exact .of_subsingleton _
    · rw [Set.range_const, (eq_univ_of_forall fun y => Subsingleton.elim y x : {x} = univ)]
      exact isOpen_univ
  obtain ⟨μ, hμ, -⟩ := exists_isFundamental hX
  refine ite_eq_right fun h => hμ ?_
  have h1 : hmap (.const Y x) 0 (hmap f 0 μ) = μ := by
    rw [hmap_hmap, show (ContinuousMap.const Y x).comp f = .id X from
      ContinuousMap.ext fun _ => Subsingleton.elim _ _, hmap_id]
  rw [← h1, h, LinearMap.zero_apply, map_zero]

/-- A constant map has degree zero in positive dimension. -/
theorem degreeModTwo_eq_zero_of_const [Nonempty X] {k : ℕ} (hk : 1 ≤ k) (f : C(X, Y))
    (hf : ∀ x x', f x = f x') : degreeModTwo k f = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : ∀ y : PUnit.{1}, IsLocallyEuclideanAt y 0 := fun y => by
    refine ⟨fun _ => y, ⟨.of_subsingleton _, ?_⟩, 0, rfl⟩
    rw [(eq_univ_of_forall fun _ => ⟨0, rfl⟩ :
      range (fun _ : EuclideanSpace ℝ (Fin 0) => y) = univ)]
    exact isOpen_univ
  have := ModuleCat.subsingleton_of_isZero (isZero_H_of_isLocallyEuclideanAt h1 hk)
  refine ite_eq_left (LinearMap.ext fun a => ?_)
  have h2 : f = (ContinuousMap.const PUnit (f x)).comp (.const X PUnit.unit) :=
    ContinuousMap.ext fun x' => hf x' x
  rw [h2, ← hmap_hmap, Subsingleton.elim (hmap (.const X PUnit.unit) k a) 0, map_zero,
    LinearMap.zero_apply]

/-! ### The homology of a space with finitely many open pieces -/

/-- Let `p` be a continuous map to a finite discrete space. Every class of `X` is a sum of classes
of the fibers of `p`. -/
theorem exists_eq_sum_fibers {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {p : X → ι} (hp : Continuous p) {n : ℕ} (a : H X n) :
    ∃ b : ∀ i, H (p ⁻¹' {i} : Set X) n, a = ∑ i, hmap (incl (p ⁻¹' {i})) n (b i) := by
  classical
  obtain ⟨x, hx⟩ := exists_isCls a
  have h1 : ∀ {k : ℕ} (σ : Simp X k), ∃ i, range σ.map ⊆ p ⁻¹' {i} := fun σ => by
    obtain ⟨_, u, rfl⟩ := range_nonempty σ.map
    refine ⟨p (σ.map u), ?_⟩
    rintro _ ⟨u', rfl⟩
    exact (isPreconnected_range σ.map.continuous).constant hp.continuousOn
      (mem_range_self _) (mem_range_self _)
  have h2 : ∀ {k : ℕ} (σ : Simp X k) {i j}, range σ.map ⊆ p ⁻¹' {i} → range σ.map ⊆ p ⁻¹' {j} →
      i = j := fun σ i j hi hj => by
    obtain ⟨z, hz⟩ := range_nonempty σ.map
    exact (hi hz).symm.trans (hj hz)
  have h3 : x = ∑ i, cut (p ⁻¹' {i}) n x := by
    apply (coeff X n).injective
    ext σ
    obtain ⟨i, hi⟩ := h1 σ
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i, coeff_cut, ite_eq_left hi]
    · intro j _ hj
      rw [coeff_cut, ite_eq_right fun h => hj (h2 σ h hi)]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have h4 : ∀ i, IsCyc n (cut (p ⁻¹' {i}) n x) := fun i => by
    cases n with
    | zero => trivial
    | succ n =>
      have h5 : ∑ j, bd X n (cut (p ⁻¹' {j}) (n + 1) x) = 0 := by
        rw [← map_sum, ← h3]
        exact hx.isCyc
      apply (coeff X n).injective
      ext σ
      rw [map_zero, Finsupp.zero_apply]
      by_cases h : range σ.map ⊆ p ⁻¹' {i}
      · have h6 := DFunLike.congr_fun (congrArg (coeff X n) h5) σ
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i, map_zero,
          Finsupp.zero_apply] at h6
        · exact h6
        · intro j _ hj
          exact mem_supp_iff.1 (bd_mem_supp (cut_mem_supp _ _)) σ fun h' => hj (h2 σ h' h)
        · exact fun h => (h (Finset.mem_univ i)).elim
      · exact mem_supp_iff.1 (bd_mem_supp (cut_mem_supp _ _)) σ h
  have h5 : ∀ i, ∃ b : H (p ⁻¹' {i} : Set X) n,
      IsCls (cut (p ⁻¹' {i}) n x) (hmap (incl (p ⁻¹' {i})) n b) := fun i => by
    obtain ⟨y, hy⟩ := mem_supp_iff_exists.1 (cut_mem_supp (p ⁻¹' {i}) x)
    obtain ⟨b, hb⟩ := (isCyc_of_push_incl (hy.symm ▸ h4 i)).exists_isCls
    exact ⟨b, hy ▸ hb.map _⟩
  choose b hb using h5
  refine ⟨b, hx.unique ?_⟩
  rw [h3]
  have h6 : ∀ s : Finset ι, IsCls (∑ i ∈ s, cut (p ⁻¹' {i}) n x)
      (∑ i ∈ s, hmap (incl (p ⁻¹' {i})) n (b i)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact isCls_zero
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (hb i).add ih
  exact h6 _

/-! ### The components of the fixed set -/

/-- A space that is locally Euclidean at every point is locally connected. -/
theorem locallyConnectedSpace_of_isLocallyEuclideanAt
    (h : ∀ x : X, ∃ m, IsLocallyEuclideanAt x m) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨m, hm⟩ := h x
  obtain ⟨φ, hφ, hx, hφU⟩ := hm.exists_subset hU
  exact ⟨range φ, hφU, hφ.isOpen_range, hx, isConnected_range hφ.continuous⟩

/-- A connected component, as a set. -/
abbrev component (c : ConnectedComponents X) : Set X := ConnectedComponents.mk ⁻¹' {c}

theorem connectedSpace_component (c : ConnectedComponents X) : ConnectedSpace (component c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  refine isConnected_iff_connectedSpace.1 ?_
  rw [component, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

theorem isOpen_component [LocallyConnectedSpace X] (c : ConnectedComponents X) :
    IsOpen (component c) :=
  (isOpen_discrete _).preimage ConnectedComponents.continuous_coe

theorem isClosed_component [LocallyConnectedSpace X] (c : ConnectedComponents X) :
    IsClosed (component c) :=
  (isClosed_discrete _).preimage ConnectedComponents.continuous_coe

/-- At its points, a component is locally Euclidean of the same dimension as the space. -/
theorem isLocallyEuclideanAt_component [LocallyConnectedSpace X] {m : ConnectedComponents X → ℕ}
    (hm : ∀ x : X, IsLocallyEuclideanAt x (m x)) {c : ConnectedComponents X} (x : component c) :
    IsLocallyEuclideanAt x (m c) := by
  have h := hm x.1
  rw [show ((x.1 : X) : ConnectedComponents X) = c from x.2] at h
  exact .of_map (isOpen_component c).isOpenEmbedding_subtypeVal h

/-- The covering dimension of a component of a compact locally Euclidean space. -/
theorem coveringDim_component [T2Space X] [CompactSpace X] {m : ConnectedComponents X → ℕ}
    (hm : ∀ x : X, IsLocallyEuclideanAt x (m x)) (c : ConnectedComponents X) :
    coveringDim (component c) = m c := by
  have := locallyConnectedSpace_of_isLocallyEuclideanAt fun x : X => ⟨_, hm x⟩
  have := connectedSpace_component c
  have : CompactSpace (component c) :=
    isCompact_iff_compactSpace.1 (isClosed_component c).isCompact
  have h := isLocallyEuclideanAt_component hm (c := c)
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun x => ⟨_, h x⟩).1
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt h

/-! ### The theorem -/

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {t : C(M, M)} (ht : ∀ x, t (t x) = x)
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] {t' : C(N, N)} (ht' : ∀ y, t' (t' y) = y) {n : ℕ}

omit [ConnectedSpace M] in
include ht in
/-- The fixed set of a smooth involution of a closed manifold of dimension `n` is locally Euclidean,
of dimension at most `n`. -/
theorem exists_isLocallyEuclideanAt_fix (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t)
    (hn : finrank ℝ E = n) (x : Fix t) : ∃ m ≤ n, IsLocallyEuclideanAt x m := by
  obtain ⟨T, e, -, he, hx, heT⟩ := exists_linearChart ht hs hn (show t x.1 = x.1 from x.2)
  refine ⟨_, ?_, isLocallyEuclideanAt_fix he heT hx⟩
  exact (fixedVectors T).finrank_le.trans finrank_euclideanSpace_fin.le

theorem isClosed_fix [T2Space X] (t : C(X, X)) : IsClosed (Fix t) :=
  isClosed_eq t.continuous continuous_id

omit [ConnectedSpace M] in
include ht in
/-- The fixed set of a smooth involution of a closed manifold has finitely many components. -/
theorem finite_connectedComponents_fix (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) :
    Finite (ConnectedComponents (Fix t)) := by
  have := locallyConnectedSpace_of_isLocallyEuclideanAt fun x : Fix t =>
    (exists_isLocallyEuclideanAt_fix ht hs rfl x).imp fun _ h => h.2
  have := isCompact_iff_compactSpace.1 (isClosed_fix t).isCompact
  infer_instance

omit [ConnectedSpace M] in
include ht in
/-- The components of the fixed set of a smooth involution of a closed manifold of dimension `n`
have dimensions, which are at most `n`. -/
theorem exists_dimension (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) (hn : finrank ℝ E = n) :
    ∃ m : ConnectedComponents (Fix t) → ℕ,
      (∀ x : Fix t, IsLocallyEuclideanAt x (m x)) ∧ ∀ c, m c ≤ n := by
  choose d hd1 hd2 using exists_isLocallyEuclideanAt_fix ht hs hn
  have hd : Continuous d := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq d).2 fun x => ?_)
    filter_upwards [(isOpen_setOf_isLocallyEuclideanAt (d x)).mem_nhds (hd2 x)] with y hy
    exact (hd2 y).eq hy
  refine ⟨hd.connectedComponentsLift, fun x => hd2 x, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact hd1 x

/-- An involution fixes the fundamental class modulo two. -/
theorem hmap_involution_eq {t : C(X, X)} (ht : ∀ x, t (t x) = x) {μ : H X n}
    (hμ : IsFundamental μ) : hmap t n μ = μ := by
  refine hμ.2 _ fun h => hμ.1 ?_
  have h1 : hmap t n (hmap t n μ) = μ := by
    rw [hmap_hmap, show t.comp t = .id X from ContinuousMap.ext ht, hmap_id]
  rw [← h1, h, map_zero]

include ht ht' in
/-- The case of dimension at least one of `degreeModTwo_eq_sum`. -/
theorem degreeModTwo_eq_sum_of_pos (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t)
    (hs' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ t') (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
    (hn : 1 ≤ n) [ConnectedSpace (Fix t')] {k : ℕ} (hk : ∀ y : Fix t', IsLocallyEuclideanAt y k)
    [Fintype (ConnectedComponents (Fix t))] {m : ConnectedComponents (Fix t) → ℕ}
    (hm : ∀ x : Fix t, IsLocallyEuclideanAt x (m x)) (hmk : ∀ c, m c ≤ k) (f : C(M, N))
    (hf : ∀ x, f (t x) = t' (f x)) :
    degreeModTwo n f =
      ∑ c with m c = k, degreeModTwo k ((fixMap f hf).comp (incl (component c))) := by
  classical
  have : LocallyConnectedSpace (Fix t) :=
    locallyConnectedSpace_of_isLocallyEuclideanAt fun x => ⟨_, hm x⟩
  have : CompactSpace (Fix t) := isCompact_iff_compactSpace.1 (isClosed_fix t).isCompact
  have : CompactSpace (Fix t') := isCompact_iff_compactSpace.1 (isClosed_fix t').isCompact
  have hkn : k ≤ n := by
    obtain ⟨y⟩ : Nonempty (Fix t') := inferInstance
    obtain ⟨j, hj, h⟩ := exists_isLocallyEuclideanAt_fix ht' hs' hE' y
    exact (hk y).eq h ▸ hj
  -- the fundamental classes and their transfers
  obtain ⟨μ, hμ⟩ := exists_isFundamental fun x : M =>
    hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x
  obtain ⟨ν, hν⟩ := exists_isFundamental fun y : N =>
    hE' ▸ isLocallyEuclideanAt_of_chartedSpace (E := E') y
  have hV' := vanishes_of_contMDiff ht' hs' hE'
  obtain ⟨w, hw⟩ := exists_isTransfer ht (vanishes_of_contMDiff ht hs hE)
    (hmap_involution_eq ht hμ)
  obtain ⟨w', hw'⟩ := exists_isTransfer ht' hV' (hmap_involution_eq ht' hν)
  have h1 : hmap (fixMap f hf) k (w k) = degreeModTwo n f • w' k := by
    have h2 := hw.map (ht' := ht') f hf
    rw [hmap_eq_degreeModTwo_smul f hμ hν] at h2
    by_cases hd : hmap f n = 0
    · rw [degreeModTwo, ite_eq_left hd, zero_smul] at h2 ⊢
      exact h2.eq_zero hV' hkn
    · rw [degreeModTwo, ite_eq_right hd, one_smul] at h2 ⊢
      exact h2.unique hV' hw' hkn
  -- the transfer of `N` is the fundamental class of the fixed set
  obtain ⟨κ, hκ⟩ := exists_isFundamental hk
  have h2 : w' k = κ := by
    obtain ⟨y⟩ : Nonempty (Fix t') := inferInstance
    refine hκ.2 _ fun h => ?_
    exact hw'.ne_sum hs' hE' hn hν.1 (hk y) (∅ : Finset (Fin 0)) (fun _ => PUnit)
      (fun _ => .const _ y) (by simp) (fun _ => 0) (by rw [h, Finset.sum_empty])
  -- the transfer of `M` is the sum of the fundamental classes of the components
  obtain ⟨a, ha⟩ := exists_eq_sum_fibers (ConnectedComponents.continuous_coe (α := Fix t)) (w k)
  have h3 : ∀ c, hmap ((fixMap f hf).comp (incl (component c))) k (a c) =
      (if m c = k then degreeModTwo k ((fixMap f hf).comp (incl (component c))) else 0) • κ := by
    intro c
    have hc := isLocallyEuclideanAt_component hm (c := c)
    have := connectedSpace_component c
    have : CompactSpace (component c) :=
      isCompact_iff_compactSpace.1 (isClosed_component c).isCompact
    by_cases hck : m c = k
    · rw [ite_eq_left hck]
      rw [hck] at hc
      obtain ⟨α, hα⟩ := exists_isFundamental hc
      have h5 : a c = α := by
        refine hα.2 _ fun h => ?_
        obtain ⟨x⟩ : Nonempty (component c) := inferInstance
        have h6 := hm x.1
        rw [show ((x.1 : Fix t) : ConnectedComponents (Fix t)) = c from x.2, hck] at h6
        refine hw.ne_sum hs hE hn hμ.1 h6 (Finset.univ.erase c) (fun c => component c)
          (fun c => incl (component c)) (fun d hd z hz => ?_) a ?_
        · refine Finset.ne_of_mem_erase hd ?_
          rw [← (show ((z.1 : Fix t) : ConnectedComponents (Fix t)) = d from z.2),
            show z.1 = x.1 from hz]
          exact x.2
        · rw [ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), h, map_zero, zero_add]
      rw [h5]
      exact hmap_eq_degreeModTwo_smul _ hα hκ
    · have h4 := ModuleCat.subsingleton_of_isZero
        (isZero_H_of_isLocallyEuclideanAt hc (lt_of_le_of_ne (hmk c) hck))
      rw [ite_eq_right hck, zero_smul, Subsingleton.elim (a c) 0, map_zero]
  rw [ha, map_sum, h2] at h1
  simp only [hmap_hmap] at h1
  rw [Finset.sum_congr rfl fun c _ => h3 c, ← Finset.sum_smul, ← Finset.sum_filter] at h1
  exact (smul_left_injective (ZMod 2) hκ.1 h1).symm

include ht ht' in
/-- **Degrees of equivariant maps of manifolds with involutions** (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Corollary 3.11, p. 53, for degrees modulo
two). Let `t` and `t'` be smooth involutions of closed connected manifolds `M` and `N` of dimension
`n`. Let the fixed set of `t'` be connected of dimension `k`, and let the component `c` of the fixed
set of `t` have dimension `m c ≤ k`. Then the degree modulo two of an equivariant map `f : M → N` is
the sum of the degrees modulo two of the restrictions of `f` to the components of dimension `k`. -/
theorem degreeModTwo_eq_sum (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t)
    (hs' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ t') (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
    [ConnectedSpace (Fix t')] {k : ℕ} (hk : ∀ y : Fix t', IsLocallyEuclideanAt y k)
    [Fintype (ConnectedComponents (Fix t))] {m : ConnectedComponents (Fix t) → ℕ}
    (hm : ∀ x : Fix t, IsLocallyEuclideanAt x (m x)) (hmk : ∀ c, m c ≤ k) (f : C(M, N))
    (hf : ∀ x, f (t x) = t' (f x)) :
    degreeModTwo n f =
      ∑ c with m c = k, degreeModTwo k ((fixMap f hf).comp (incl (component c))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in dimension zero both manifolds are points
    have h1 : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P],
        (∀ x : P, IsLocallyEuclideanAt x 0) → Subsingleton P := fun P _ _ _ _ h => by
      have := finite_of_forall_isLocallyEuclideanAt_zero h
      exact subsingleton_univ_iff.1 isPreconnected_univ.subsingleton
    have hM := h1 M fun x => hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x
    have hN := h1 N fun y => hE' ▸ isLocallyEuclideanAt_of_chartedSpace (E := E') y
    obtain ⟨y⟩ : Nonempty (Fix t') := inferInstance
    obtain rfl : k = 0 := by
      obtain ⟨j, hj, h⟩ := exists_isLocallyEuclideanAt_fix ht' hs' hE' y
      exact (hk y).eq h |>.trans (Nat.le_zero.1 hj)
    obtain ⟨x⟩ : Nonempty M := inferInstance
    let x' : Fix t := ⟨x, Subsingleton.elim _ _⟩
    have h2 : (Finset.univ.filter fun c => m c = 0) = {(x' : ConnectedComponents (Fix t))} := by
      ext c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      simp [Nat.le_zero.1 (hmk _), Subsingleton.elim z x']
    have : Nonempty (component (x' : ConnectedComponents (Fix t))) := ⟨⟨x', rfl⟩⟩
    rw [h2, Finset.sum_singleton, degreeModTwo_of_subsingleton, degreeModTwo_of_subsingleton]
  · exact degreeModTwo_eq_sum_of_pos ht ht' hs hs' hE hE' hn hk hm hmk f hf

end Main

end

end TopComb.InvolutionDegree
