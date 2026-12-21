module

public import TopComb.TransformationGroups.UniversalSpace
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Equivariant embeddings of equivariant neighborhood retracts

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, Proposition II (8.6), p. 158 (after
Dold, *Lectures on Algebraic Topology*, IV.8.6 and p. 81): if `X` is a `G`-ENR and
`i : X → W` is any `G`-embedding into a `G`-module, then `i(X)` is a `G`-retract of a
neighbourhood. `G`-ENRs are lib's `IsOrthogonalNeighborhoodRetract` (an invariant open set of an
orthogonal representation retracting equivariantly onto an embedded copy of `X`), `G`-modules are
continuous orthogonal representations `ρ' : G → O(k)` and `G` is a compact group.

* `isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract`, `locallyCompactSpace_of_...`:
  a `G`-ENR is locally compact, so its image under any embedding into a Hausdorff space is locally
  closed;
* `exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract`: **Proposition II (8.6)**.
  The proof follows Dold: `i(X)` is closed in the invariant open set `O = W ∖ (cl i(X) ∖ i(X))`,
  the map `e ∘ i⁻¹ : i(X) → V` into the representation of the definition extends equivariantly
  over `O` (Tietze–Gleason), and `i ∘ r ∘ Φ` retracts `O ∩ Φ⁻¹(N)` onto `i(X)`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A `G`-ENR is locally compact: its image in the representation is closed in an open set. -/
theorem locallyCompactSpace_of_isOrthogonalNeighborhoodRetract {X : Type*} [TopologicalSpace X]
    [MulAction G X] (hX : IsOrthogonalNeighborhoodRetract G X) : LocallyCompactSpace X := by
  obtain ⟨m, ρ, e, N, r, -, he, -, hN, heN, -, hr, hre, -⟩ := hX
  refine he.isInducing.locallyCompactSpace ⟨N, closure (range e), hN, isClosed_closure, ?_⟩
  refine Subset.antisymm (fun v hv => ⟨heN hv, subset_closure hv⟩) ?_
  rintro v ⟨hvN, hvc⟩
  by_contra hve
  let ψ := fun w => e (r w) - w
  have hψ : ContinuousAt ψ v :=
    (he.continuous.continuousAt.comp (hr.continuousAt (hN.mem_nhds hvN))).sub continuousAt_id
  have hne : ψ v ≠ 0 := sub_ne_zero.2 fun h => hve ⟨r v, h⟩
  obtain ⟨_, hw, x, rfl⟩ := mem_closure_iff_nhds.1 hvc _ (hψ.eventually_ne hne)
  exact (show ψ (e x) ≠ 0 from hw) (by simp [ψ, hre])

/-- The image of a `G`-ENR under an embedding into a Hausdorff space is locally closed. -/
theorem isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract {X W : Type*}
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace W] [T2Space W]
    (hX : IsOrthogonalNeighborhoodRetract G X) {i : X → W} (hi : IsEmbedding i) :
    IsLocallyClosed (range i) := by
  have := locallyCompactSpace_of_isOrthogonalNeighborhoodRetract hX
  refine isLocallyClosed_iff_isLocallyClosedAt.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [isLocallyClosedAt_iff_closure_eventuallySubset]
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
  rw [hi.isInducing.nhds_eq_comap, Filter.mem_comap] at hK
  obtain ⟨t, ht, htK⟩ := hK
  filter_upwards [interior_mem_nhds.2 ht] with z hz hzc
  have hclosed : IsClosed (i '' K) := (hKc.image hi.continuous).isClosed
  have hsub : interior t ∩ range i ⊆ i '' K := by
    rintro _ ⟨hy, x', rfl⟩
    exact ⟨x', htK (show i x' ∈ t from interior_subset hy), rfl⟩
  have : z ∈ closure (interior t ∩ range i) :=
    isOpen_interior.inter_closure ⟨hz, hzc⟩
  obtain ⟨x', -, rfl⟩ := hclosed.closure_subset_iff.2 hsub (closure_mono subset_rfl this)
  exact ⟨x', rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Proposition II (8.6)** (tom Dieck, *Transformation Groups*, p. 158). Let `G` be a compact
group, `X` a `G`-ENR (`IsOrthogonalNeighborhoodRetract G X`) and `i : X → ℝᵏ` an equivariant
embedding into a continuous orthogonal representation `ρ'`. Then `i(X)` is an equivariant
retract of an invariant open neighbourhood `O`: there is `R : O → i(X)`, continuous,
equivariant, with `R = id` on `i(X)`. -/
theorem exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract {X : Type*}
    [TopologicalSpace X] [MulAction G X] (hX : IsOrthogonalNeighborhoodRetract G X) {k : ℕ}
    (ρ' : G →* Matrix.orthogonalGroup (Fin k) ℝ) (hρ' : Continuous ρ')
    {i : X → EuclideanSpace ℝ (Fin k)} (hi : IsEmbedding i)
    (hiG : ∀ (g : G) (x : X), i (g • x) = orthogonalOp ρ' g (i x)) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin k)))
      (R : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)),
      IsOpen O ∧ range i ⊆ O ∧ (∀ g : G, ∀ v ∈ O, orthogonalOp ρ' g v ∈ O) ∧
        ContinuousOn R O ∧ MapsTo R O (range i) ∧ (∀ v ∈ range i, R v = v) ∧
        ∀ g : G, ∀ v ∈ O, R (orthogonalOp ρ' g v) = orthogonalOp ρ' g (R v) := by
  classical
  have hlc := isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract hX hi
  obtain ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩ := hX
  let _ := orthogonalMulAction ρ'
  set s : Set (EuclideanSpace ℝ (Fin k)) := range i
  -- the closure of `s` is invariant, and so is the open set `O₁ = coborder s`
  have hcG : ∀ (g : G) (v : EuclideanSpace ℝ (Fin k)), v ∈ closure s →
      orthogonalOp ρ' g v ∈ closure s := by
    intro g v hv
    refine (map_mem_closure (orthogonalOp ρ' g).continuous hv fun w ⟨x, hx⟩ => ⟨g • x, ?_⟩)
    rw [hiG, hx]
  set O₁ := coborder s
  have hO₁ : IsOpen O₁ := hlc.isOpen_coborder
  have hO₁G : ∀ (g : G), ∀ v ∈ O₁, orthogonalOp ρ' g v ∈ O₁ := by
    intro g v hv
    rw [mem_coborder_iff_imp] at hv ⊢
    intro hgv
    have hv' : v ∈ closure s := by
      have := hcG g⁻¹ _ hgv
      rwa [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one] at this
    obtain ⟨x, rfl⟩ := hv hv'
    exact ⟨g • x, hiG g x⟩
  -- the action of `G` on `O₁`
  let P : SubMulAction G (EuclideanSpace ℝ (Fin k)) := ⟨O₁, fun g v hv => hO₁G g v hv⟩
  have hcont : ContinuousSMul G P :=
    ⟨Continuous.subtype_mk (((continuous_orthogonalOp ρ' hρ').comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)) _⟩
  -- the closed invariant set `i(X) ⊆ O₁` and the map `e ∘ i⁻¹` on it
  let A : Set P := {w | (w : EuclideanSpace ℝ (Fin k)) ∈ s}
  have hA : IsClosed A := isClosed_preimage_val_coborder
  have hAG : ∀ (g : G), ∀ a ∈ A, g • a ∈ A := by
    rintro g a ⟨x, hx⟩
    exact ⟨g • x, by rw [hiG, hx]; rfl⟩
  let f : P → EuclideanSpace ℝ (Fin m) := fun w =>
    if h : (w : EuclideanSpace ℝ (Fin k)) ∈ range i then e (hi.toHomeomorph.symm ⟨w, h⟩) else 0
  have hfi : ∀ (w : P) (x : X), (w : EuclideanSpace ℝ (Fin k)) = i x → f w = e x := by
    intro w x hx
    have h : (w : EuclideanSpace ℝ (Fin k)) ∈ range i := ⟨x, hx.symm⟩
    simp only [f, h, ↓reduceDIte]
    congr 1
    have := congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨_, h⟩)
    rw [IsEmbedding.toHomeomorph_apply_coe] at this
    exact hi.injective (this.trans hx)
  have hf : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict f = fun a : A => e (hi.toHomeomorph.symm ⟨a.1.1, a.2⟩) := by
      funext a
      have h : ((a : P) : EuclideanSpace ℝ (Fin k)) ∈ range i := a.2
      change f a = _
      simp only [f, h, ↓reduceDIte]
    rw [this]
    exact he.continuous.comp (hi.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
  have hfG : ∀ (g : G), ∀ a ∈ A, f (g • a) = orthogonalOp ρ g (f a) := by
    rintro g ⟨v, hv⟩ ⟨x, hx⟩
    rw [hfi (g • ⟨v, hv⟩) (g • x) (by rw [hiG, hx]; rfl), hfi _ x hx.symm, heG]
  obtain ⟨Φ, hΦG, hΦA⟩ := exists_orthogonal_extension ρ hρ hA hAG hf hfG
  -- extend `Φ` by zero outside `O₁`
  let Φ' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) := fun v =>
    if h : v ∈ O₁ then Φ ⟨v, h⟩ else 0
  have hΦ' : ContinuousOn Φ' O₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : O₁.domRestrict Φ' = fun v : O₁ => Φ ⟨v.1, v.2⟩ := by
      funext ⟨v, hv⟩
      simp [Φ', hv]
    rw [this]
    exact Φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hΦ'i : ∀ x, Φ' (i x) = e x := by
    intro x
    have hx : i x ∈ O₁ := subset_coborder ⟨x, rfl⟩
    simp only [Φ', hx, ↓reduceDIte]
    rw [@hΦA ⟨i x, hx⟩ ⟨x, rfl⟩]
    exact hfi _ x rfl
  have hΦ'G : ∀ (g : G), ∀ v ∈ O₁, Φ' (orthogonalOp ρ' g v) = orthogonalOp ρ g (Φ' v) := by
    intro g v hv
    simp only [Φ', hv, hO₁G g v hv, ↓reduceDIte]
    exact hΦG g ⟨v, hv⟩
  -- the neighbourhood and the retraction
  refine ⟨O₁ ∩ Φ' ⁻¹' N, fun v => i (r (Φ' v)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΦ'.isOpen_inter_preimage hO₁ hN
  · rintro _ ⟨x, rfl⟩
    exact ⟨subset_coborder ⟨x, rfl⟩, by rw [mem_preimage, hΦ'i]; exact heN ⟨x, rfl⟩⟩
  · rintro g v ⟨hv, hvN⟩
    exact ⟨hO₁G g v hv, by rw [mem_preimage, hΦ'G g v hv]; exact hNG g _ hvN⟩
  · exact hi.continuous.comp_continuousOn
      (hr.comp (hΦ'.mono inter_subset_left) fun v hv => hv.2)
  · exact fun v _ => ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    simp only [hΦ'i, hre]
  · rintro g v ⟨hv, hvN⟩
    simp only
    rw [hΦ'G g v hv, hrG g _ hvN, hiG]
