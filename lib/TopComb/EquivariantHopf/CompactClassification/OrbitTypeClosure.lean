module

public import TopComb.EquivariantHopf.ManifoldClassification.OtherTypes
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.LocallySmoothTube

/-!
# The closure of the points with a fixed isotropy group

Let a compact Lie group `G` act locally smoothly on a Hausdorff space `M`, and let `L` be a closed
subgroup.

* `TopComb.eventually_exists_normalizer_smul`: near a point `x ∈ M^L`, each point of `M^L` is
  `n s` for an element `n` of the normalizer of `L` and a point `s` of the slice at `x`.
* `TopComb.eventually_mem_closure_stabilizer`: if the points with isotropy group `L` accumulate at
  `x ∈ M^L`, they are dense in a neighbourhood of `x` in `M^L`. The proof is an induction over the
  isotropy group `K` of `x`: in the slice representation of `K` the points outside the subspace
  fixed by `K` have smaller isotropy groups, and two points can be joined, up to a sign of one of
  them, by a segment outside this subspace.
* `TopComb.isClosed_otherTypes_of_lie`: the points of `M` whose orbit types do not occur outside a
  closed invariant set `A` form a closed set, if the fixed sets `M^H` are connected for the isotropy
  groups `H` of the points outside `A`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Pointwise Manifold

open scoped ContDiff

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **The orbits of the normalizer on a fixed set of cosets are open.** For closed subgroups `L ≤ K`
of a compact Lie group `G`, each coset near `K` which is fixed by `L` is the coset of an element of
the normalizer of `L`. -/
theorem eventually_exists_normalizer_mk_eq {L K : Subgroup G} (hL : IsClosed (L : Set G))
    (hK : IsClosed (K : Set G)) (hLK : L ≤ K) :
    ∀ᶠ g in 𝓝 (1 : G), (∀ l ∈ L, g⁻¹ * l * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (L : Set G), (n : G ⧸ K) = g := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (K : Set G) := hK
  have hf : Finite (orbitRel.Quotient (Subgroup.normalizer (L : Set G))
      (fixedPointsNormalizer L K)) := by
    obtain ⟨-, d, cs, hl⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hl
    exact finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) hL hK
  let q₀ : fixedPointsNormalizer L K := ⟨((1 : G) : G ⧸ K),
    (mem_fixedPointsNormalizer_mk_iff 1).mpr fun l hl => by simpa using hLK hl⟩
  have : CompactSpace (Subgroup.normalizer (L : Set G)) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_normalizer hL).isCompact
  -- the orbit of the base point is the complement of finitely many compact sets
  have ho (q : fixedPointsNormalizer L K) :
      IsClosed (orbit (Subgroup.normalizer (L : Set G)) q) :=
    (isCompact_range (by fun_prop)).isClosed
  let r := orbitRel (Subgroup.normalizer (L : Set G)) (fixedPointsNormalizer L K)
  have h₁ : IsClosed (⋃ c : {c : Quotient r // c ≠ Quotient.mk r q₀},
      (Quotient.mk r ⁻¹' {c.1})) := by
    refine isClosed_iUnion_of_finite fun c => ?_
    obtain ⟨⟨q⟩, -⟩ := c
    convert ho q using 1
    ext q'
    exact Quotient.eq (r := r)
  have h₂ : (⋃ c : {c : Quotient r // c ≠ Quotient.mk r q₀}, (Quotient.mk r ⁻¹' {c.1}))ᶜ ∈ 𝓝 q₀ :=
    h₁.isOpen_compl.mem_nhds (by simp [eq_comm])
  obtain ⟨U, hU, hU'⟩ := (mem_nhds_subtype _ _ _).mp h₂
  filter_upwards [QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hU] with g hg hgL
  have h₃ := @hU' ⟨(g : G ⧸ K), (mem_fixedPointsNormalizer_mk_iff g).mpr hgL⟩ hg
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_preimage, mem_singleton_iff] at h₃
  have h₄ := not_not.mp fun h => h₃ ⟨_, h⟩ rfl
  obtain ⟨n, hn⟩ := Quotient.exact (s := r) h₄
  refine ⟨n, n.2, ?_⟩
  have h₅ := congrArg Subtype.val hn
  change (n : G) • ((1 : G) : G ⧸ K) = g at h₅
  rwa [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h₅

variable {M : Type*} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- **Points of a fixed set near a slice.** Let `S` be a slice at `x ∈ M^L`. Each point of `M^L`
near `x` is `n s` for an element `n` of the normalizer of `L` and a point `s ∈ S`. -/
theorem eventually_exists_normalizer_smul {L : Subgroup G} (hL : IsClosed (L : Set G)) {x : M}
    {S : Set M} (hS : IsSlice G x S) (hx : L ≤ stabilizer G x) :
    ∀ᶠ z in 𝓝 x, L ≤ stabilizer G z →
      ∃ n ∈ Subgroup.normalizer (L : Set G), ∃ s ∈ S, n • s = z := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hc : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨U, hU, hUo, h1⟩ := mem_nhds_iff.mp (eventually_exists_normalizer_mk_eq hG hL hc hx)
  filter_upwards [(hS.isOpen_smul hUo).mem_nhds ⟨1, h1, x, hS.mem, one_smul G x⟩]
  rintro _ ⟨g, hg, s, hs, rfl⟩ hz
  have hgL (l : G) (hl : l ∈ L) : g⁻¹ * l * g ∈ stabilizer G x := by
    refine hS.mem_stabilizer hs ?_
    have h₁ : l • g • s = g • s := hz hl
    rwa [mul_smul, mul_smul, h₁, inv_smul_smul]
  obtain ⟨n, hn, hng⟩ := hU hg hgL
  have hk : n⁻¹ * g ∈ stabilizer G x := QuotientGroup.eq.mp hng
  exact ⟨n, hn, (n⁻¹ * g) • s, hS.smul_mem hk hs, by simp [smul_smul]⟩

/-- **The points with isotropy group `L` are dense near an accumulation point in `M^L`**, for a
locally smooth action of a compact Lie group. -/
theorem eventually_mem_closure_stabilizer (hM : IsLocallySmooth G M) {L : Subgroup G}
    (hL : IsClosed (L : Set G)) {x : M} (hx : L ≤ stabilizer G x)
    (hxL : x ∈ closure {y : M | stabilizer G y = L}) :
    ∀ᶠ z in 𝓝 x, L ≤ stabilizer G z → z ∈ closure {y : M | stabilizer G y = L} := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hcl (z : M) : IsClosed (stabilizer G z : Set G) :=
    TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)
  set D := {y : M | stabilizer G y = L} with hD
  suffices H : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ x : M, stabilizer G x = K → L ≤ K →
      x ∈ closure D → ∀ᶠ z in 𝓝 x, L ≤ stabilizer G z → z ∈ closure D from
    H _ (hcl x) x rfl hx hxL
  refine closedSubgroup_induction hG (P := fun K => ∀ x : M, stabilizer G x = K → L ≤ K →
      x ∈ closure D → ∀ᶠ z in 𝓝 x, L ≤ stabilizer G z → z ∈ closure D) ?_
  rintro _ - ih x rfl hLK hxD
  obtain ⟨S, hS⟩ := hM x
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  let η : EuclideanSpace ℝ (Fin m) → M := fun v => (e.symm v : M)
  have hη : Continuous η := continuous_subtype_val.comp e.symm.continuous
  have hst (v) (g : G) : g ∈ stabilizer G (η v) ↔
      ∃ h : g ∈ stabilizer G x, orthogonalOp ρ ⟨g, h⟩ v = v := by
    constructor
    · intro hg
      have h : g ∈ stabilizer G x := hS.1.mem_stabilizer (e.symm v).2 (by
        rw [mem_stabilizer_iff.mp hg]
        exact (e.symm v).2)
      exact ⟨h, e.symm.injective (Subtype.ext ((he ⟨g, h⟩ v).trans hg))⟩
    · rintro ⟨h, hv⟩
      exact (he ⟨g, h⟩ v).symm.trans (congrArg η hv)
  have hle (v) : stabilizer G (η v) ≤ stabilizer G x := fun g hg => ((hst v g).mp hg).1
  -- the closure of `D` is invariant under the normalizer of `L`
  have hns (n : G) (z : M) (g : G) : g ∈ stabilizer G (n • z) ↔ n⁻¹ * g * n ∈ stabilizer G z := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  have hNL {n : G} (hn : n ∈ Subgroup.normalizer (L : Set G)) {z : M} :
      L ≤ stabilizer G (n • z) ↔ L ≤ stabilizer G z := by
    constructor
    · intro h g hg
      simpa [mul_assoc] using (hns n z _).mp (h ((Subgroup.mem_normalizer_iff.mp hn g).mp hg))
    · intro h g hg
      exact (hns n z g).mpr (h ((Subgroup.mem_normalizer_iff''.mp hn g).mp hg))
  have hND {n : G} (hn : n ∈ Subgroup.normalizer (L : Set G)) {z : M} :
      n • z ∈ D ↔ z ∈ D := by
    constructor
    · refine fun h => le_antisymm (fun g hg => ?_) ((hNL hn).mp h.ge)
      exact (Subgroup.mem_normalizer_iff.mp hn g).mpr
        (h.le ((hns n z _).mpr (by simpa [mul_assoc] using hg)))
    · refine fun h => le_antisymm (fun g hg => ?_) ((hNL hn).mpr h.ge)
      exact (Subgroup.mem_normalizer_iff''.mp hn g).mpr (h.le ((hns n z g).mp hg))
  have hNc {n : G} (hn : n ∈ Subgroup.normalizer (L : Set G)) {z : M} (hz : z ∈ closure D) :
      n • z ∈ closure D :=
    map_mem_closure (continuous_const_smul n) hz fun y hy => (hND hn).mpr hy
  have hnear := eventually_exists_normalizer_smul hG hL hS.1 hLK
  -- a point of the slice with isotropy group `L`
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, η t₁ ∈ D := by
    obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.mp hxD _ hnear
    obtain ⟨n, hn, s, hs, rfl⟩ := hz (le_of_eq (Eq.symm hzD))
    refine ⟨e ⟨s, hs⟩, ?_⟩
    change ((e.symm (e ⟨s, hs⟩) : S) : M) ∈ D
    rw [e.symm_apply_apply]
    exact (hND hn).mp hzD
  -- the claim for the points of the slice
  suffices key : ∀ v, L ≤ stabilizer G (η v) → η v ∈ closure D by
    filter_upwards [hnear] with z hz hzL
    obtain ⟨n, hn, s, hs, rfl⟩ := hz hzL
    have h₁ := key (e ⟨s, hs⟩)
    have h₂ : η (e ⟨s, hs⟩) = s := by
      change ((e.symm (e ⟨s, hs⟩) : S) : M) = s
      rw [e.symm_apply_apply]
    rw [h₂] at h₁
    exact hNc hn (h₁ ((hNL hn).mp hzL))
  have hlin {a b : ℝ} {v w : EuclideanSpace ℝ (Fin m)} {g : G} (hv : g ∈ stabilizer G (η v))
      (hw : g ∈ stabilizer G (η w)) : g ∈ stabilizer G (η (a • v + b • w)) := by
    obtain ⟨h, h₁⟩ := (hst v g).mp hv
    obtain ⟨_, h₂⟩ := (hst w g).mp hw
    exact (hst _ g).mpr ⟨h, by rw [map_add, map_smul, map_smul, h₁, h₂]⟩
  -- a segment on which no point is fixed by the isotropy group of `x`
  have hseg {t v} (ht : η t ∈ D) (hv : L ≤ stabilizer G (η v))
      (h : ∀ c ∈ Icc (0 : ℝ) 1, ¬ stabilizer G x ≤ stabilizer G (η ((1 - c) • t + c • v))) :
      η v ∈ closure D := by
    let γ : unitInterval → M := fun c => η ((1 - (c : ℝ)) • t + (c : ℝ) • v)
    have hγ : Continuous γ := by fun_prop
    have hQ : IsClopen (γ ⁻¹' closure D) := by
      refine ⟨isClosed_closure.preimage hγ, isOpen_iff_mem_nhds.mpr fun c hc => ?_⟩
      have hγL (c' : unitInterval) : L ≤ stabilizer G (γ c') := fun g hg =>
        hlin (ht.ge hg) (hv hg)
      have := ih _ (hcl (γ c)) (lt_of_le_not_ge (hle _) (h c c.2)) (γ c) rfl (hγL c) hc
      filter_upwards [hγ.continuousAt.eventually this] with c' hc'
      exact hc' (hγL c')
    have h₁ := hQ.eq_univ ⟨0, subset_closure (by simpa [γ] using ht)⟩
    simpa [γ] using h₁.ge (mem_univ 1)
  have hneg : η (-t₁) ∈ D := by
    refine le_antisymm (fun g hg => ?_) fun g hg => ?_
    · have := hlin (a := -1) (b := 0) hg hg
      exact ht₁.le (by simpa using this)
    · have := hlin (a := -1) (b := 0) (ht₁.ge hg) (ht₁.ge hg)
      simpa using this
  rcases hLK.lt_or_eq with hlt | heq
  swap
  · exact fun v hv => subset_closure (le_antisymm ((hle v).trans heq.ge) hv)
  -- the points which are not fixed by the isotropy group of `x`
  have hoff (v) (hv : L ≤ stabilizer G (η v)) (hv' : ¬ stabilizer G x ≤ stabilizer G (η v)) :
      η v ∈ closure D := by
    by_cases h : ∀ c ∈ Icc (0 : ℝ) 1, ¬ stabilizer G x ≤ stabilizer G (η ((1 - c) • t₁ + c • v))
    · exact hseg ht₁ hv h
    push Not at h
    obtain ⟨c, hc, h⟩ := h
    refine hseg hneg hv fun c' hc' h' => ?_
    have hc1 : c ≠ 1 := by
      rintro rfl
      exact hv' (by simpa using h)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hlt.not_ge (by simpa using h.trans (by simpa using ht₁.le))
    have hpos : 0 < c' * (1 - c) + c * (1 - c') := by
      have h₁ : 0 < c := lt_of_le_of_ne hc.1 hc0.symm
      have h₂ : 0 < 1 - c := sub_pos.mpr (lt_of_le_of_ne hc.2 hc1)
      rcases hc'.1.eq_or_lt with h₃ | h₃
      · rw [← h₃]
        simpa using h₁
      · exact add_pos_of_pos_of_nonneg (mul_pos h₃ h₂) (mul_nonneg h₁.le (sub_nonneg.mpr hc'.2))
    refine hlt.not_ge fun g hg => ht₁.le ?_
    have h₁ := hlin (a := c' / (c' * (1 - c) + c * (1 - c')))
      (b := -c / (c' * (1 - c) + c * (1 - c'))) (h hg) (h' hg)
    convert h₁ using 2
    congr 1
    have h₂ : t₁ = ((c' * (1 - c) + c * (1 - c')) / (c' * (1 - c) + c * (1 - c'))) • t₁ := by
      rw [div_self hpos.ne', one_smul]
    conv_lhs => rw [h₂]
    module
  intro v hv
  by_cases hv' : stabilizer G x ≤ stabilizer G (η v)
  swap
  · exact hoff v hv hv'
  have h₁ : Filter.Tendsto (fun c : ℝ => η (v + c • t₁)) (𝓝[≠] 0) (𝓝 (η v)) := by
    have h₂ : Continuous fun c : ℝ => η (v + c • t₁) := by fun_prop
    have h₃ := h₂.tendsto 0
    rw [zero_smul, add_zero] at h₃
    exact h₃.mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto h₁ ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  refine hoff _ (fun g hg => by simpa using hlin (a := 1) (b := c) (hv hg) (ht₁.ge hg)) fun h => ?_
  refine hlt.not_ge fun g hg => ht₁.le ?_
  have h₂ := hlin (a := c⁻¹) (b := -c⁻¹) (h hg) (hv' hg)
  convert h₂ using 2
  congr 1
  have h₃ : t₁ = (c⁻¹ * c) • t₁ := by rw [inv_mul_cancel₀ hc, one_smul]
  conv_lhs => rw [h₃]
  module

/-- If the points with isotropy group `L ≤ H` accumulate at one point of a connected fixed set
`M^H`, they accumulate at all points of `M^H`. -/
theorem fixedPoints_subset_closure_stabilizer_of_lie (hM : IsLocallySmooth G M) {H L : Subgroup G}
    (hL : IsClosed (L : Set G)) (hLH : L ≤ H)
    (hH : IsPreconnected (fixedSubMulAction H M : Set M)) {x : M}
    (hx : x ∈ fixedSubMulAction H M) (hxL : x ∈ closure {y : M | stabilizer G y = L}) :
    (fixedSubMulAction H M : Set M) ⊆ closure {y : M | stabilizer G y = L} := by
  have : PreconnectedSpace (fixedSubMulAction H M) := isPreconnected_iff_preconnectedSpace.mp hH
  let Q : Set (fixedSubMulAction H M) := (↑) ⁻¹' closure {y : M | stabilizer G y = L}
  have hle (z : fixedSubMulAction H M) : L ≤ stabilizer G (z : M) := fun g hg => z.2 g (hLH hg)
  have hQ : IsClopen Q := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_mem_closure_stabilizer hG hM hL (hle z) hz)] with w hw
    exact hw (hle w)
  intro y hy
  exact (hQ.eq_univ ⟨⟨x, hx⟩, hxL⟩).ge (mem_univ (⟨y, hy⟩ : fixedSubMulAction H M))

end TopComb

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

include hG

/-- **The points whose orbit type does not occur outside `A` form a closed set**, for a locally
smooth action of a compact Lie group, a closed invariant set `A`, and connected fixed sets `M^H` for
the isotropy groups `H` of the points outside `A`. -/
theorem isClosed_otherTypes_of_lie (hM : IsLocallySmooth G M) {A : Set M} (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M)) :
    IsClosed (otherTypes G A) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hx'
  obtain ⟨y, hy, hyx⟩ := exists_stabilizer_eq_of_notMem hA hx'
  have hcl (z : M) : IsClosed (stabilizer G z : Set G) :=
    TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)
  obtain ⟨S, hS⟩ := hM x
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  let η : EuclideanSpace ℝ (Fin m) → M := fun v => (e.symm v : M)
  have hη : Continuous η := continuous_subtype_val.comp e.symm.continuous
  -- a point of the slice whose orbit type does not occur outside `A`
  obtain ⟨_, ⟨g, -, s, hs, rfl⟩, h₀⟩ := mem_closure_iff_nhds.mp hx _
    ((hS.1.isOpen_smul (U := (univ : Set G)) isOpen_univ).mem_nhds
      ⟨1, mem_univ _, x, hS.1.mem, one_smul G x⟩)
  replace h₀ : s ∈ otherTypes G A := by simpa using smul_mem_otherTypes A g⁻¹ h₀
  have hηs : η (e ⟨s, hs⟩) = s := by
    change ((e.symm (e ⟨s, hs⟩) : S) : M) = s
    rw [e.symm_apply_apply]
  have hst (v) (g : G) : g ∈ stabilizer G (η v) ↔
      ∃ h : g ∈ stabilizer G x, orthogonalOp ρ ⟨g, h⟩ v = v := by
    constructor
    · intro hg
      have h : g ∈ stabilizer G x := hS.1.mem_stabilizer (e.symm v).2 (by
        rw [mem_stabilizer_iff.mp hg]
        exact (e.symm v).2)
      exact ⟨h, e.symm.injective (Subtype.ext ((he ⟨g, h⟩ v).trans hg))⟩
    · rintro ⟨h, hv⟩
      exact (he ⟨g, h⟩ v).symm.trans (congrArg η hv)
  have hL : stabilizer G s ≤ stabilizer G x := fun g hg =>
    ((hst (e ⟨s, hs⟩) g).mp (by rwa [hηs])).1
  -- the points on the ray from `x` to `s` have the isotropy group of `s`
  have h₁ : x ∈ closure {y : M | stabilizer G y = stabilizer G s} := by
    have h₁ : Filter.Tendsto (fun c : ℝ => η (c • e ⟨s, hs⟩)) (𝓝[≠] 0) (𝓝 x) := by
      have h₂ : Continuous fun c : ℝ => η (c • e ⟨s, hs⟩) := by fun_prop
      have h₃ := h₂.tendsto 0
      rw [zero_smul, show η 0 = x by
        change ((e.symm 0 : S) : M) = x
        rw [← h0, e.symm_apply_apply]] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h₁ ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    conv_rhs => rw [← hηs]
    ext g
    rw [hst, hst]
    refine exists_congr fun h => ?_
    rw [map_smul]
    exact (smul_right_injective _ hc).eq_iff
  have h₂ : closure {y : M | stabilizer G y = stabilizer G s} ⊆ A := by
    refine closure_minimal (fun z hz => ?_) hAc
    by_contra h
    exact h₀ z h (congrArg OrbitType.mk hz)
  exact hy (h₂ (fixedPoints_subset_closure_stabilizer_of_lie hG hM (hcl s) hL
    (hconn _ ⟨y, hy, hyx⟩) (fun g hg => hg) h₁ fun g hg => hyx.ge hg))

end TopComb
