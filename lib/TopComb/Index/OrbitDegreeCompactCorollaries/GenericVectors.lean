module

public import TopComb.Index.OrbitDegreeCompact.GenericIsotropy
public import TopComb.Index.OrbitDegreeCompact.MaximalTorusDegree
public import TopComb.Index.OrbitDegreeCorollaries.GenericVectors

/-!
# Isotropy groups in a linear chart for compact Lie groups

Let a compact Lie group `G` act locally smoothly on a closed manifold `M`, and let `H` be a subgroup
such that only finitely many subgroups are isotropy groups of points of `M^H`. This is the case if
`H` is closed with a finite Weyl group, see `TopComb.OrbitDegreeCompact.finite_isotropy_fixed`, and
if `G` is commutative. The isotropy groups of the points of `M^H` near `z` are contained in that of
`z`. If `K ⊇ H` is an isotropy group with connected fixed set, each linear chart for a group
`L ⊇ K` contains points with isotropy group `K`, and the elements of `K` which fix a given `H`-fixed
vector of the chart form an isotropy group. For finite groups see
`TopComb.OrbitDegree.LinearTube.exists_isotropy_eq`. This is used for Corollary 3.8 of Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (pp. 52 and 74).

* `TopComb.OrbitDegreeCompact.finite_isotropy_of_commGroup`: the isotropy groups for commutative
  groups;
* `TopComb.OrbitDegreeCompact.eventually_stabilizer_le`: the isotropy groups near a point of `M^H`;
* `TopComb.OrbitDegreeCompact.exists_chart_isotropy_eq`: points of a chart with isotropy group `K`;
* `TopComb.OrbitDegreeCompact.exists_chart_isotropy_inter`: the isotropy groups in `K` of the
  vectors of the chart.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-- The orbit types of a commutative group correspond to its subgroups. -/
theorem orbitType_mk_injective_of_commGroup {A : Type*} [CommGroup A] :
    Function.Injective (OrbitType.mk : Subgroup A → OrbitType A) := fun B C h => by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp h
  rw [← hg]
  ext b
  refine ⟨fun hb => ⟨b, hb, by simp⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  simpa using hc

/-- Let `S i` be finitely many sets of linear isometries. For all small `l ≠ 0`, each set which
fixes `w + l u` also fixes `u`. -/
theorem eventually_fixes_of_finite {ι J T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (θ : J → (T ≃ₗᵢ[ℝ] T)) {F : Set ι} (hF : F.Finite) (S : ι → Set J) (w u : T) :
    ∀ᶠ l : ℝ in 𝓝[≠] 0, ∀ i ∈ F, (∀ j ∈ S i, θ j (w + l • u) = w + l • u) →
      ∀ j ∈ S i, θ j u = u := by
  refine (eventually_all_finite hF).mpr fun i _ => ?_
  by_cases hu : ∀ j ∈ S i, θ j u = u
  · exact Eventually.of_forall fun _ _ => hu
  · push Not at hu
    obtain ⟨j, hj, hu⟩ := hu
    -- at most one `l` satisfies the equation
    let B : Set ℝ := {l | θ j (w + l • u) = w + l • u}
    have hB : B.Subsingleton := by
      intro l hl l' hl'
      by_contra hne
      have h₁ : θ j (w + l • u) = w + l • u := hl
      have h₂ : θ j (w + l' • u) = w + l' • u := hl'
      rw [map_add, map_smul] at h₁ h₂
      have h₃ : (l - l') • θ j u = (l - l') • u := by
        have h₄ := congrArg₂ (· - ·) h₁ h₂
        simp only [add_sub_add_left_eq_sub, ← sub_smul] at h₄
        exact h₄
      exact hu (smul_right_injective T (sub_ne_zero.mpr hne) h₃)
    have hc : (B \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      ((hB.finite.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc, self_mem_nhdsWithin] with l h₁ h₂ h₃
    exact (h₁ ⟨h₃ j hj, h₂⟩).elim

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M) {H : Subgroup G}
  (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) {T : Type}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  {K L : Subgroup G} {a : M}

/-- **The isotropy groups of a commutative group.** A locally smooth action of a compact commutative
Lie group on a compact space has only finitely many isotropy groups. -/
theorem finite_isotropy_of_commGroup {A : Type*} [CommGroup A] [TopologicalSpace A]
    [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) [MulAction A M]
    [ContinuousSMul A M] (hM : IsLocallySmooth A M) (H : Subgroup A) :
    (stabilizer A '' (fixedSubMulAction H M : Set M)).Finite := by
  refine Finite.of_finite_image ((hM.finite_image_orbitTypeOf hA isCompact_univ).subset ?_)
    orbitType_mk_injective_of_commGroup.injOn
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact ⟨x, trivial, rfl⟩

include hf

omit [CompactSpace G] [CompactSpace M] in
/-- **The isotropy groups near a point of `M^H`** are contained in the isotropy group of the point,
if there are only finitely many isotropy groups of points of `M^H`. -/
theorem eventually_stabilizer_le (z : M) :
    ∀ᶠ y in 𝓝 z, y ∈ fixedSubMulAction H M → stabilizer G y ≤ stabilizer G z := by
  have h := (eventually_all_finite hf).mpr fun J _ => by
    change ∀ᶠ y in 𝓝 z, J = stabilizer G y → J ≤ stabilizer G z
    by_cases hz : J ≤ stabilizer G z
    · exact Eventually.of_forall fun _ _ => hz
    · have hc : IsClosed (fixedSubMulAction J M : Set M) := isClosed_fixedSet J
      filter_upwards [hc.isOpen_compl.mem_nhds fun h => hz fun g hg => h g hg] with y hy hJ
      exact (hy fun g hg => hJ.le hg).elim
  filter_upwards [h] with y hy hyH
  exact hy _ ⟨y, hyH, rfl⟩ rfl

include hG hM in
omit [CompactSpace M] in
/-- **Vectors with a given isotropy group.** Let `K ⊇ H` be an isotropy group with connected fixed
set `M^K`, and let `K ⊆ L`. Each linear chart for `L` contains a point with the isotropy group
`K`. -/
theorem exists_chart_isotropy_eq (hHK : H ≤ K)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {x : M} (hx : stabilizer G x = K)
    (τ : LinearTube M T L a) (hKL : K ≤ L) : ∃ u : T, stabilizer G (τ.e u) = K := by
  have := hG.isTopologicalGroup
  have : PreconnectedSpace (fixedSubMulAction K M) := isPreconnected_iff_preconnectedSpace.mp hK
  let S : Set (fixedSubMulAction K M) := {y | stabilizer G (y : M) = K}
  have hle (y : fixedSubMulAction K M) : K ≤ stabilizer G (y : M) := fun k hk => y.2 k hk
  have hKH {y : M} (hy : y ∈ fixedSubMulAction K M) : y ∈ fixedSubMulAction H M :=
    fun h hh => hy h (hHK hh)
  -- the points with isotropy group `K` near a point
  have hnear {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R] {N : Subgroup G}
      {y : fixedSubMulAction K M} (χ : LinearTube M R N y) (hy : y ∈ closure S) :
      ∃ u : R, stabilizer G (χ.e u) = K := by
    have h₁ : ((↑) : fixedSubMulAction K M → M) ⁻¹' range χ.e ∈ 𝓝 y :=
      (χ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val).mem_nhds
        ⟨0, χ.apply_zero⟩
    obtain ⟨z, ⟨u, hu⟩, hz⟩ := mem_closure_iff_nhds.mp hy _ h₁
    exact ⟨u, by rw [hu]; exact hz⟩
  have ho : IsOpen (closure S) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨R, _, _, _, ⟨χ⟩⟩ := exists_linearTube_of_mem hG hM (K := stabilizer G (y : M))
      (TauCeti.isClosed_stabilizer (x := (y : M)) (continuous_id.smul continuous_const))
      (x := (y : M)) fun k hk => hk
    obtain ⟨u, hu⟩ := hnear χ hy
    obtain ⟨O, hOs, hO, hyO⟩ := mem_nhds_iff.mp (eventually_stabilizer_le hf (y : M))
    let P : Set R := χ.e ⁻¹' O
    have hP : IsOpen P := hO.preimage χ.e.continuous
    have h₀ : (0 : R) ∈ P := by
      change χ.e 0 ∈ O
      rwa [χ.apply_zero]
    have h₁ : ((↑) : fixedSubMulAction K M → M) ⁻¹' (χ.e '' P) ∈ 𝓝 y :=
      ((χ.isOpenEmbedding.isOpenMap P hP).preimage continuous_subtype_val).mem_nhds
        ⟨0, h₀, χ.apply_zero⟩
    refine mem_of_superset h₁ ?_
    rintro z ⟨t, htP, ht⟩
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨U', hU', hUU⟩ := mem_nhds_subtype _ _ _ |>.mp hU
    have h₂ : χ.e ⁻¹' U' ∩ P ∈ 𝓝 t := inter_mem
      (χ.e.continuous.continuousAt.preimage_mem_nhds (by rwa [ht])) (hP.mem_nhds htP)
    have h₃ : ∀ᶠ l : ℝ in 𝓝[≠] 0, t + l • u ∈ χ.e ⁻¹' U' ∩ P := by
      refine mem_nhdsWithin_of_mem_nhds ?_
      refine (by fun_prop : Continuous fun l : ℝ => t + l • u).continuousAt.preimage_mem_nhds ?_
      rwa [zero_smul, add_zero]
    obtain ⟨l, hl, hl'⟩ := ((eventually_fixes_of_finite (fun j => χ.rep j)
      hf (fun N => {j | (j : G) ∈ N}) t u).and h₃).exists
    -- the new point is fixed by `K`
    have hfix {t : R} (k : K) (h : (k : G) • χ.e t = χ.e t) :
        χ.rep ⟨k, hle y k.2⟩ t = t := χ.isOpenEmbedding.injective (by rw [χ.apply_smul]; exact h)
    have hv : χ.e (t + l • u) ∈ fixedSubMulAction K M := fun k hk => by
      rw [← χ.apply_smul ⟨k, hle y hk⟩, map_add, map_smul,
        hfix ⟨k, hk⟩ (by rw [ht]; exact z.2 k hk),
        hfix ⟨k, hk⟩ (hu.symm ▸ hk : k ∈ stabilizer G (χ.e u))]
    have h₄ : stabilizer G (χ.e (t + l • u)) ≤ stabilizer G (y : M) := hOs hl'.2 (hKH hv)
    have h₅ : stabilizer G (χ.e (t + l • u)) = K := by
      refine le_antisymm (fun g hg => ?_) fun k hk => hv k hk
      rw [← hu, mem_stabilizer_iff, ← χ.apply_smul ⟨g, h₄ hg⟩]
      refine congrArg χ.e (hl _ ⟨_, hKH hv, rfl⟩ (fun j hj => ?_) ⟨g, h₄ hg⟩ hg)
      exact χ.isOpenEmbedding.injective (by rw [χ.apply_smul]; exact hj)
    exact ⟨⟨χ.e (t + l • u), hv⟩, hUU hl'.1, h₅⟩
  have hu : closure S = univ := IsClopen.eq_univ ⟨isClosed_closure, ho⟩
    ⟨⟨x, fun k hk => (hx.symm ▸ hk : k ∈ stabilizer G x)⟩, subset_closure hx⟩
  exact hnear (y := ⟨a, fun k hk => τ.center_mem k (hKL hk)⟩) τ (hu.ge (mem_univ _))

omit [CompactSpace G] [CompactSpace M] in
/-- **Intersections of isotropy groups.** Let `u` be a vector of a linear chart for `L` with
isotropy group `K ⊇ H`. For each vector `t` which is fixed by `H` there is a vector of the chart
whose isotropy group consists of the elements of `K` which fix `t`. -/
theorem exists_chart_isotropy_inter (hHK : H ≤ K) (hKL : K ≤ L) (τ : LinearTube M T L a) {u : T}
    (hu : stabilizer G (τ.e u) = K) {t : T} (ht : t ∈ τ.fixAt H 1) :
    ∃ v, ∀ g, g ∈ stabilizer G (τ.e v) ↔ g ∈ K ∧ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t := by
  have hK (g : G) (hg : g ∈ K) : τ.rep ⟨g, hKL hg⟩ u = u :=
    τ.isOpenEmbedding.injective (by
      rw [τ.apply_smul]
      exact (hu.symm ▸ hg : g ∈ stabilizer G (τ.e u)))
  have h₁ : ∀ᶠ l : ℝ in 𝓝[≠] 0, τ.e (u + l • t) ∈ fixedSubMulAction H M →
      stabilizer G (τ.e (u + l • t)) ≤ stabilizer G (τ.e u) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Tendsto (fun l : ℝ => τ.e (u + l • t)) (𝓝 0) (𝓝 (τ.e u)) := by
      have h : Continuous fun l : ℝ => τ.e (u + l • t) := by fun_prop
      have h₂ := h.tendsto 0
      rwa [zero_smul, add_zero] at h₂
    exact hc.eventually (eventually_stabilizer_le hf (τ.e u))
  obtain ⟨l, hl, hl₀⟩ := (h₁.and self_mem_nhdsWithin).exists
  have hmem {g : G} (hg : g ∈ L) :
      g ∈ stabilizer G (τ.e (u + l • t)) ↔ τ.rep ⟨g, hg⟩ (u + l • t) = u + l • t := by
    rw [mem_stabilizer_iff, ← τ.apply_smul ⟨g, hg⟩, τ.isOpenEmbedding.injective.eq_iff]
  have hle := hl fun h hh => (hmem (hKL (hHK hh))).mpr (by
    rw [map_add, map_smul, hK h (hHK hh), ht ⟨h, hKL (hHK hh)⟩ (by
      change (1 : G) * h * 1⁻¹ ∈ H
      simpa using hh)])
  rw [hu] at hle
  refine ⟨u + l • t, fun g => ⟨fun hg => ⟨hle hg, hKL (hle hg), ?_⟩, ?_⟩⟩
  · have h₂ := (hmem (hKL (hle hg))).mp hg
    rw [map_add, map_smul, hK g (hle hg)] at h₂
    exact smul_right_injective T hl₀ (add_left_cancel h₂)
  · rintro ⟨hgK, hgL, h₂⟩
    rw [hmem hgL, map_add, map_smul, hK g hgK, h₂]

end TopComb.OrbitDegreeCompact
