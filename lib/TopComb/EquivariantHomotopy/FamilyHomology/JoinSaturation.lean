module

public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.TwistedJoinMetric

/-!
# A neighbourhood of `G J^H` in the join `J = G/H * G/H * ⋯`

Let `H` be a closed subgroup of the compact Lie group `G`, `N` its normalizer and `W = N/H`. In
Milnor's join `J` of countably many copies of `G/H` the points fixed by `H` form the join `EW` of
copies of `W`.

* `exists_common_value_map`: if `P` is a `G`-neighbourhood retract in an orthogonal representation
  and `π : L → P` a `G`-map, there is a `G`-map to `P`, defined on an open neighbourhood of the
  points of `L * L * ⋯` all of whose labels have the same image under `π`, with this common image as
  value;
* `exists_weylJoinIncl_eq`: the points of `J` fixed by `H` are those of `EW`;
* `exists_map_near_fixedSaturation`: there is a `G`-map from an open invariant neighbourhood of
  `G J^H` to `G ×_N EW` whose restriction to `EW = J^H` is a `W`-map `EW → EW`. Its construction
  uses the `N`-map to `N/H` near `N/H` in `G/H` of `exists_coset_neighborhood`.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (II.7.2) and (II.7.8),
Exercise 3.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

section Partition

variable {L : Type*} [TopologicalSpace L]

/-- The locally finite partition of unity on Milnor's join associated with the weights. -/
def joinPartition : PartitionOfUnity ℕ (MilnorJoin L) :=
  doldPartition milnorWeight_nonneg hasSum_milnorWeight

theorem half_doldSup_lt_of_joinPartition {n : ℕ} {m : MilnorJoin L} (h : joinPartition n m ≠ 0) :
    doldSup milnorWeight m / 2 < m.weight n := by
  by_contra h'
  have h0 : doldAux milnorWeight n m = 0 := max_eq_left (sub_nonpos.2 (not_lt.1 h'))
  exact h (by rw [joinPartition, doldPartition_apply, h0, zero_div])

theorem weight_pos_of_joinPartition {n : ℕ} {m : MilnorJoin L} (h : joinPartition n m ≠ 0) :
    0 < m.weight n :=
  (half_pos (doldSup_pos milnorWeight_nonneg hasSum_milnorWeight m)).trans
    (half_doldSup_lt_of_joinPartition h)

theorem weight_pos_of_mem_tsupport {n : ℕ} {m : MilnorJoin L}
    (h : m ∈ tsupport (joinPartition (L := L) n)) : 0 < m.weight n := by
  refine (m.nonneg n).lt_of_ne fun h0 => ?_
  have hpos := doldSup_pos milnorWeight_nonneg hasSum_milnorWeight m
  have ho : IsOpen {m' : MilnorJoin L | milnorWeight n m' < doldSup milnorWeight m' / 2} :=
    isOpen_lt (milnorWeight n).continuous
      ((continuous_doldSup milnorWeight_nonneg hasSum_milnorWeight).div_const 2)
  obtain ⟨m', h1, h2⟩ := mem_closure_iff.1 h _ ho (show milnorWeight n m < _ from
    (show milnorWeight n m = 0 from h0.symm) ▸ half_pos hpos)
  exact absurd (half_doldSup_lt_of_joinPartition h2) (not_lt.2 (le_of_lt h1))

theorem joinPartition_smul {G : Type*} [Group G] [MulAction G L] (n : ℕ) (g : G)
    (m : MilnorJoin L) : joinPartition n (g • m) = joinPartition n m :=
  doldPartition_apply_eq milnorWeight_nonneg hasSum_milnorWeight (fun _ => rfl) n

end Partition

section CommonValue

variable {G : Type*} [Group G] [TopologicalSpace G] {L P : Type*} [TopologicalSpace L]
  [MulAction G L] [TopologicalSpace P] [MulAction G P]

/-- **The common value of the labels.** Let `P` be a `G`-neighbourhood retract in an orthogonal
representation and `π : L → P` a `G`-map. There are an open invariant subset `Ω` of
`J = L * L * ⋯` and a `G`-map `τ : Ω → P` such that `Ω` contains every point `m` whose labels all
have the same image `p` under `π`, and `τ(m) = p` for these points. -/
theorem exists_common_value_map (hP : IsOrthogonalNeighborhoodRetract G P)
    (π : EquivariantMap G L P) :
    ∃ (Ω : SubMulAction G (MilnorJoin L)) (τ : EquivariantMap G Ω P),
      IsOpen (Ω : Set (MilnorJoin L)) ∧ ∀ (m : MilnorJoin L) (p : P),
        (∀ n h, π (m.label n h) = p) → ∃ h : m ∈ Ω, τ ⟨m, h⟩ = p := by
  classical
  obtain ⟨k, ρ, e, N, r, -, he, heq, hN, heN, hNinv, hr, hre, hreq⟩ := hP
  let c (n : ℕ) (m : MilnorJoin L) : EuclideanSpace ℝ (Fin k) :=
    if h : 0 < m.weight n then e (π (m.label n h)) else 0
  have hc {n : ℕ} {m : MilnorJoin L} (h : 0 < m.weight n) : c n m = e (π (m.label n h)) :=
    dite_eq_left h
  let s (m : MilnorJoin L) : EuclideanSpace ℝ (Fin k) := ∑ᶠ n, joinPartition n m • c n m
  have hs : Continuous s := by
    refine joinPartition.continuous_finsum_smul fun n m hm => ?_
    have hm := weight_pos_of_mem_tsupport hm
    have hO : IsOpen {m : MilnorJoin L | 0 < m.weight n} :=
      isOpen_lt continuous_const (MilnorJoin.continuous_weight n)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨m, hm⟩)).1 ?_
    exact (he.continuous.comp (π.continuous.comp
      (MilnorJoin.continuous_label n))).continuousAt.congr
        (Filter.Eventually.of_forall fun x => (hc x.2).symm)
  have hcG (n : ℕ) (g : G) (m : MilnorJoin L) : c n (g • m) = orthogonalOp ρ g (c n m) := by
    by_cases h : 0 < m.weight n
    · rw [hc h, hc (m := g • m) h, ← heq, ← π.map_smul]
      rfl
    · rw [show c n m = 0 from dite_eq_right h, show c n (g • m) = 0 from dite_eq_right h, map_zero]
  have hsG (g : G) (m : MilnorJoin L) : s (g • m) = orthogonalOp ρ g (s m) := by
    have hfin : (support fun n => joinPartition n m • c n m).Finite :=
      (joinPartition.locallyFinite.point_finite m).subset fun n hn => by
        intro h
        exact hn (show joinPartition n m • c n m = 0 by rw [h, zero_smul])
    change ∑ᶠ n, joinPartition n (g • m) • c n (g • m) = orthogonalOp ρ g (∑ᶠ n, _)
    rw [map_finsum _ hfin]
    refine finsum_congr fun n => ?_
    rw [joinPartition_smul, hcG, map_smul]
  refine ⟨⟨s ⁻¹' N, fun g m hm => ?_⟩, ⟨⟨fun m => r (s m), ?_⟩, fun g m => ?_⟩, hN.preimage hs,
    fun m p hm => ?_⟩
  · change s (g • m) ∈ N
    rw [hsG]
    exact hNinv g _ hm
  · exact hr.comp_continuous (hs.comp continuous_subtype_val) fun m => m.2
  · change r (s (g • (m : MilnorJoin L))) = g • r (s m)
    rw [hsG]
    exact hreq g _ m.2
  · have h1 : s m = e p := by
      have h2 (n : ℕ) : joinPartition n m • c n m = joinPartition n m • e p := by
        by_cases h : joinPartition n m = 0
        · rw [h, zero_smul, zero_smul]
        · rw [hc (weight_pos_of_joinPartition h), hm]
      change ∑ᶠ n, joinPartition n m • c n m = _
      rw [finsum_congr h2, ← finsum_smul' ?_, joinPartition.sum_eq_one (mem_univ m), one_smul]
      exact joinPartition.locallyFinite.point_finite m
    have h2 : s m ∈ N := h1 ▸ heN ⟨p, rfl⟩
    exact ⟨h2, show r (s m) = p by rw [h1, hre]⟩

end CommonValue

section Homogeneous

variable {G : Type*} [Group G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The inclusion of the join `EW = W * W * ⋯`, `W = N/H`, in `G/H * G/H * ⋯`. -/
def weylJoinIncl (m : MilnorJoin (NormalizerQuotient H)) : MilnorJoin (G ⧸ H) :=
  { weight := m.weight
    nonneg := m.nonneg
    finite := m.finite
    sum := m.sum
    label := fun n h => normalizerQuotientToCoset (m.label n h) }

theorem weylJoinIncl_smul (n : 𝒩) (m : MilnorJoin (NormalizerQuotient H)) :
    weylJoinIncl ((n : NormalizerQuotient H) • m) = (n : G) • weylJoinIncl m :=
  MilnorJoin.ext (fun _ => rfl) fun _ _ _ => normalizerQuotientToCoset_mk_mul n _

theorem weylJoinIncl_mem_fixedPoints (m : MilnorJoin (NormalizerQuotient H)) :
    weylJoinIncl m ∈ MulAction.fixedPoints H (MilnorJoin (G ⧸ H)) := fun a => by
  have ha : (a : G) ∈ 𝒩 := Subgroup.le_normalizer a.2
  have h1 : (((⟨a, ha⟩ : 𝒩) : NormalizerQuotient H)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 a.2)
  have h2 := weylJoinIncl_smul (⟨a, ha⟩ : 𝒩) m
  rw [h1, one_smul] at h2
  exact h2.symm

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem continuous_normalizerQuotientToCoset :
    Continuous (normalizerQuotientToCoset (H := H)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).congr fun n =>
      (normalizerQuotientToCoset_mk n).symm)

omit [IsTopologicalGroup G] in
theorem continuous_weylJoinIncl : Continuous (weylJoinIncl (H := H)) :=
  MilnorJoin.continuous (fun n => MilnorJoin.continuous_weight n)
    fun n => continuous_normalizerQuotientToCoset.comp (MilnorJoin.continuous_label n)

variable [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- If the coset `g H` is fixed by `H`, then `g` normalizes `H`. -/
theorem mem_normalizer_of_coset_mem_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {g : G} (hg : (g : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H)) :
    g ∈ 𝒩 := by
  have h1 : H ≤ conjPreimage g⁻¹ H := fun h hh => by
    have h2 : ((h * g : G) : G ⧸ H) = (g : G ⧸ H) := hg ⟨h, hh⟩
    have h3 := QuotientGroup.eq.1 h2.symm
    simpa [mem_conjPreimage, mul_assoc] using h3
  exact mem_normalizer_of_le_conjPreimage hG hH h1

omit [IsTopologicalGroup G] in
/-- The points of `G/H * G/H * ⋯` fixed by `H` are the points of `EW`. -/
theorem exists_weylJoinIncl_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {z : MilnorJoin (G ⧸ H)}
    (hz : z ∈ MulAction.fixedPoints H (MilnorJoin (G ⧸ H))) : ∃ m, weylJoinIncl m = z := by
  have key (n : ℕ) (h : 0 < z.weight n) :
      ∃ w : NormalizerQuotient H, normalizerQuotientToCoset w = z.label n h := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (z.label n h)
    have h1 : (g : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H) := fun a => by
      have h2 (y : MilnorJoin (G ⧸ H)) (hy : y = z) (hy' : 0 < y.weight n) :
          y.label n hy' = z.label n h := by
        subst hy
        rfl
      have h3 : (a : G) • z.label n h = z.label n h := h2 _ (hz a) h
      rw [← hg] at h3
      exact h3
    exact ⟨((⟨g, mem_normalizer_of_coset_mem_fixedPoints hG hH h1⟩ : 𝒩) : NormalizerQuotient H),
      (normalizerQuotientToCoset_mk _).trans hg⟩
  choose w hw using key
  exact ⟨{ weight := z.weight
           nonneg := z.nonneg
           finite := z.finite
           sum := z.sum
           label := w }, MilnorJoin.ext (fun _ => rfl) fun n h _ => hw n h⟩

/-- **A `G`-map to `G ×_N EW` near `G J^H`.** There are an open invariant neighbourhood `Ω` of
`G J^H` in `J = G/H * G/H * ⋯` and a `G`-map `ω : Ω → G ×_N EW` such that `ω(m) = [e, φ(m)]` on
`EW = J^H` for a `W`-map `φ : EW → EW`. -/
theorem exists_map_near_fixedSaturation (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    ∃ (Ω : SubMulAction G (MilnorJoin (G ⧸ H)))
      (ω : EquivariantMap G Ω (TwistedProduct 𝒩 (MilnorJoin (NormalizerQuotient H))))
      (φ : EquivariantMap (NormalizerQuotient H) (MilnorJoin (NormalizerQuotient H))
        (MilnorJoin (NormalizerQuotient H))), IsOpen (Ω : Set (MilnorJoin (G ⧸ H))) ∧
        fixedSaturation H (MilnorJoin (G ⧸ H)) ≤ Ω ∧
          ∀ m (h : weylJoinIncl m ∈ Ω), ω ⟨weylJoinIncl m, h⟩ = TwistedProduct.mk 1 (φ m) := by
  classical
  have hN : IsClosed (𝒩 : Set G) := isClosed_normalizer hH
  have : IsClosed (𝒩 : Set G) := hN
  let π : EquivariantMap G (G ⧸ H) (G ⧸ 𝒩) :=
    ⟨⟨Subgroup.quotientMapOfLE Subgroup.le_normalizer,
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk⟩,
      fun g x => by
        induction x using QuotientGroup.induction_on with
        | H g' => rfl⟩
  obtain ⟨Ω₀, τ, hΩ₀, hτ⟩ := exists_common_value_map
    (isOrthogonalNeighborhoodRetract_of_isPretransitive (Y := G ⧸ 𝒩) hG) π
  obtain ⟨U, ρ, hU, hUN⟩ := exists_coset_neighborhood hG hH
  let Λ : ℕ → MilnorJoin (G ⧸ H) → ℝ := fun n => joinPartition n
  -- the pairs `(g, m)` such that a label of `m` with large weight is not in `g U`
  let C (n : ℕ) : Set (G × Ω₀) := {q | (q.2 : MilnorJoin (G ⧸ H)) ∈ tsupport (Λ n) ∧
    ∀ h : 0 < (q.2 : MilnorJoin (G ⧸ H)).weight n, q.1⁻¹ • q.2.1.label n h ∉ U}
  have hC (n : ℕ) : IsClosed (C n) := by
    have hw : Continuous fun q : G × Ω₀ => q.2.1.weight n :=
      (MilnorJoin.continuous_weight n).comp (continuous_subtype_val.comp continuous_snd)
    have hO : IsOpen {q : G × Ω₀ | 0 < q.2.1.weight n} := isOpen_lt continuous_const hw
    have hl : Continuous fun q : {q : G × Ω₀ // 0 < q.2.1.weight n} =>
        q.1.1⁻¹ • q.1.2.1.label n q.2 :=
      (continuous_fst.comp continuous_subtype_val).inv.smul ((MilnorJoin.continuous_label n).comp
        (f := fun q : {q : G × Ω₀ // 0 < q.2.1.weight n} => (⟨q.1.2.1, q.2⟩ :
          {m : MilnorJoin (G ⧸ H) // 0 < m.weight n})) (by fun_prop))
    have h1 := hO.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hl)
    have h2 : IsClosed {q : G × Ω₀ | (q.2 : MilnorJoin (G ⧸ H)) ∈ tsupport (Λ n)} :=
      (isClosed_tsupport _).preimage (continuous_subtype_val.comp continuous_snd)
    convert h2.inter h1.isClosed_compl using 1
    refine Set.ext fun q => and_congr_right fun _ => ⟨?_, fun hq h hU' => hq ⟨⟨q, h⟩, hU', rfl⟩⟩
    rintro hq ⟨q', h, rfl⟩
    exact hq q'.2 h
  have hCu : IsClosed (⋃ n, C n) := by
    refine LocallyFinite.isClosed_iUnion ?_ hC
    have h1 := (joinPartition (L := G ⧸ H)).locallyFinite.closure
    exact LocallyFinite.subset (h1.preimage_continuous
      (g := fun q : G × Ω₀ => (q.2 : MilnorJoin (G ⧸ H)))
        (continuous_subtype_val.comp continuous_snd)) fun n q hq => hq.1
  let Q : Set (G × Ω₀) := {q | ((q.1 : G) : G ⧸ 𝒩) = τ q.2}
  have hQ : IsClosed Q := isClosed_eq (QuotientGroup.continuous_mk.comp continuous_fst)
    (τ.continuous.comp continuous_snd)
  let Ω₁ : Set Ω₀ := (Prod.snd '' (Q ∩ ⋃ n, C n))ᶜ
  have hΩ₁ : IsOpen Ω₁ := (isClosedMap_snd_of_compactSpace _ (hQ.inter hCu)).isOpen_compl
  have hgood {g : G} {m : Ω₀} (hm : m ∈ Ω₁) (hg : (g : G ⧸ 𝒩) = τ m) {n : ℕ}
      (hn : 0 < Λ n m) (h : 0 < m.1.weight n) : g⁻¹ • m.1.label n h ∈ U := by
    by_contra hU'
    exact hm ⟨(g, m), ⟨hg, mem_iUnion.2 ⟨n, subset_tsupport _ hn.ne', fun _ => hU'⟩⟩, rfl⟩
  have hΩ₁G (a : G) {m : Ω₀} (hm : m ∈ Ω₁) : a • m ∈ Ω₁ := by
    rintro ⟨⟨g, m'⟩, ⟨hg, hn⟩, rfl⟩
    obtain ⟨n, hn, hn'⟩ := mem_iUnion.1 hn
    refine hm ⟨(a⁻¹ * g, m), ⟨?_, mem_iUnion.2 ⟨n, ?_, fun h hU' => hn' h ?_⟩⟩, rfl⟩
    · change a⁻¹ • (g : G ⧸ 𝒩) = τ m
      rw [show (g : G ⧸ 𝒩) = τ (a • m) from hg, τ.map_smul, inv_smul_smul]
    · have h1 : tsupport (Λ n) = (fun m => a • m) ⁻¹' tsupport (Λ n) := by
        have h2 : Λ n = Λ n ∘ (Homeomorph.smul a) := funext fun m => (joinPartition_smul n a m).symm
        conv_lhs => rw [h2, tsupport_comp_eq_preimage]
        rfl
      change m.1 ∈ tsupport (Λ n)
      rw [h1]
      exact hn
    · change g⁻¹ • a • m.1.label n h ∈ U
      rwa [mul_inv_rev, inv_inv, mul_smul] at hU'
  -- the map on pairs
  have hΛw {n : ℕ} {m : MilnorJoin (G ⧸ H)} (h : 0 < Λ n m) : 0 < m.weight n :=
    weight_pos_of_joinPartition h.ne'
  let F (q : {q : G × Ω₀ // q ∈ Q ∧ q.2 ∈ Ω₁}) : MilnorJoin (NormalizerQuotient H) :=
    { weight := fun n => Λ n q.1.2
      nonneg := fun n => joinPartition.nonneg n _
      finite := joinPartition.locallyFinite.point_finite _
      sum := hasSum_partitionOfUnity joinPartition _
      label := fun n h => ρ ⟨q.1.1⁻¹ • q.1.2.1.label n (hΛw h), hgood q.2.2 q.2.1 h (hΛw h)⟩ }
  have hF : Continuous F := by
    refine MilnorJoin.continuous (fun n => (joinPartition n).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) fun n => ?_
    refine ρ.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).inv.smul
      ((MilnorJoin.continuous_label n).comp (f := fun q : {q : {q : G × Ω₀ // q ∈ Q ∧ q.2 ∈ Ω₁} //
        0 < Λ n q.1.2} => (⟨q.1.1.2.1, hΛw q.2⟩ : {m : MilnorJoin (G ⧸ H) // 0 < m.weight n}))
          (by fun_prop))
  -- independence of the representative
  have hFn (g g' : G) (m m' : Ω₀) (h : (g, m) ∈ Q ∧ m ∈ Ω₁) (h' : (g', m') ∈ Q ∧ m' ∈ Ω₁)
      (hm : m = m') : (TwistedProduct.mk g (F ⟨(g, m), h⟩) :
        TwistedProduct 𝒩 (MilnorJoin (NormalizerQuotient H))) =
          TwistedProduct.mk g' (F ⟨(g', m'), h'⟩) := by
    subst hm
    have h1 : (g : G ⧸ 𝒩) = g' := h.1.trans h'.1.symm
    let n : 𝒩 := ⟨g⁻¹ * g', QuotientGroup.eq.1 h1⟩
    have h2 : g' = g * n := by simp [n]
    have h3 : F ⟨(g, m), h⟩ = n • F ⟨(g', m), h'⟩ := MilnorJoin.ext (fun _ => rfl) fun k hk _ => by
      refine Eq.trans ?_ (ρ.map_smul n _)
      refine congrArg ρ (Subtype.ext (?_ : g⁻¹ • m.1.label k (hΛw hk) =
        (g⁻¹ * g') • g'⁻¹ • m.1.label k (hΛw hk)))
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
    rw [h3]
    exact (TwistedProduct.mk_mul_smul g n _).symm.trans
      (congrArg (fun a => TwistedProduct.mk a (F ⟨(g', m), h'⟩)) h2.symm)
  let Ω : SubMulAction G (MilnorJoin (G ⧸ H)) :=
    { carrier := (↑) '' Ω₁
      smul_mem' := fun a m => by
        rintro ⟨m, hm, rfl⟩
        exact ⟨a • m, hΩ₁G a hm, rfl⟩ }
  have hΩ (m : Ω) : ∃ h : m.1 ∈ Ω₀, (⟨m.1, h⟩ : Ω₀) ∈ Ω₁ := by
    obtain ⟨m', hm, h⟩ := m.2
    have h1 : m.1 ∈ Ω₀ := by
      rw [← h]
      exact m'.2
    refine ⟨h1, ?_⟩
    rwa [show (⟨m.1, h1⟩ : Ω₀) = m' from Subtype.ext h.symm]
  let i (m : Ω) : Ω₀ := ⟨m.1, (hΩ m).1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hi1 (m : Ω) : i m ∈ Ω₁ := (hΩ m).2
  have hrep (m : Ω) : ∃ g : G, (g : G ⧸ 𝒩) = τ (i m) := QuotientGroup.mk_surjective _
  choose γ hγ using hrep
  let ω (m : Ω) : TwistedProduct 𝒩 (MilnorJoin (NormalizerQuotient H)) :=
    TwistedProduct.mk (γ m) (F ⟨(γ m, i m), hγ m, hi1 m⟩)
  have hω (m : Ω) (g : G) (hg : (g : G ⧸ 𝒩) = τ (i m)) :
      ω m = TwistedProduct.mk g (F ⟨(g, i m), hg, hi1 m⟩) := hFn _ _ _ _ _ _ rfl
  have hωc : Continuous ω := by
    let Q' : Set (G × Ω) := {q | ((q.1 : G) : G ⧸ 𝒩) = τ (i q.2)}
    have hQ' : IsClosed Q' := isClosed_eq (QuotientGroup.continuous_mk.comp continuous_fst)
      (τ.continuous.comp (hi.comp continuous_snd))
    have hsurj : Surjective fun q : Q' => q.1.2 := fun m => ⟨⟨(γ m, m), hγ m⟩, rfl⟩
    have hcl : IsClosedMap fun q : Q' => q.1.2 :=
      isClosedMap_snd_of_compactSpace.comp hQ'.isClosedEmbedding_subtypeVal.isClosedMap
    have hquot : IsQuotientMap fun q : Q' => q.1.2 :=
      hcl.isQuotientMap (continuous_snd.comp continuous_subtype_val) hsurj
    refine hquot.continuous_iff.2 ?_
    refine Continuous.congr (f := fun q : Q' => TwistedProduct.mk' (q.1.1,
      F ⟨(q.1.1, i q.1.2), q.2, hi1 q.1.2⟩)) ?_ fun q => (hω q.1.2 q.1.1 q.2).symm
    exact TwistedProduct.continuous_mk'.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (hF.comp (((continuous_fst.comp continuous_subtype_val).prodMk
        (hi.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)))
  have hωG (a : G) (m : Ω) : ω (a • m) = a • ω m := by
    have h1 : ((a * γ m : G) : G ⧸ 𝒩) = τ (i (a • m)) := by
      change a • (γ m : G ⧸ 𝒩) = τ (a • i m)
      rw [hγ, τ.map_smul]
    rw [hω (a • m) (a * γ m) h1]
    refine Eq.trans ?_ (TwistedProduct.smul_mk a (γ m) _).symm
    refine congrArg (TwistedProduct.mk (a * γ m)) (MilnorJoin.ext
      (fun n => joinPartition_smul n a m.1) fun n h _ => congrArg ρ (Subtype.ext ?_))
    change (a * γ m)⁻¹ • a • _ = (γ m)⁻¹ • _
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  -- the points of `EW`
  have hπ (m : MilnorJoin (NormalizerQuotient H)) (n : ℕ) (h : 0 < m.weight n) :
      π ((weylJoinIncl m).label n h) = ((1 : G) : G ⧸ 𝒩) := by
    change π (normalizerQuotientToCoset (m.label n h)) = _
    induction m.label n h using QuotientGroup.induction_on with
    | H k =>
      rw [normalizerQuotientToCoset_mk]
      exact (QuotientGroup.eq.2 (by simp) : ((k : G) : G ⧸ 𝒩) = ((1 : G) : G ⧸ 𝒩))
  have hinU (m : MilnorJoin (NormalizerQuotient H)) (n : ℕ) (h : 0 < m.weight n) (k : 𝒩) :
      (k : G)⁻¹ • (weylJoinIncl m).label n h ∈ U := by
    change (k : G)⁻¹ • normalizerQuotientToCoset (m.label n h) ∈ U
    induction m.label n h using QuotientGroup.induction_on with
    | H l =>
      rw [normalizerQuotientToCoset_mk]
      exact hUN (k⁻¹ * l)
  have hW (m : MilnorJoin (NormalizerQuotient H)) : ∃ h : weylJoinIncl m ∈ Ω,
      τ (i ⟨weylJoinIncl m, h⟩) = ((1 : G) : G ⧸ 𝒩) := by
    obtain ⟨h1, h2⟩ := hτ (weylJoinIncl m) ((1 : G) : G ⧸ 𝒩) (hπ m)
    refine ⟨⟨⟨weylJoinIncl m, h1⟩, ?_, rfl⟩, h2⟩
    rintro ⟨⟨g, m'⟩, ⟨hg, hn⟩, rfl⟩
    obtain ⟨n, hn, hn'⟩ := mem_iUnion.1 hn
    have h3 : (g : G ⧸ 𝒩) = ((1 : G) : G ⧸ 𝒩) := hg.trans h2
    have h4 : g ∈ 𝒩 := by simpa using QuotientGroup.eq.1 h3
    have h5 := weight_pos_of_mem_tsupport hn
    exact hn' h5 (hinU m n h5 ⟨g, h4⟩)
  let φ : MilnorJoin (NormalizerQuotient H) → MilnorJoin (NormalizerQuotient H) := fun m =>
    F ⟨(1, i ⟨weylJoinIncl m, (hW m).1⟩), (hW m).2.symm, hi1 _⟩
  have hφ : Continuous φ := hF.comp ((continuous_const.prodMk
    (hi.comp (continuous_weylJoinIncl.subtype_mk _))).subtype_mk _)
  have hφG (w : NormalizerQuotient H) (m) : φ (w • m) = w • φ m := by
    induction w using QuotientGroup.induction_on with
    | H n =>
      have h1 := weylJoinIncl_smul n m
      refine MilnorJoin.ext (fun k => ?_) fun k h _ => ?_
      · change Λ k (weylJoinIncl ((n : NormalizerQuotient H) • m)) = Λ k (weylJoinIncl m)
        rw [h1]
        exact joinPartition_smul k (n : G) _
      · refine Eq.trans ?_ (ρ.map_smul n _)
        refine congrArg ρ (Subtype.ext ?_)
        change (1 : G)⁻¹ • normalizerQuotientToCoset ((n : NormalizerQuotient H) * m.label k _) =
          (n : G) • (1 : G)⁻¹ • normalizerQuotientToCoset (m.label k _)
        rw [normalizerQuotientToCoset_mk_mul, inv_one, one_smul, one_smul]
  refine ⟨Ω, ⟨⟨ω, hωc⟩, hωG⟩, ⟨⟨φ, hφ⟩, hφG⟩, hΩ₀.isOpenEmbedding_subtypeVal.isOpenMap _ hΩ₁,
    fun z hz => ?_, fun m h => hω ⟨weylJoinIncl m, h⟩ 1 (hW m).2.symm⟩
  obtain ⟨g, hg⟩ := hz
  obtain ⟨m, hm⟩ := exists_weylJoinIncl_eq hG hH hg
  have h1 := Ω.smul_mem g⁻¹ (hW m).1
  rwa [hm, inv_smul_smul] at h1

end Homogeneous

end TopComb
