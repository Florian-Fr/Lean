module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinSaturation
public import TopComb.EquivariantHomotopy.FamilyHomology.WeylModels

/-!
# Maps from the join `J = G/H * G/H * ⋯` for adjacent families

Let `H` be a closed subgroup of the compact Lie group `G` and `J = G/H * G/H * ⋯`. Let `𝔉₁` be a
set of subgroups which contains every closed subgroup of a conjugate of `H`.

* `isFamilyNumerable_milnorJoin_quotient`: `J` is `𝔉₁`-numerable;
* `isFamilyNumerable_compl_fixedSaturation`: if the elements of `𝔉₁` are elements of `𝔉₂` or
  conjugate to `H`, then the complement of `G J^H` in `J` is `𝔉₂`-numerable;
* `exists_map_milnorJoin_quotient`: under the same assumption every `G`-map `ι : G ×_N EW → Y` to
  a `G`-space `Y` which is `K`-contractible for all `K ∈ 𝔉₂` gives a `G`-map `J → Y` which on
  `EW = J^H` is the composition of `ι` with a `W`-map `EW → EW`.

This is used for the model (II.7.2) of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
and for (II.7.8), Exercise 3.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

/-- For a closed subgroup `H` of the compact Lie group `G` the join `G/H * G/H * ⋯` is
metrizable. -/
theorem metrizableSpace_milnorJoin_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) : TopologicalSpace.MetrizableSpace (MilnorJoin (G ⧸ H)) := by
  have := hH
  obtain ⟨k, ρ, e, N, r, -, he, -⟩ :=
    isOrthogonalNeighborhoodRetract_of_isPretransitive (Y := G ⧸ H) hG
  have : TopologicalSpace.MetrizableSpace (G ⧸ H) := he.metrizableSpace
  exact MilnorJoin.metrizableSpace (G ⧸ H)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The isotropy group of a point of `G/H * G/H * ⋯` is contained in a conjugate of `H`. -/
theorem exists_stabilizer_milnorJoin_le (m : MilnorJoin (G ⧸ H)) :
    ∃ g : G, stabilizer G m ≤ conjPreimage g H := by
  obtain ⟨n, hn⟩ : ∃ n, 0 < m.weight n := by
    by_contra! h
    have h0 : m.weight = fun _ => 0 := funext fun n => le_antisymm (h n) (m.nonneg n)
    have h1 := m.sum
    rw [h0] at h1
    exact zero_ne_one (hasSum_zero.unique h1)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (m.label n hn)
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have h2 (y : MilnorJoin (G ⧸ H)) (hy : y = m) (hy' : 0 < y.weight n) :
      y.label n hy' = m.label n hn := by
    subst hy
    rfl
  have h3 : a • m.label n hn = m.label n hn := h2 _ ha hn
  rw [← hg] at h3
  have h4 : ((a * g : G) : G ⧸ H) = (g : G ⧸ H) := h3
  simpa [mem_conjPreimage, mul_assoc] using QuotientGroup.eq.1 h4.symm

/-- The join `J = G/H * G/H * ⋯` is `𝔉₁`-numerable if `𝔉₁` contains the closed subgroups of the
conjugates of `H`. -/
theorem isFamilyNumerable_milnorJoin_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {𝔉₁ : Set (Subgroup G)}
    (hsub : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ g, K ≤ conjPreimage g H → K ∈ 𝔉₁) :
    IsFamilyNumerable 𝔉₁ (MilnorJoin (G ⧸ H)) := by
  have := hH
  have := metrizableSpace_milnorJoin_quotient hG hH
  refine isFamilyNumerable_of_paracompactSpace hG fun m => ?_
  obtain ⟨g, hg⟩ := exists_stabilizer_milnorJoin_le m
  exact hsub _ (isClosed_singleton.preimage (continuous_id.smul continuous_const)) g hg

/-- Let `𝔉₁` contain the closed subgroups of the conjugates of `H`, and let every element of `𝔉₁`
which is not conjugate to `H` belong to `𝔉₂`. Then the complement of `G J^H` in the join
`J = G/H * G/H * ⋯` is `𝔉₂`-numerable. -/
theorem isFamilyNumerable_compl_fixedSaturation
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    {𝔉₁ 𝔉₂ : Set (Subgroup G)}
    (hsub : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ g, K ≤ conjPreimage g H → K ∈ 𝔉₁)
    (hadj : ∀ K ∈ 𝔉₁, K ∈ 𝔉₂ ∨ ∃ g, K = conjPreimage g H) :
    IsFamilyNumerable 𝔉₂ (complSub (fixedSaturation H (MilnorJoin (G ⧸ H)))) := by
  have := hH
  have := metrizableSpace_milnorJoin_quotient hG hH
  have : TopologicalSpace.MetrizableSpace
      (complSub (fixedSaturation H (MilnorJoin (G ⧸ H)))) := IsEmbedding.subtypeVal.metrizableSpace
  refine isFamilyNumerable_of_paracompactSpace hG fun m => ?_
  have h1 : stabilizer G m = stabilizer G (m : MilnorJoin (G ⧸ H)) := by
    ext a
    exact Subtype.ext_iff
  obtain ⟨g, hg⟩ := exists_stabilizer_milnorJoin_le (m : MilnorJoin (G ⧸ H))
  have h2 : IsClosed (stabilizer G (m : MilnorJoin (G ⧸ H)) : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  rw [h1]
  refine (hadj _ (hsub _ h2 g hg)).resolve_right ?_
  rintro ⟨a, ha⟩
  refine m.2 ⟨a, fun h => ?_⟩
  have h3 : a⁻¹ * h * a ∈ stabilizer G (m : MilnorJoin (G ⧸ H)) := by
    rw [ha, mem_conjPreimage]
    simp [mul_assoc]
  change (h : G) • a • (m : MilnorJoin (G ⧸ H)) = a • (m : MilnorJoin (G ⧸ H))
  have h4 : (a⁻¹ * h * a) • (m : MilnorJoin (G ⧸ H)) = m := h3
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h4
  exact h4

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- Let `𝔉₁` contain the closed subgroups of the conjugates of `H`, and let every element of `𝔉₁`
which is not conjugate to `H` belong to `𝔉₂`. Let `Y` be a `G`-space which is `K`-contractible for
all `K ∈ 𝔉₂`, and `ι : G ×_N EW → Y` a `G`-map. Then there are a `G`-map `q` from the join
`J = G/H * G/H * ⋯` to `Y` and a `W`-map `φ : EW → EW` such that `q(m) = ι[e, φ(m)]` on
`EW = J^H`. -/
theorem exists_map_milnorJoin_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {𝔉₁ 𝔉₂ : Set (Subgroup G)}
    (hsub : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ g, K ≤ conjPreimage g H → K ∈ 𝔉₁)
    (hadj : ∀ K ∈ 𝔉₁, K ∈ 𝔉₂ ∨ ∃ g, K = conjPreimage g H) {B Y : Type u} [TopologicalSpace B]
    [MulAction G B] (hB : IsFamilyClassifying 𝔉₂ B) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (hY : ∀ K ∈ 𝔉₂, SubgroupContractible K Y)
    (ι : EquivariantMap G (TwistedProduct 𝒩 (MilnorJoin (NormalizerQuotient H))) Y) :
    ∃ (q : EquivariantMap G (MilnorJoin (G ⧸ H)) Y)
      (φ : EquivariantMap (NormalizerQuotient H) (MilnorJoin (NormalizerQuotient H))
        (MilnorJoin (NormalizerQuotient H))),
      ∀ m, q (weylJoinIncl m) = ι (TwistedProduct.mk 1 (φ m)) := by
  have := hH
  have := metrizableSpace_milnorJoin_quotient hG hH
  let m₀ : MilnorJoin (NormalizerQuotient H) :=
    { weight := fun n => if n = 0 then 1 else 0
      nonneg := fun n => by split_ifs <;> norm_num
      finite := (Set.finite_singleton 0).subset fun n hn => by_contra fun h => hn (ite_eq_right h)
      sum := hasSum_ite_eq 0 1
      label := fun _ _ => 1 }
  have : Nonempty Y := ⟨ι (TwistedProduct.mk 1 m₀)⟩
  obtain ⟨Φ⟩ := exists_parametricContraction hY hB.isFamilyNumerable
  obtain ⟨Ω, ω, φ, hΩ, hT, hω⟩ := exists_map_near_fixedSaturation hG hH
  obtain ⟨β⟩ := hB.nonempty_map (isFamilyNumerable_compl_fixedSaturation hG hH hsub hadj)
  obtain ⟨u, hu, -, hu1, hu0⟩ := exists_invariant_urysohn
    (A := (fixedSaturation H (MilnorJoin (G ⧸ H)) : Set (MilnorJoin (G ⧸ H))))
      isClosed_fixedSaturation (fun g _ hx => (fixedSaturation H _).smul_mem g hx) hΩ hT
  have h1 (z : MilnorJoin (G ⧸ H)) (hz : u z < 1) :
      z ∈ complSub (fixedSaturation H (MilnorJoin (G ⧸ H))) := fun h => hz.ne (hu1 z h)
  have h0 (z : MilnorJoin (G ⧸ H)) (hz : 0 < u z) : z ∈ Ω := by
    by_contra h
    exact hz.ne' (hu0 z h)
  obtain ⟨q, hq⟩ := Φ.exists_extension u hu (fun z hz => β ⟨z, h1 z hz⟩)
    (β.continuous.comp (continuous_subtype_val.subtype_mk _))
    (fun g z _ _ => β.map_smul g ⟨z, _⟩) (fun z hz => ι (ω ⟨z, h0 z hz⟩))
    (ι.continuous.comp (ω.continuous.comp (continuous_subtype_val.subtype_mk _)))
    (fun g z _ h' => (congrArg ι (ω.map_smul g ⟨z, h0 z h'⟩)).trans (ι.map_smul g _))
  refine ⟨q, φ, fun m => ?_⟩
  have hm : weylJoinIncl m ∈ fixedSaturation H (MilnorJoin (G ⧸ H)) :=
    ⟨1, by rw [one_smul]; exact weylJoinIncl_mem_fixedPoints m⟩
  rw [hq _ (hu1 _ hm), hω]

end TopComb
