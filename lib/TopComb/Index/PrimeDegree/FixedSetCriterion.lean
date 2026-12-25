module

public import TopComb.Index.PrimeDegree.NormalRepresentation
public import TopComb.Index.PrimeDegree.OrbitExtension

/-!
# Equivariant maps of degree prime to `p` from the fixed set of a maximal isotropy group

Let a finite `p`-group `G` act locally linearly on a closed connected oriented manifold `M`, let `V`
be an orthogonal representation with `dim M = dim S(V)`, and let `H` be a maximal isotropy group. If
there is an equivariant map from `M^H` to `S(V^H)` for the Weyl group of `H` whose degree is prime
to `p`, and if the representations of `H` on the normal space of `M^H` at one point and on the
orthogonal complement of `V^H` have components which are conjugate in pairs, there is an equivariant
map from `M` to `S(V)` of degree prime to `p`. This is the last step in the proof of Theorem 5.8 in
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 122).

* `TopComb.OrbitDegree.LinearTube.coveringDim_eq_iff`: the dimensions of the fixed sets and the
  dimensions in the linear charts;
* `TopComb.OrbitDegree.LinearTube.conjugateInPairs_iff_coveringDim`: components which are conjugate
  in pairs and the dimensions of the fixed sets of the subgroups;
* `TopComb.OrbitDegree.exists_not_dvd_deg_of_fixedMap`: the equivariant map;
* `TopComb.OrbitDegree.OrientedFixedSet`, `TopComb.OrbitDegree.OrientedFixedSet.exists_row`:
  orientations of the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H K : Subgroup G} {a : M}

section Dimension

variable [MetrizableSpace M] [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hM : IsLocallyLinear G M)

include hρ hM

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
/-- **The dimension of a fixed set.** If `M^K` is connected, it has the dimension of the fixed set
of `K` in the unit sphere of `V` if and only if `dim T^K + 1 = dim V^K` in a linear chart. -/
theorem LinearTube.coveringDim_eq_iff (τ : LinearTube M T K a)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) :
    coveringDim (fixedSubMulAction K M) = coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) ↔
      finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
  refine ⟨finrank_fix_eq_of_coveringDim_eq hρ hM hK τ, fun h => ?_⟩
  rw [coveringDim_fixed_eq hM hK τ, coveringDim_fixedSphere hρ h.symm]

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
/-- The vectors of a linear chart for `H` which are fixed by the subgroup `L` of `H`. -/
theorem LinearTube.finrank_fixedVec_rep_iff (τ : LinearTube M T H a) (L : Subgroup H)
    (hL : IsPreconnected (fixedSubMulAction (L.map H.subtype) M : Set M)) :
    finrank ℝ (fixedVec τ.rep L) + 1 = finrank ℝ (fixedVec (ρ.comp H.subtype) L) ↔
      coveringDim (fixedSubMulAction (L.map H.subtype) M) =
        coveringDim (fixedSubMulAction (L.map H.subtype) (sphere (0 : V) 1)) := by
  have hLH : L.map H.subtype ≤ H := Subgroup.map_subtype_le L
  have h₁ : (τ.restrict hLH).fix = fixedVec τ.rep L := by
    ext t
    exact ⟨fun h g hg => h ⟨g, ⟨g, hg, rfl⟩⟩ (Subgroup.mem_top _), fun h g _ => by
      obtain ⟨_, ⟨k, hk, rfl⟩⟩ := g
      exact h k hk⟩
  rw [(τ.restrict hLH).coveringDim_eq_iff hρ hM hL, h₁, fixedVec_comp_subtype]

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
/-- **Components which are conjugate in pairs, and the dimensions of the fixed sets.** Let the sets
`M^K` be connected for `K ≤ H`, let `a` be a point of `M^H`, and let `dim M^H = dim S(V^H)`. The
representations of `H` on the normal space of `M^H` at `a` and on the orthogonal complement of `V^H`
in `V` have irreducible components which are conjugate in pairs if and only if
`dim M^K = dim S(V^K)` for all subgroups `K` of `H`. -/
theorem LinearTube.conjugateInPairs_iff_coveringDim [Finite G] (τ : LinearTube M T H a)
    (hc : ∀ K ≤ H, IsPreconnected (fixedSubMulAction K M : Set M))
    (h : coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1))) :
    IsometryRep.ConjugateInPairs (complementRep τ.rep) (complementRep (ρ.comp H.subtype)) ↔
      ∀ K ≤ H, coveringDim (fixedSubMulAction K M) =
        coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) := by
  have h₁ : (⊤ : Subgroup H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h₂ : finrank ℝ (fixedVec τ.rep ⊤) + 1 = finrank ℝ (fixedVec (ρ.comp H.subtype) ⊤) :=
    (τ.finrank_fixedVec_rep_iff hρ hM ⊤ (hc _ h₁.le)).mpr (by rw [h₁]; exact h)
  rw [conjugateInPairs_complementRep_iff h₂]
  constructor
  · intro h₃ K hK
    have h₄ : (K.subgroupOf H).map H.subtype = K := Subgroup.map_subgroupOf_eq_of_le hK
    have h₅ := (τ.finrank_fixedVec_rep_iff hρ hM _ (hc _ (h₄.trans_le hK))).mp (h₃ (K.subgroupOf H))
    rwa [h₄] at h₅
  · exact fun h₃ L => (τ.finrank_fixedVec_rep_iff hρ hM L (hc _ (Subgroup.map_subtype_le L))).mpr
      (h₃ _ (Subgroup.map_subtype_le L))

end Dimension

variable [Finite G] {p : ℕ} [Fact p.Prime]

/-- **Maps of degree prime to `p` from the fixed set of a maximal isotropy group.** Let the finite
`p`-group `G` act locally linearly on `M`, and suppose that `dim M^K ≤ dim S(V^K)` for the isotropy
groups `K`. Let `H` be the isotropy group of all points of `M^H`, let `T` be a linear chart at a
point of `M^H`, and suppose that `dim T^L + 1 = dim V^L` for all subgroups `L` of `H`. If a map from
`M^H` to the unit sphere of `V^H` commutes with the normalizer of `H` and has a degree which is
prime to `p`, it extends to an equivariant map from `M` to the unit sphere of `V` whose degree is
prime to `p`. -/
theorem exists_not_dvd_deg_of_fixedMap [MulAction G (sphere (0 : V) 1)]
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hG : IsPGroup p G) (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hH : ∀ x ∈ fixedSubMulAction H M, stabilizer G x = H) (τ : LinearTube M T H a)
    (hτ : ∀ L : Subgroup H, finrank ℝ (fixedVec τ.rep L) + 1 =
      finrank ℝ (fixedVec (ρ.comp H.subtype) L))
    (r : FixedRow ρ M ⊥) (r' : FixedRow ρ M H)
    {f : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)} (hf : IsNormalizerEquiv ρ f)
    (hp : ¬ (p : ℤ) ∣ r'.o.degree r'.oS r'.finrank_eq f) :
    ∃ (F : C(M, sphere (0 : V) 1)) (hF : IsEquiv ρ F),
      (∀ x : fixedSubMulAction H M, ((f x : fixedVec ρ H) : V) = F x) ∧
        ¬ (p : ℤ) ∣ r.deg F hF := by
  have := hM.metrizableSpace
  have : ContinuousConstSMul G (sphere (0 : V) 1) := ⟨fun g => by
    refine continuous_induced_rng.mpr ?_
    have : (Subtype.val ∘ fun x : sphere (0 : V) 1 => g • x) =
        fun x : sphere (0 : V) 1 => ρ g (x : V) := funext (hρ g)
    rw [this]
    fun_prop⟩
  have hd' (x : M) : DimLE ρ x := dimLE_of_coveringDim_le hρ (hd x)
  obtain ⟨F, hF, hFf⟩ := exists_extension_of_isNormalizerEquiv hρ hH hd hf
  refine ⟨F, hF, hFf, ?_⟩
  have h₀ : (⊥ : Subgroup H).map H.subtype = ⊥ := Subgroup.map_bot _
  have h₁ : (⊤ : Subgroup H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h₂ := LinearTube.exists_not_dvd_deg_collapse (hG.to_subgroup H)
    (τ.subgroupChart (L := ⊤) fun g _ => g.2) (ρ := ρ.comp H.subtype) hτ (r.toSubgroup h₀)
  rwa [← r.deg_toSubgroup h₀ hF, dvd_deg_iff_of_exists (hG.to_subgroup H) (hM.subgroup H)
    (DimLE.subgroup hM hd' H) (r.toSubgroup h₀) (r'.toSubgroup h₁) h₂ (hF.subgroup H),
    r'.deg_toSubgroup_of_eq h₁ (hF.subgroup H) f hFf]

/-! ### Orientations of the fixed sets -/

variable (M H) in
/-- **An orientation of a fixed set** `M^H` of dimension `m + 1`: an atlas with a model space of
this dimension, and a homological orientation. -/
structure OrientedFixedSet (m : ℕ) where
  /-- The model space of the fixed set. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  [chartedSpace : ChartedSpace E (fixedSubMulAction H M)]
  finrank_eq : finrank ℝ E = m + 1
  /-- The orientation. -/
  o : HomologicalOrientation (fixedSubMulAction H M) E (m + 1)

attribute [instance] OrientedFixedSet.normedAddCommGroup OrientedFixedSet.normedSpace
  OrientedFixedSet.finiteDimensional OrientedFixedSet.chartedSpace

omit [CompactSpace M] [ContinuousConstSMul G M] [Finite G] in
/-- An orientation of the connected set `M^H` gives the data for the degrees of the maps from `M^H`
to the unit sphere of `V^H`, if the dimensions are equal. -/
theorem OrientedFixedSet.exists_row {m : ℕ} (R : OrientedFixedSet M H m)
    (hH : ConnectedSpace (fixedSubMulAction H M))
    (hV : finrank ℝ (fixedVec ρ H) = m + 1 + 1) : Nonempty (FixedRow ρ M H) := by
  have : Fact (finrank ℝ (fixedVec ρ H) = m + 1 + 1) := ⟨hV⟩
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := fixedVec ρ H) hV
  exact ⟨{
    E := R.E
    connectedSpace := hH
    m := m
    finrank_eq := R.finrank_eq
    o := R.o
    oS := EquivHopf.sphereBoundaryOrientation (m := m) oV }⟩

end TopComb.OrbitDegree
