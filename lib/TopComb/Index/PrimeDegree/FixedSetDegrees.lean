module

public import TopComb.EquivariantHopf.ManifoldClassification.Realization
public import TopComb.Index.OrbitDegreeCompact.TorusDegree
public import TopComb.Index.PrimeDegree.SubgroupAction
public import Mathlib.Data.Nat.Prime.Int

/-!
# Equivariant maps of degree prime to `p` and their fixed sets

Let a finite `p`-group `G` act locally linearly on a closed connected oriented manifold `M`, and let
`f` be an equivariant map from `M` to the unit sphere of an orthogonal representation `V` of the
same dimension. Suppose that `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`, and that the degree
of `f` is prime to `p`. Then for each subgroup `K` with nonempty connected fixed set `M^K` the
dimensions of `M^K` and of `S(V^K)` are equal and positive, and the degree of the map
`f : M^K → S(V^K)` is prime to `p`. These are steps in the proof of Theorem 5.8 in Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 122).

* `TopComb.OrbitDegree.exists_degree_modEq_mul`: `deg f ≡ α deg(f | M^G)` modulo `p`, for all
  equivariant maps `f`;
* `TopComb.OrbitDegree.finrank_fix_add_one_of_not_dvd`: the equality of the dimensions;
* `TopComb.OrbitDegree.finrank_fix_pos_of_not_dvd`: the dimensions are positive;
* `TopComb.OrbitDegree.not_dvd_deg_of_not_dvd`: the degrees on the fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {K : Subgroup G}

/-- A unit vector which is fixed by `K`, if there are nonzero fixed vectors. -/
theorem exists_mem_sphere_fixedVec (h : 0 < finrank ℝ (fixedVec ρ K)) :
    ∃ y : sphere (0 : V) 1, (y : V) ∈ fixedVec ρ K := by
  have : Nontrivial (fixedVec ρ K) := Module.nontrivial_of_finrank_pos (R := ℝ) h
  obtain ⟨y, hy⟩ : (sphere (0 : fixedVec ρ K) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ⟨⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp hy)⟩, y.2⟩

variable [Finite G] [FiniteDimensional ℝ V] {p : ℕ} [Fact p.Prime]

/-- **Degrees modulo `p`.** Let a finite `p`-group `G` act locally linearly on the closed connected
oriented manifold `M`, let `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`, and let `M^G` be a
connected oriented manifold of the same positive dimension as `S(V^G)`. There is an integer `α` such
that `deg f ≡ α deg(f | M^G)` modulo `p` for all equivariant maps `f : M → S(V)`. -/
theorem exists_degree_modEq_mul (hG : IsPGroup p G) (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, DimLE ρ x) (r : FixedRow ρ M ⊥) (r' : FixedRow ρ M ⊤) :
    ∃ α : ℤ, ∀ (f : C(M, sphere (0 : V) 1)) (hf : IsEquiv ρ f),
      r.deg f hf ≡ α * r'.deg f hf [ZMOD p] := by
  obtain ⟨⟨x, hx'⟩⟩ := r'.connectedSpace.toNonempty
  have hx : stabilizer G x = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun g => hx' g (Subgroup.mem_top g)
  have hd' (z : M) (_ : z ∉ (∅ : Set M)) : DimLE ρ z := hd z
  obtain ⟨T, _, _, _, τ, ⟨D⟩⟩ : ∃ (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T)
      (τ : LinearTube M T (⊤ : Subgroup G) x), Nonempty (NormalModel τ ρ) := by
    obtain ⟨T, i₁, i₂, i₃, χ, hχ⟩ := hM x
    have h₁ : finrank ℝ χ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G x)) :=
      (hx.symm ▸ r' : FixedRow ρ M (stabilizer G x)).finrank_fix_add_one χ
    have h₂ := exists_normalModel_of_dimLE hM isClosed_empty hd' (notMem_empty x) χ hχ h₁
    rw [← hx]
    exact ⟨T, i₁, i₂, i₃, χ, h₂⟩
  have : 0 < finrank ℝ (fixedVec ρ (⊤ : Subgroup G)) := by
    rw [r'.fact.out]
    exact Nat.succ_pos _
  obtain ⟨y, hy⟩ := exists_mem_sphere_fixedVec this
  have hc : IsEquiv ρ (ContinuousMap.const M y) := fun g _ => (hy g (Subgroup.mem_top g)).symm
  refine ⟨r'.orbitCoeff D * r.orbitCoeff D, fun f hf => ?_⟩
  have h := degree_sub_modEq_mul hG hM hc hf isClosed_empty (fun _ _ h => h.elim)
    (related_empty hc hf) hd' D r r'
  rwa [FixedRow.deg_const, FixedRow.deg_const, sub_zero, sub_zero] at h

/-- If there is one equivariant map of degree prime to `p`, the degree of an equivariant map is
divisible by `p` if and only if its degree on the fixed set of `G` is. -/
theorem dvd_deg_iff_of_exists (hG : IsPGroup p G) (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, DimLE ρ x) (r : FixedRow ρ M ⊥) (r' : FixedRow ρ M ⊤)
    (h : ∃ (g : C(M, sphere (0 : V) 1)) (hg : IsEquiv ρ g), ¬ (p : ℤ) ∣ r.deg g hg)
    {f : C(M, sphere (0 : V) 1)} (hf : IsEquiv ρ f) :
    (p : ℤ) ∣ r.deg f hf ↔ (p : ℤ) ∣ r'.deg f hf := by
  obtain ⟨α, hα⟩ := exists_degree_modEq_mul hG hM hd r r'
  obtain ⟨g, hg, h⟩ := h
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h₁ : ¬ (p : ℤ) ∣ α := fun h₁ => h ((hα g hg).dvd_iff.mpr
    (h₁.mul_right _))
  rw [(hα f hf).dvd_iff, hp.dvd_mul]
  exact or_iff_right h₁

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {a : M}

section Necessity

variable (hG : IsPGroup p G) (hM : IsLocallyLinear G M) (hd : ∀ x : M, DimLE ρ x)
  {f : C(M, sphere (0 : V) 1)} (hf : IsEquiv ρ f) (r : FixedRow ρ M ⊥)
  (hr : ¬ (p : ℤ) ∣ r.deg f hf)

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [Finite G] [FiniteDimensional ℝ T] in
/-- A point of the fixed set of `K` is fixed by all elements in the action of `K`. -/
theorem LinearTube.stabilizer_eq_top (τ : LinearTube M T K a) : stabilizer K a = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun k => τ.center_mem k k.2

omit [T2Space M] [CompactSpace M] in
include hM hd in
/-- The inequality of the dimensions in a linear chart for an arbitrary subgroup. -/
theorem LinearTube.finrank_fix_add_one_le (τ : LinearTube M T K a) :
    finrank ℝ τ.fix + 1 ≤ finrank ℝ (fixedVec ρ K) := by
  have h := DimLE.subgroup hM hd K a T inferInstance inferInstance inferInstance
    (τ.subgroupChart (L := stabilizer K a) fun g _ => g.2)
  have h₁ : (stabilizer K a).map K.subtype = K := by
    rw [τ.stabilizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rwa [fixedVec_comp_subtype, h₁, LinearTube.finrank_fix_subgroup h₁ _ τ] at h

/-- The comparison of `f` with a constant map for the action of `K`. -/
private theorem dvd_of_related (hG : IsPGroup p G) (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, DimLE ρ x) (hf : IsEquiv ρ f) (r : FixedRow ρ M ⊥) {N : Set M}
    (hN : IsClosed N) (hNi : ∀ g : K, ∀ x ∈ N, g • x ∈ N) {y : sphere (0 : V) 1}
    (hy : (y : V) ∈ fixedVec ρ K) (hy' : EqOn f (ContinuousMap.const M y) N)
    (hN' : ∀ x ∉ N, stabilizer K x = ⊤ → ¬ DimEq (ρ.comp K.subtype) x) :
    (p : ℤ) ∣ r.deg f hf := by
  have h₀ : (⊥ : Subgroup K).map K.subtype = ⊥ := Subgroup.map_bot _
  have hc : IsEquiv (ρ.comp K.subtype) (ContinuousMap.const M y) := fun g _ => (hy g g.2).symm
  have h := degree_modEq_of_not_dimEq (hG.to_subgroup K) (hM.subgroup K) (hf.subgroup K) hc hN hNi
    (related_of_eqOn (hf.subgroup K) hc hy') (fun x _ => DimLE.subgroup hM hd K x) hN'
    (r.toSubgroup h₀)
  rw [r.deg_toSubgroup h₀ hf, FixedRow.deg_const] at h
  exact Int.modEq_zero_iff_dvd.mp h

include hG hM hd hr

/-- **The equality of the dimensions.** If the degree of the equivariant map `f` is prime to `p`,
and if `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`, then `dim M^K = dim S(V^K)` for all
subgroups `K` with nonempty connected fixed set. -/
theorem finrank_fix_add_one_of_not_dvd
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) (τ : LinearTube M T K a) :
    finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
  have := hM.metrizableSpace
  have hle := τ.finrank_fix_add_one_le hM hd
  by_contra hne
  obtain ⟨y, hy⟩ := exists_mem_sphere_fixedVec (ρ := ρ) (K := K) (by omega)
  refine hr (dvd_of_related hG hM hd hf r isClosed_empty (fun _ _ h => h.elim) hy
    (fun _ h => h.elim) ?_)
  rintro x - hx ⟨S, _, _, _, χ, hχ⟩
  have h₁ : (stabilizer K x).map K.subtype = K := by
    rw [hx, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  obtain ⟨R, _, _, _, σ, -⟩ := hM x
  have hxK : K ≤ stabilizer G x := fun k hk =>
    (hx.symm ▸ Subgroup.mem_top _ : (⟨k, hk⟩ : K) ∈ stabilizer K x)
  rw [fixedVec_comp_subtype, h₁, χ.finrank_fix_subgroup h₁ (σ.restrict hxK)] at hχ
  have h₂ := (coveringDim_fixed_eq hM hK τ).symm.trans (coveringDim_fixed_eq hM hK (σ.restrict hxK))
  have h₃ : finrank ℝ τ.fix = finrank ℝ (σ.restrict hxK).fix := by exact_mod_cast h₂
  omega

/-- **The fixed sets have positive dimension.** If the degree of the equivariant map `f` is prime to
`p`, and if `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`, no nonempty connected fixed set
`M^K` is a point. -/
theorem finrank_fix_pos_of_not_dvd
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) (τ : LinearTube M T K a) :
    0 < finrank ℝ τ.fix := by
  have h₁ := finrank_fix_add_one_of_not_dvd hG hM hd hf r hr hK τ
  by_contra h₀
  have h₂ : finrank ℝ (fixedVec ρ K) = 1 := by omega
  -- the unit sphere of `V^K` consists of two points, so `f` is constant on `M^K`
  have hfin : (sphere (0 : fixedVec ρ K) 1).Finite := by
    obtain ⟨u, hu⟩ := exists_mem_sphere_fixedVec (ρ := ρ) (K := K) (by omega)
    let v : fixedVec ρ K := ⟨u, hu⟩
    have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    refine (toFinite {v, -v}).subset fun w hw => ?_
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v (norm_ne_zero_iff.mp (by
      rw [hv]
      exact one_ne_zero))).mp h₂ w
    rw [mem_sphere_zero_iff_norm, norm_smul, hv, mul_one, Real.norm_eq_abs] at hw
    rcases eq_or_eq_neg_of_abs_eq hw with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (by rw [neg_smul, one_smul]; rfl)
  have := hfin.to_subtype
  have : PreconnectedSpace (fixedSubMulAction K M) := isPreconnected_iff_preconnectedSpace.mp hK
  let a' : fixedSubMulAction K M := ⟨a, τ.center_mem⟩
  have hconst (x : fixedSubMulAction K M) : fixedMap K f hf x = fixedMap K f hf a' :=
    (fixedMap K f hf).continuous.isConst_of_preconnectedSpace x a'
  refine hr (dvd_of_related (K := K) (y := f a) hG hM hd hf r
    (N := (fixedSubMulAction K M : Set M)) ?_ (fun g x hx => ?_)
    (fixedMap K f hf a' : fixedVec ρ K).2 (fun x hx => ?_) fun x hx hx' => (hx fun k hk => ?_).elim)
  · have : (fixedSubMulAction K M : Set M) = ⋂ k ∈ K, {x | k • x = x} := by
      ext x
      simp only [mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun k _ => isClosed_eq (continuous_const_smul k) continuous_id
  · have : (g : G) • x = x := hx g g.2
    exact this.symm ▸ hx
  · exact Subtype.ext (congrArg (fun z : sphere (0 : fixedVec ρ K) 1 =>
      ((z : fixedVec ρ K) : V)) (hconst ⟨x, hx⟩))
  · exact (hx'.symm ▸ Subgroup.mem_top _ : (⟨k, hk⟩ : K) ∈ stabilizer K x)

/-- **The degrees on the fixed sets.** If the degree of the equivariant map `f` is prime to `p`, and
if `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`, the degrees of `f` on the fixed sets `M^K`
are prime to `p`. -/
theorem not_dvd_deg_of_not_dvd (r' : FixedRow ρ M K) : ¬ (p : ℤ) ∣ r'.deg f hf := by
  have h₀ : (⊥ : Subgroup K).map K.subtype = ⊥ := Subgroup.map_bot _
  have h₁ : (⊤ : Subgroup K).map K.subtype = K := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hr' : ¬ (p : ℤ) ∣ (r.toSubgroup h₀).deg f (hf.subgroup K) := by rwa [r.deg_toSubgroup]
  rw [← r'.deg_toSubgroup h₁ hf]
  rwa [← dvd_deg_iff_of_exists (hG.to_subgroup K) (hM.subgroup K) (DimLE.subgroup hM hd K)
    (r.toSubgroup h₀) (r'.toSubgroup h₁) ⟨f, hf.subgroup K, hr'⟩]

end Necessity

end TopComb.OrbitDegree
