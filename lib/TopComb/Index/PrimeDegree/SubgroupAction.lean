module

public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.Index.OrbitDegreeCompact.RowTransfer
public import TopComb.Index.OrbitDegreeCorollaries.GenericVectors
public import Mathlib.GroupTheory.CosetCover

/-!
# Restriction of locally linear actions to subgroups

Let a finite group `G` act locally linearly on `M`, and let `H` be a subgroup. The action of `H` is
locally linear, and the fixed sets of the subgroups of `H` have the same linear charts, the same
orientations and the same degrees of equivariant maps for both actions. The inequalities
`dim M^K ≤ dim S(V^K)` for the isotropy groups `K` of `G` imply those for the isotropy groups of
`H`, since the fixed vectors of a subgroup in a linear tube are fixed by the isotropy group of one
of them.

* `TopComb.OrbitDegree.LinearTube.subgroupChart`, `TopComb.OrbitDegree.IsLocallyLinear.subgroup`:
  linear charts for the action of `H`;
* `TopComb.OrbitDegree.LinearTube.IsTube.exists_fixAt_le`: a vector with the smallest isotropy
  group;
* `TopComb.OrbitDegree.DimLE.subgroup`: the inequalities of the dimensions;
* `TopComb.OrbitDegree.FixedRow.toSubgroup`, `TopComb.OrbitDegree.FixedRow.deg_toSubgroup`: the
  degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H K : Subgroup G} {a : M}

/-- **A linear chart for the action of a subgroup `H`**, for a subgroup `L` of `H` which is
contained in the group `K` of the given chart. -/
def LinearTube.subgroupChart (τ : LinearTube M T K a) {L : Subgroup H}
    (h : ∀ g ∈ L, (g : G) ∈ K) : LinearTube M T L a where
  rep := τ.rep.comp
    { toFun := fun g => ⟨g, h g g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  e := τ.e
  isOpenEmbedding := τ.isOpenEmbedding
  apply_zero := τ.apply_zero
  apply_smul k t := τ.apply_smul ⟨k, h k k.2⟩ t

/-- The action of a subgroup is locally linear. -/
theorem IsLocallyLinear.subgroup (hM : IsLocallyLinear G M) (H : Subgroup G) :
    IsLocallyLinear H M := by
  intro x
  obtain ⟨T, i₁, i₂, i₃, τ, hτ⟩ := hM x
  refine ⟨T, i₁, i₂, i₃, τ.subgroupChart (L := stabilizer H x) fun g hg => hg, ?_⟩
  exact fun g t t' h => hτ g t t' h

/-- The fixed vectors in the restricted representation. -/
theorem fixedVec_comp_subtype (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (L : Subgroup H) :
    fixedVec (ρ.comp H.subtype) L = fixedVec ρ (L.map H.subtype) := by
  ext v
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    exact h g hg
  · exact fun h g hg => h g ⟨g, hg, rfl⟩

/-- The points which are fixed by a subgroup of `H`, for the actions of `H` and of `G`. -/
def fixedHomeomorph (M : Type) [TopologicalSpace M] [MulAction G M] {L : Subgroup H}
    (h : L.map H.subtype = K) : fixedSubMulAction L M ≃ₜ fixedSubMulAction K M where
  toFun x := ⟨x, by
    subst h
    rintro _ ⟨g, hg, rfl⟩
    exact x.2 g hg⟩
  invFun x := ⟨x, fun g hg => x.2 g (h ▸ ⟨g, hg, rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Dimension

variable [FiniteDimensional ℝ T] {T' : Type} [NormedAddCommGroup T'] [InnerProductSpace ℝ T']
  [FiniteDimensional ℝ T']

/-- The dimensions of the fixed set at a point in linear charts for the actions of `H` and of
`G`. -/
theorem LinearTube.finrank_fix_subgroup {L : Subgroup H}
    (h : L.map H.subtype = K) (τ : LinearTube M T L a) (τ' : LinearTube M T' K a) :
    finrank ℝ τ.fix = finrank ℝ τ'.fix :=
  finrank_eq_of_isOpenEmbedding_of_eq ((fixedHomeomorph M h).isOpenEmbedding.comp
    τ.isOpenEmbedding_fix) τ'.isOpenEmbedding_fix (u := 0) (v := 0)
      (Subtype.ext (τ.apply_zero.trans τ'.apply_zero.symm))

variable [Finite G]

omit [FiniteDimensional ℝ T] in
/-- **A vector with the smallest isotropy group.** The space of the vectors of a linear tube which
are fixed by `P` contains a vector such that all vectors in this space are fixed by its isotropy
group. -/
theorem LinearTube.IsTube.exists_fixAt_le {τ : LinearTube M T K a} (hτ : τ.IsTube)
    (P : Subgroup G) :
    ∃ t ∈ τ.fixAt P 1, τ.fixAt P 1 ≤ τ.fixAt (stabilizer G (τ.e t)) 1 := by
  let q (J : Subgroup G) : Subspace ℝ (τ.fixAt P 1) := (τ.fixAt J 1).comap (τ.fixAt P 1).subtype
  -- the vectors whose isotropy group does not fix the space lie in finitely many proper subspaces
  let s := {J : Subgroup G // ¬ τ.fixAt P 1 ≤ τ.fixAt J 1}
  by_contra! h
  have h₁ : ⋃ J : s, (q J.1 : Set (τ.fixAt P 1)) = univ := eq_univ_of_forall fun t =>
    mem_iUnion.mpr ⟨⟨_, h t t.2⟩, fun k hk => by
      have hk' : (k : G) ∈ stabilizer G (τ.e t) := by
        change (1 : G) * k * 1⁻¹ ∈ stabilizer G (τ.e t) at hk
        simpa using hk
      exact ((hτ.mem_stabilizer_iff t k).mp hk').2⟩
  obtain ⟨J, hJ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h₁
  exact J.2 fun t ht => (hJ.ge (Submodule.mem_top (x := ⟨t, ht⟩)) :)

variable [ContinuousConstSMul G M] [FiniteDimensional ℝ V]

/-- **The inequalities of the dimensions for a subgroup.** If `dim M^K ≤ dim S(V^K)` near the points
with isotropy group `K` in `G`, for all `K`, the same holds for the action of `H`. -/
theorem DimLE.subgroup (hM : IsLocallyLinear G M) (hd : ∀ x : M, DimLE ρ x) (H : Subgroup G)
    (x : M) : DimLE (ρ.comp H.subtype) x := by
  intro R _ _ _ χ
  obtain ⟨S, _, _, _, τ, hτ⟩ := hM x
  let P : Subgroup G := (stabilizer H x).map H.subtype
  have hP : P ≤ stabilizer G x := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  obtain ⟨t, ht, hle⟩ := hτ.exists_fixAt_le P
  obtain ⟨R', _, _, _, χ', -⟩ := hM (τ.e t)
  have hPJ : P ≤ stabilizer G (τ.e t) := fun g hg => (hτ.mem_stabilizer_iff t g).mpr
    ⟨hP hg, ht _ (by
      change (1 : G) * g * 1⁻¹ ∈ P
      simpa using hg)⟩
  have h₁ : finrank ℝ χ.fix = finrank ℝ (τ.restrict hP).fix := χ.finrank_fix_subgroup rfl _
  have h₂ : (τ.restrict hP).fix ≤ τ.fixAt P 1 := fun v hv k hk => hv ⟨k, by
    change (1 : G) * k * 1⁻¹ ∈ P at hk
    simpa using hk⟩ (Subgroup.mem_top _)
  have h₃ := hd (τ.e t) R' inferInstance inferInstance inferInstance χ'
  rw [← hτ.finrank_fixAt χ'] at h₃
  have h₄ := Submodule.finrank_mono (h₂.trans hle)
  have h₅ := Submodule.finrank_mono (show fixedVec ρ (stabilizer G (τ.e t)) ≤ fixedVec ρ P from
    fun _ hv g hg => hv g (hPJ hg))
  rw [fixedVec_comp_subtype]
  change finrank ℝ χ.fix + 1 ≤ finrank ℝ (fixedVec ρ P)
  omega

end Dimension

section Degree

variable [T2Space M] {L : Subgroup H}

/-- **The data for the degree on a fixed set, for the action of a subgroup.** -/
def FixedRow.toSubgroup (r : FixedRow ρ M K) (h : L.map H.subtype = K) :
    FixedRow (ρ.comp H.subtype) M L :=
  OrbitDegreeCompact.rowTransfer r (fixedHomeomorph M h)
    (LinearIsometryEquiv.ofEq _ _ (by rw [fixedVec_comp_subtype, h]))

omit [T2Space M] in
/-- An equivariant map for `G` is equivariant for the subgroups. -/
theorem IsEquiv.subgroup {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (H : Subgroup G) :
    IsEquiv (ρ.comp H.subtype) φ := fun g x => hφ g x

variable [CompactSpace M] [ContinuousConstSMul G M]

/-- The degrees on the fixed set are the same for both actions. -/
theorem FixedRow.deg_toSubgroup (r : FixedRow ρ M K) (h : L.map H.subtype = K)
    {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) :
    (r.toSubgroup h).deg φ (hφ.subgroup H) = r.deg φ hφ :=
  OrbitDegreeCompact.rowTransfer_deg r _ _ hφ (hφ.subgroup H) fun _ => rfl

/-- A map which is equivariant for `H`, restricted to the points which are fixed by a subgroup `K`
of `H`, has the same degree for both actions if it is also given as a map of the fixed sets for the
action of `G`. -/
theorem FixedRow.deg_toSubgroup_of_eq (r : FixedRow ρ M K) (h : L.map H.subtype = K)
    {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv (ρ.comp H.subtype) φ)
    (ψ : C(fixedSubMulAction K M, sphere (0 : fixedVec ρ K) 1))
    (hψ : ∀ x, ((ψ x : fixedVec ρ K) : V) = φ x) :
    (r.toSubgroup h).deg φ hφ = r.o.degree r.oS r.finrank_eq ψ := by
  let l : fixedVec (ρ.comp H.subtype) L ≃ₗᵢ[ℝ] fixedVec ρ K :=
    LinearIsometryEquiv.ofEq _ _ (by rw [fixedVec_comp_subtype, h])
  rw [← OrbitDegreeCompact.rowTransfer_degree r (fixedHomeomorph M h) l ψ]
  have h₁ : OrbitDegreeCompact.transferMap (fixedHomeomorph M h) l ψ = fixedMap L φ hφ :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (hψ _))
  rw [h₁]
  rfl

end Degree

end TopComb.OrbitDegree
