module

public import TopComb.CompactLie.Stabilizer
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.LinearModels
public import TopComb.EquivariantHomotopy.HomotopyRepLie.CoherentOrientations

/-!
# Unit spheres of representations with many isotropy groups

Let `G` be a compact Lie group. For a finite group there is a representation `V` such that every
subgroup is an isotropy group of `S(V)`. For a compact Lie group `S(V)` has only finitely many
orbit types, and the following form is used instead. Let `φ` be a locally constant function on the
space `φ(G)` of the conjugacy classes of the closed subgroups with finite Weyl group. Then there is
a representation `V` such that `φ(K) = φ(L)` for all `K ≤ L` with `dim V^K = dim V^L`.

* `TopComb.HomotopyRep.IsDimInvariant d φ`: the equality `d(K) = d(L)` for `K ≤ L` implies
  `φ(K) = φ(L)`.
* `TopComb.HomotopyRep.exists_isDimInvariant`: the existence of `V`.

The proof uses that every closed subgroup is an isotropy group of a representation and that the
subgroups near `H` are conjugate to subgroups of `H`; since the space `φ(G)` is compact, finitely
many representations suffice. This is used for T. tom Dieck, *Transformation Groups*, II (10.27).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction Filter
open scoped Pointwise

namespace TopComb.HomotopyRep

open HomotopySphere GHType SubgroupSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The linear isometries of `ℝⁿ` given by a homomorphism `G → O(n)`. -/
def isometryRep {n : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin n) ℝ) :
    G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun g := Unitary.linearIsometryEquiv ⟨orthogonalOp σ g, orthogonalOp_mem_unitary σ g⟩
  map_one' := LinearIsometryEquiv.ext fun v =>
    congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v)
      (orthogonalOp_one σ)
  map_mul' g h := LinearIsometryEquiv.ext fun v =>
    congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v)
      (orthogonalOp_mul σ g h)

omit [TopologicalSpace G] in
/-- The isometry `isometryRep σ g` is the operator of the matrix `σ(g)`. -/
theorem isometryRep_apply {n : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (g : G)
    (v : EuclideanSpace ℝ (Fin n)) : isometryRep σ g v = orthogonalOp σ g v := rfl

variable [IsTopologicalGroup G]

/-- The function `φ` on the classes of the closed subgroups with finite Weyl group satisfies
`φ(K) = φ(L)` if `K ≤ L` and `d(K) = d(L)`. -/
def IsDimInvariant (d : Subgroup G → ℕ) {α : Type*} (φ : finiteWeylClasses G → α) : Prop :=
  ∀ (K L : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G)
    (hL : SubgroupClassSpace.mk L ∈ finiteWeylClasses G), K ≤ L →
      d K.toSubgroup = d L.toSubgroup → φ ⟨.mk K, hK⟩ = φ ⟨.mk L, hL⟩

/-- The condition for the sum of two decreasing functions follows from the condition for one of
them. -/
theorem IsDimInvariant.add {d d' : Subgroup G → ℕ} {α : Type*} {φ : finiteWeylClasses G → α}
    (h : IsDimInvariant d φ)
    (hd : ∀ K L : SubgroupSpace G, K ≤ L → d L.toSubgroup ≤ d K.toSubgroup)
    (hd' : ∀ K L : SubgroupSpace G, K ≤ L → d' L.toSubgroup ≤ d' K.toSubgroup) :
    IsDimInvariant (d + d') φ := fun K L hK hL hle he => h K L hK hL hle (by
  have h1 := hd K L hle
  have h2 := hd' K L hle
  change d _ + d' _ = d _ + d' _ at he
  omega)

variable [CompactSpace G]

/-- **The local form.** For a locally constant function `φ` and a closed subgroup `H` there is a
representation `V` such that `φ(K) = φ(L)` for the subgroups `K ≤ L` with `(K)` near `(H)` and
`dim V^K = dim V^L`. -/
theorem exists_linear_eventually (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {α : Type*}
    (φ : LocallyConstant (finiteWeylClasses G) α) (H : SubgroupSpace G)
    (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G) :
    ∃ (n : ℕ) (σ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous σ ∧
      ∀ᶠ c in 𝓝 (SubgroupClassSpace.mk H), ∀ (K L : SubgroupSpace G)
        (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G)
        (hL : SubgroupClassSpace.mk L ∈ finiteWeylClasses G), SubgroupClassSpace.mk K = c → K ≤ L →
          RepSphere.dim (isometryRep σ) K.toSubgroup = RepSphere.dim (isometryRep σ) L.toSubgroup →
            φ ⟨.mk K, hK⟩ = φ ⟨.mk L, hL⟩ := by
  have := hG.t2Space
  obtain ⟨n, σ, v, hσ, hv⟩ := exists_orthogonalHom_stabilizer_eq hG H.toSubgroup H.isClosed
  refine ⟨n, σ, hσ, ?_⟩
  have hv' (g : G) : isometryRep σ g v = v ↔ g ∈ H.toSubgroup := Set.ext_iff.mp hv g
  -- the neighborhood on which `φ` is constant
  have h1 : ∀ᶠ c in 𝓝 (SubgroupClassSpace.mk H), ∀ h : c ∈ finiteWeylClasses G,
      φ ⟨c, h⟩ = φ ⟨.mk H, hH⟩ := by
    have h2 := φ.isLocallyConstant.eventually_eq ⟨.mk H, hH⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    exact h2.mono fun c hc h => hc _ rfl
  obtain ⟨U, hU, hUN⟩ := (hasBasis_nhds H).mem_iff.mp
    (SubgroupClassSpace.continuous_mk.continuousAt h1)
  filter_upwards [SubgroupClassSpace.eventually_exists_le (H.subconjugateNear hG)
    ((hasBasis_nhds H).mem_of_mem hU)]
  rintro _ ⟨K', ⟨hK1, hK2⟩, hK'H, rfl⟩ K L hK hL hKK' hKL hd
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.mp hKK'.symm
  have hle : g • K ≤ g • L := smul_mono g hKL
  have hS := sphericalSpace_repSphere hG (isometryRep σ)
    ((continuousSMul_orthogonalMulAction σ hσ).1)
  have hc (M : SubgroupSpace G) : RepSphere.dim (isometryRep σ) (g • M).toSubgroup =
      RepSphere.dim (isometryRep σ) M.toSubgroup := by
    rw [toSubgroup_smul]
    exact hS.dim_mapConjSubgroup g _
  -- the vector `v` is fixed by `g L g⁻¹`
  have hsub : RepSphere.fixedSpace (isometryRep σ) (g • L).toSubgroup ≤
      RepSphere.fixedSpace (isometryRep σ) (g • K).toSubgroup := fun w hw k hk => hw k (hle hk)
  have he := Submodule.eq_of_le_of_finrank_eq hsub ((hc L).trans (hd.symm.trans (hc K).symm))
  have hvK : v ∈ RepSphere.fixedSpace (isometryRep σ) (g • K).toSubgroup := fun k hk =>
    (hv' k).mpr (hK'H hk)
  have hLH : g • L ≤ H := fun k hk => (hv' k).mp (he.ge hvK k hk)
  have hLU : g • L ∈ {K : SubgroupSpace G | (K : Set G) ⊆ U * H ∧ (H : Set G) ⊆ U * K} :=
    ⟨(coe_subset_coe.mpr hLH).trans fun x hx => ⟨1, mem_of_mem_nhds hU, x, hx, one_mul x⟩,
      hK2.trans (Set.mul_subset_mul_left (coe_subset_coe.mpr hle))⟩
  have hφK := hUN ⟨hK1, hK2⟩
  have hφL := hUN hLU
  have key (M : SubgroupSpace G) (hM : SubgroupClassSpace.mk M ∈ finiteWeylClasses G)
      (h : ∀ h : SubgroupClassSpace.mk (g • M) ∈ finiteWeylClasses G,
        φ ⟨.mk (g • M), h⟩ = φ ⟨.mk H, hH⟩) : φ ⟨.mk M, hM⟩ = φ ⟨.mk H, hH⟩ := by
    have h3 := SubgroupClassSpace.mk_smul g M
    exact (congrArg φ (Subtype.ext h3.symm)).trans (h (h3.symm ▸ hM))
  exact (key K hK hφK).trans (key L hL hφL).symm

/-- **Large representations.** For a locally constant function `φ` on the space of the conjugacy
classes of closed subgroups with finite Weyl group there is a representation `V` with
`dim V^G ≥ 2` such that `φ(K) = φ(L)` for all `K ≤ L` with `dim V^K = dim V^L`. The space `W` is
the unit sphere of `V`. -/
theorem exists_isDimInvariant (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {α : Type*}
    (φ : LocallyConstant (finiteWeylClasses G) α) :
    ∃ (W : GSpaceCat.{0} G) (d : Subgroup G → ℕ), GHType.mk (G := G) W ∈ linearTypes G ∧
      HasDimensions W d ∧ (∀ H : SubgroupSpace G, 2 ≤ d H.toSubgroup) ∧ IsDimInvariant d φ := by
  -- the statement for a set `S` of classes
  let P (S : Set (SubgroupClassSpace G)) : Prop :=
    ∃ (W : GSpaceCat.{0} G) (d : Subgroup G → ℕ), GHType.mk (G := G) W ∈ linearTypes G ∧
      HasDimensions W d ∧ (∀ K L : SubgroupSpace G, K ≤ L → d L.toSubgroup ≤ d K.toSubgroup) ∧
        ∀ (K L : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G)
          (hL : SubgroupClassSpace.mk L ∈ finiteWeylClasses G), SubgroupClassSpace.mk K ∈ S →
            K ≤ L → d K.toSubgroup = d L.toSubgroup → φ ⟨.mk K, hK⟩ = φ ⟨.mk L, hL⟩
  have hlin {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2) :
      ∃ W : GSpaceCat.{0} G, GHType.mk (G := G) W ∈ linearTypes G ∧
        HasDimensions W (RepSphere.dim ρ) ∧ ∀ K L : SubgroupSpace G, K ≤ L →
          RepSphere.dim ρ L.toSubgroup ≤ RepSphere.dim ρ K.toSubgroup := by
    have : Fact (Continuous fun p : G × V => ρ p.1 p.2) := ⟨hρ⟩
    have hS := sphericalSpace_repSphere hG ρ hρ
    exact ⟨⟨RepSphere ρ⟩, ⟨V, _, _, inferInstance, ρ, ⟨hρ⟩, rfl⟩, hS.hasDimensions, fun K L hle =>
      hS.antitone hle⟩
  have hcomp : IsCompact (finiteWeylClasses G) :=
    have := hG.t2Space
    (isClosed_finiteWeylClasses hG).isCompact
  have htriv (n : ℕ) : Continuous fun p : G × EuclideanSpace ℝ (Fin n) =>
      (1 : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) p.1 p.2 :=
    continuous_snd
  have key : P (finiteWeylClasses G) := by
    refine hcomp.induction_on ?_ ?_ ?_ fun c hc => ?_
    · obtain ⟨W, hW, hd, hle⟩ := hlin 1 (htriv 0)
      exact ⟨W, _, hW, hd, hle, fun _ _ _ _ h => h.elim⟩
    · rintro S S' hSS' ⟨W, d, hW, hd, hle, h⟩
      exact ⟨W, d, hW, hd, hle, fun K L hK hL hKS => h K L hK hL (hSS' hKS)⟩
    · rintro S S' ⟨W, d, hW, hd, hle, h⟩ ⟨W', d', hW', hd', hle', h'⟩
      refine ⟨⟨PairJoin W W'⟩, d + d', add_mem hW hW', hd.join hd', fun K L hKL =>
        add_le_add (hle K L hKL) (hle' K L hKL), fun K L hK hL hKS hKL he => ?_⟩
      have h1 := hle K L hKL
      have h2 := hle' K L hKL
      change d _ + d' _ = d _ + d' _ at he
      rcases hKS with hKS | hKS
      · exact h K L hK hL hKS hKL (by omega)
      · exact h' K L hK hL hKS hKL (by omega)
    · induction c using SubgroupClassSpace.ind with | h H =>
      obtain ⟨n, σ, hσ, h⟩ := exists_linear_eventually hG φ H hc
      obtain ⟨W, hW, hd, hle⟩ := hlin (isometryRep σ) ((continuousSMul_orthogonalMulAction σ hσ).1)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, W, _, hW, hd, hle, fun K L hK hL hKS =>
        hKS K L hK hL rfl⟩
  obtain ⟨W, d, hW, hd, hle, h⟩ := key
  obtain ⟨W', hW', hd', hle'⟩ := hlin 1 (htriv 2)
  have h2 (H : Subgroup G) : RepSphere.dim (G := G) (V := EuclideanSpace ℝ (Fin 2)) 1 H = 2 := by
    have : RepSphere.fixedSpace (G := G) (V := EuclideanSpace ℝ (Fin 2)) 1 H = ⊤ :=
      eq_top_iff.mpr fun _ _ _ _ => rfl
    rw [RepSphere.dim, this, finrank_top, finrank_euclideanSpace_fin]
  refine ⟨⟨PairJoin W W'⟩, _, add_mem hW hW', hd.join hd', fun H => ?_,
    IsDimInvariant.add (fun K L hK hL => h K L hK hL hK) hle hle'⟩
  exact (h2 H.toSubgroup).ge.trans (Nat.le_add_left _ _)

end TopComb.HomotopyRep
