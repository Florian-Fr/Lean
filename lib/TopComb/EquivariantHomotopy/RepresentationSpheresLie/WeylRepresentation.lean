module

public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes
public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.SubspaceForms
public import TopComb.EquivariantHomotopy.StableStem.FixedDegree
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import TopComb.GCW.HopfTheoremLie.WeylPair

/-!
# The fixed point spheres of a representation as complexes of finite Weyl groups

Let `V` be a finite-dimensional real representation of a compact Lie group `G` and `K` a closed
subgroup for which `WK = NK/K` is finite. The group `WK` acts linearly on `V^K`, and
`(S^V)^K = S^{V^K}`. There are only finitely many isotropy groups of points of `(S^V)^K`, since
`(G/L)^K` is finite for each closed subgroup `L` (T. tom Dieck, *Transformation Groups*, p. 137).
Therefore the points of `(S^V)^K` with isotropy group larger than `K` form a finite union of linear
subspheres, and together with `(S^V)^K` they form a finite relative `WK`-complex with free cells.
This replaces a `G`-complex structure on `S^V` in the proof of II (4.11), pp. 126–127.

* `TopComb.finite_isotropyGroups_fixedPoints`: finiteness of the set of isotropy groups on `X^K`.
* `TopComb.weylRepFixedAction`: the linear action of `WK` on `V^K`;
  `TopComb.onePointFixedHomeomorph_weyl_smul`: `S^{V^K} ≅ (S^V)^K` is `WK`-equivariant.
* `TopComb.IsSubspaceArrangement`: a subspace `A` of `S^V` for which `A ∩ V` is the union of a
  finite set of linear subspaces, for example the empty set, `{∞}` and `S^U`.
* `TopComb.exists_weylComplex_onePoint`: the relative `WK`-complex `((S^V)^K, D)`, where `D`
  consists of the points in `A` and the points with isotropy group larger than `K`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Finitely many isotropy groups -/

section Finite

variable {G : Type} [Group G] [TopologicalSpace G]

/-- **Finitely many isotropy groups on `X^K`** (tom Dieck, p. 137). Let `K` be a closed subgroup
with finite `WK`, and let `X` have finitely many orbit types and closed isotropy groups. Then only
finitely many subgroups are isotropy groups of points of `X^K`. -/
theorem finite_isotropyGroups_fixedPoints [FiniteFixedOrbits G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K)) {X : Type*} [MulAction G X]
    (hiso : ∀ x : X, IsClosed (MulAction.stabilizer G x : Set G))
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    {L | ∃ x ∈ MulAction.fixedPoints K X, MulAction.stabilizer G x = L}.Finite := by
  have h1 : {L | ∃ x ∈ MulAction.fixedPoints K X, MulAction.stabilizer G x = L} ⊆
      ⋃ τ ∈ range (orbitTypeOf G : X → OrbitType G),
        {L | (∃ x : X, orbitTypeOf G x = τ ∧ K ≤ MulAction.stabilizer G x ∧
          MulAction.stabilizer G x = L)} := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨_, ⟨x, rfl⟩, x, rfl, fun k hk ↦ hx ⟨k, hk⟩, rfl⟩
  refine (hfin.biUnion ?_).subset h1
  rintro _ ⟨x₀, rfl⟩
  let L₀ := MulAction.stabilizer G x₀
  have := finite_fixedPointsNormalizer hW (FiniteFixedOrbits.finite K L₀ hK (hiso x₀))
  let f : G ⧸ L₀ → Subgroup G := fun q ↦ MulAction.stabilizer G q
  refine (Set.toFinite ((fun q : fixedPointsNormalizer K L₀ ↦ f q) '' univ)).subset ?_
  rintro _ ⟨x, hx, hKx, rfl⟩
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hx.symm
  have h2 : f (g : G ⧸ L₀) = MulAction.stabilizer G x := by
    rw [← hg]
    ext l
    rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_coe,
      eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc]
    rfl
  refine ⟨⟨(g : G ⧸ L₀), fun k hk ↦ ?_⟩, trivial, h2⟩
  exact MulAction.mem_stabilizer_iff.1 (h2.ge (hKx hk))

end Finite

/-! ### The action of `WK` on `V^K` -/

section Action

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] (K : Subgroup G)

/-- An element of the normalizer of `K` maps `V^K` to `V^K`. -/
theorem normalizer_smul_mem_repFixed {K : Subgroup G} {n : G}
    (hn : n ∈ Subgroup.normalizer (K : Set G)) {v : V} (hv : v ∈ repFixed V K) :
    n • v ∈ repFixed V K := by
  intro k hk
  have h1 : n⁻¹ * k * n ∈ K := (Subgroup.mem_normalizer_iff''.1 hn k).1 hk
  have h2 : k • n • v = n • (n⁻¹ * k * n) • v := by
    rw [smul_smul, smul_smul]
    congr 1
    group
  rw [h2, hv _ h1]

/-- **The linear action of `WK` on `V^K`.** -/
instance weylRepFixedAction : DistribMulAction (NormalizerQuotient K) (repFixed V K) where
  smul w v := Quotient.liftOn' w
    (fun n ↦ ⟨(n : G) • (v : V), normalizer_smul_mem_repFixed n.2 v.2⟩) fun n n' hnn ↦ by
      have hk : ((n : G)⁻¹ * n' : G) ∈ K :=
        Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hnn)
      refine Subtype.ext ?_
      change (n : G) • (v : V) = (n' : G) • (v : V)
      rw [eq_comm, ← inv_smul_eq_iff, smul_smul]
      exact v.2 _ hk
  one_smul v := Subtype.ext (one_smul G (v : V))
  mul_smul w w' v := by
    induction w using QuotientGroup.induction_on with | H n =>
    induction w' using QuotientGroup.induction_on with | H n' =>
    exact Subtype.ext (mul_smul (n : G) (n' : G) (v : V))
  smul_zero w := by
    induction w using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (smul_zero (n : G))
  smul_add w v v' := by
    induction w using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (smul_add (n : G) _ _)

variable {K}

theorem coe_weylRepFixedAction_smul (n : Subgroup.normalizer (K : Set G)) (v : repFixed V K) :
    (((n : NormalizerQuotient K) • v : repFixed V K) : V) = (n : G) • (v : V) := rfl

instance continuousConstSMul_weylRepFixedAction [ContinuousConstSMul G V] :
    ContinuousConstSMul (NormalizerQuotient K) (repFixed V K) where
  continuous_const_smul w := by
    induction w using QuotientGroup.induction_on with | H n =>
    exact ((continuous_const_smul (n : G)).comp continuous_subtype_val).subtype_mk _

instance smulCommClass_weylRepFixedAction :
    SMulCommClass (NormalizerQuotient K) ℝ (repFixed V K) where
  smul_comm w c v := by
    induction w using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (smul_comm (n : G) c (v : V))

/-- The homeomorphism `S^{V^K} ≅ (S^V)^K` is `WK`-equivariant. -/
theorem onePointFixedHomeomorph_weyl_smul [FiniteDimensional ℝ V] (w : NormalizerQuotient K)
    (z : OnePoint (repFixed V K)) :
    onePointFixedHomeomorph K (w • z) = w • onePointFixedHomeomorph K z := by
  induction w using QuotientGroup.induction_on with | H n =>
  refine Subtype.ext ?_
  cases z with
  | infty => rfl
  | coe v => rfl

theorem coe_onePointFixedHomeomorph_coe [FiniteDimensional ℝ V] (v : repFixed V K) :
    ((onePointFixedHomeomorph K (v : OnePoint (repFixed V K)) :
      MulAction.fixedPoints K (OnePoint V)) : OnePoint V) = ((v : V) : OnePoint V) := rfl

end Action

/-! ### The relative complex -/

section Arrangement

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The subspace `A` of `S^V` meets `V` in the union of the finite set `𝒮` of linear subspaces. The
point `∞` may belong to `A` or not. -/
structure IsSubspaceArrangement (A : Set (OnePoint V)) (𝒮 : Set (Submodule ℝ V)) : Prop where
  finite : 𝒮.Finite
  coe_mem_iff : ∀ v : V, (v : OnePoint V) ∈ A ↔ ∃ F ∈ 𝒮, v ∈ F

/-- The empty set is an arrangement without linear subspaces. -/
theorem isSubspaceArrangement_empty : IsSubspaceArrangement (∅ : Set (OnePoint V)) ∅ :=
  ⟨finite_empty, fun v ↦ by simp⟩

/-- The set `{∞}` is an arrangement without linear subspaces. -/
theorem isSubspaceArrangement_infty : IsSubspaceArrangement ({∞} : Set (OnePoint V)) ∅ :=
  ⟨finite_empty, fun v ↦ by simp⟩

/-- The sphere `S^U` of a linear subspace `U` of `V`. -/
theorem isSubspaceArrangement_subspace (U : Submodule ℝ V) :
    IsSubspaceArrangement (insert ∞ ((↑) '' (U : Set V)) : Set (OnePoint V)) {U} :=
  ⟨finite_singleton U, fun v ↦ by simp⟩

end Arrangement

section Pair

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- The points of `(S^V)^K` which belong to `A` or have an isotropy group larger than `K`. -/
def fixedSphereSingularPart (K : Subgroup G) (A : Set (OnePoint V)) :
    Set (MulAction.fixedPoints K (OnePoint V)) :=
  {y | (y : OnePoint V) ∈ A ∨ MulAction.stabilizer G (y : OnePoint V) ≠ K}

/-- **The fixed point sphere `(S^V)^K` as a relative complex for finite `WK`.** Let `V` be a
representation of the compact Lie group `G`, `K` a closed subgroup with finite `WK`, and `A` a
closed invariant subspace of `S^V` for which `A ∩ V` is the union of the finite set `𝒮` of linear
subspaces. Let `D` consist of the points of `(S^V)^K` which lie in `A` or have an isotropy group
larger than `K`. Then `((S^V)^K, D)` is a finite relative `WK`-complex of dimension at most
`dim V^K`, and `WK` acts freely outside `D`. If the dimensions of `F ∩ V^K` for `F ∈ 𝒮` and of the
spaces `V^L`, `L` an isotropy group with `K < L`, are less than `q`, `q > 0`, then
`H^q(D; ℤ) = 0`. -/
theorem exists_weylComplex_onePoint (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K))
    {A : Set (OnePoint V)} (hA : IsClosed A) (hAG : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    {𝒮 : Set (Submodule ℝ V)} (h𝒮 : IsSubspaceArrangement A 𝒮) :
    ∃ C : RelGCWComplex.{0, 0} (NormalizerQuotient K)
        (univ : Set (MulAction.fixedPoints K (OnePoint V))) (fixedSphereSingularPart K A),
      Finite (Σ n, C.cell n) ∧ univ ⊆ C.skeletonLT (finrank ℝ (repFixed V K) + 1) ∧
      (∀ y ∉ fixedSphereSingularPart K A, MulAction.stabilizer (NormalizerQuotient K) y = ⊥) ∧
      ∀ q, 0 < q → (∀ F ∈ 𝒮, finrank ℝ (F ⊓ repFixed V K : Submodule ℝ V) < q) →
        (∀ v ∈ repFixed V K, MulAction.stabilizer G v ≠ K →
          finrank ℝ (repFixed V (MulAction.stabilizer G v)) < q) →
        IsZero (integralCohomology (fixedSphereSingularPart K A) q) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have := discreteTopology_normalizerQuotient hK
  have hM := isGENR_onePoint G V
  let ℒ : Set (Subgroup G) :=
    {L | ∃ x ∈ MulAction.fixedPoints K (OnePoint V), MulAction.stabilizer G x = L}
  have hℒ : ℒ.Finite := finite_isotropyGroups_fixedPoints hK hW
    (fun x ↦ isClosed_stabilizer_of_continuousSMul x) (hM.finite_range_orbitTypeOf hG)
  have := hℒ.to_subtype
  have := h𝒮.finite.to_subtype
  let E := repFixed V K
  let S : ℒ ⊕ 𝒮 → Submodule ℝ E :=
    Sum.elim (fun L ↦ (repFixed V L.1).comap E.subtype) fun F ↦ F.1.comap E.subtype
  let e := onePointFixedHomeomorph (V := V) K
  let D' : Set (OnePoint E) := e ⁻¹' fixedSphereSingularPart K A
  have hfix (v : E) : ((v : V) : OnePoint V) ∈ MulAction.fixedPoints K (OnePoint V) :=
    (e (v : OnePoint E)).2
  -- the isotropy group of `v` is determined by the subspaces `V^L` which contain `v`
  have hstab (v w : E) (h : ∀ i, v ∈ S i ↔ w ∈ S i) :
      MulAction.stabilizer G (v : V) = MulAction.stabilizer G (w : V) := by
    have key : ∀ v w : E, (∀ i, v ∈ S i ↔ w ∈ S i) →
        MulAction.stabilizer G (v : V) ≤ MulAction.stabilizer G (w : V) := by
      intro v w h g hg
      have h1 := (h (.inl ⟨MulAction.stabilizer G (v : V), _, hfix v, stabilizer_onePoint_coe _⟩)).1
        (show (v : V) ∈ repFixed V _ from fun l hl ↦ hl)
      exact h1 g hg
    exact le_antisymm (key v w h) (key w v fun i ↦ (h i).symm)
  have hDcl : IsClosed (fixedSphereSingularPart K A) := by
    have h1 : fixedSphereSingularPart K A = (Subtype.val ⁻¹' A) ∪ ⋃ L ∈ {L ∈ ℒ | L ≠ K},
        {y : MulAction.fixedPoints K (OnePoint V) | ∀ l ∈ L, l • (y : OnePoint V) = y} := by
      ext y
      refine or_congr Iff.rfl ⟨fun hy ↦ mem_iUnion₂.2 ⟨_, ⟨⟨y, y.2, rfl⟩, hy⟩, fun l hl ↦ hl⟩,
        fun hy ↦ ?_⟩
      obtain ⟨L, ⟨⟨x, hx, rfl⟩, hLK⟩, hy⟩ := mem_iUnion₂.1 hy
      intro hyK
      exact hLK (le_antisymm (fun l hl ↦ hyK.le (hy l hl)) fun k hk ↦ hx ⟨k, hk⟩)
    rw [h1]
    refine (hA.preimage continuous_subtype_val).union
      ((hℒ.subset (sep_subset _ _)).isClosed_biUnion fun L _ ↦ ?_)
    simp only [ofPred_forall]
    exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_subtype_val
  have hDinv (w : NormalizerQuotient K) (y : MulAction.fixedPoints K (OnePoint V))
      (hy : y ∈ fixedSphereSingularPart K A) : w • y ∈ fixedSphereSingularPart K A := by
    induction w using QuotientGroup.induction_on with | H n =>
    refine hy.imp (hAG n _) fun h1 h2 ↦ h1 ?_
    have h3 : MulAction.stabilizer G ((n : G) • (y : OnePoint V)) = K := h2
    have h4 := MulAction.stabilizer_smul_eq_stabilizer_map_conj (n : G)⁻¹
      ((n : G) • (y : OnePoint V))
    rw [inv_smul_smul, h3] at h4
    rw [h4]
    exact map_conj_eq_of_mem_normalizer (inv_mem n.2)
  obtain ⟨C, hC1, hC2⟩ := RepSphere.exists_relGCWComplex_subspaces
    (G := NormalizerQuotient K) (V := E) S (D := D') (hDcl.preimage e.continuous)
    (fun w x hx ↦ by
      change e (w • x) ∈ fixedSphereSingularPart K A
      rw [onePointFixedHomeomorph_weyl_smul]
      exact hDinv w _ hx) (fun v w h hv ↦ by
      rcases hv with hv | hv
      · obtain ⟨F, hF, hvF⟩ := (h𝒮.coe_mem_iff _).1 hv
        exact .inl ((h𝒮.coe_mem_iff _).2 ⟨F, hF, (h (.inr ⟨F, hF⟩)).1 hvF⟩)
      · refine .inr fun h1 ↦ hv (Eq.trans ?_ h1)
        change MulAction.stabilizer G (((v : V) : OnePoint V)) =
          MulAction.stabilizer G ((w : V) : OnePoint V)
        rw [stabilizer_onePoint_coe, stabilizer_onePoint_coe, hstab v w h])
  have he' : ∀ (w : NormalizerQuotient K) y, e.symm (w • y) = w • e.symm y := fun w y ↦ by
    rw [e.symm_apply_eq, onePointFixedHomeomorph_weyl_smul, e.apply_symm_apply]
  let C' := (C.preimageHomeomorph e.symm he').copy (C' := univ) (D' := fixedSphereSingularPart K A)
    preimage_univ.symm (ext fun y ↦ by
      change y ∈ fixedSphereSingularPart K A ↔ e (e.symm y) ∈ fixedSphereSingularPart K A
      rw [e.apply_symm_apply])
  have : CompactSpace (MulAction.fixedPoints K (OnePoint V)) := e.compactSpace
  refine ⟨C', C'.finite_cells_of_compactSpace, fun y _ ↦ hC1 (mem_univ (e.symm y)),
    fun y hy ↦ ?_, fun q hq h1 h2 ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := not_or.1 hy
    rw [eq_bot_iff]
    intro w hw
    induction w using QuotientGroup.induction_on with | H n =>
    have h3 : (n : G) • (y : OnePoint V) = y := congrArg Subtype.val hw
    have h4 : (n : G) ∈ K := (not_not.1 h2).le h3
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 h4)
  · have h3 (F : Submodule ℝ V) : finrank ℝ (F.comap E.subtype) =
        finrank ℝ (F ⊓ E : Submodule ℝ V) := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
    have h4 : IsZero (integralCohomology D' q) := by
      refine hC2 q hq fun v hv ↦ ?_
      rcases hv with hv | hv
      · obtain ⟨F, hF, hvF⟩ := (h𝒮.coe_mem_iff _).1 hv
        exact ⟨.inr ⟨F, hF⟩, hvF, (h3 F).trans_lt (h1 F hF)⟩
      · have h5 : MulAction.stabilizer G ((v : V) : OnePoint V) =
          MulAction.stabilizer G (v : V) := stabilizer_onePoint_coe _
        refine ⟨.inl ⟨MulAction.stabilizer G (v : V), _, hfix v, h5⟩, fun l hl ↦ hl, ?_⟩
        refine (h3 _).trans_lt (lt_of_le_of_lt (Submodule.finrank_mono inf_le_left)
          (h2 v v.2 fun h6 ↦ hv (h5.trans h6)))
    let i : TopCat.of D' ≅ TopCat.of (fixedSphereSingularPart K A) :=
      TopCat.isoOfHomeo (e.subtype fun _ ↦ Iff.rfl)
    exact h4.of_iso ((singularCohomologyFunctor Fundamental.Z ℤ Fundamental.Z q).mapIso i.op)

end Pair

end TopComb
