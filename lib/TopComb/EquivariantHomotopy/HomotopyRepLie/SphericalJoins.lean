module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinOrbitTypes
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ContinuousDimension
public import TopComb.EquivariantHomotopy.HomotopyRepLie.JoinRetracts
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ProductDimension
import TopComb.AntipodalCoincidence.OddDegree
import TopComb.Dimension.RetractExtension
import TopComb.Dimension.Sphere
import TopComb.EquivariantRetracts.FiniteComplex
import TopComb.EquivariantRetracts.StrataExtension.LinearSubspaces

/-!
# Joins of spaces with spherical fixed sets

Let `G` be a compact Lie group.

* `HomotopySphere.HasIndex.le_of_hasCoveringDimLT`: a space of the homotopy type of the sphere
  `S^{n - 1}` does not have covering dimension less than `n - 1`;
* `hasCoveringDimLT_pairJoin`: `dim (X * Y) ≤ dim X + dim Y + 1` for compact metrizable spaces;
* `HomotopyRep.SphericalSpace.join`: the join of compact metrizable `G`-spaces with spherical fixed
  sets has spherical fixed sets, and the dimension functions add;
* `HomotopyRep.retractRepTypes`: the `G`-homotopy types of the compact `G`-ENRs with spherical fixed
  sets are closed under joins. They contain the types of the linear spheres and of the finite
  homotopy representations, and each of them is the type of a `G`-complex.

These are forms of T. tom Dieck, *Transformation Groups*, II (10.4) and (10.7), for compact Lie
groups. The join is the space itself and not a complex chosen in its homotopy type.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace unitInterval
open ContinuousMap (HomotopyEquiv)

namespace TopComb

universe u v w

/-! ### Covering dimension of homotopy spheres and of joins -/

namespace HomotopySphere

/-- **The dimension of a homotopy sphere from below.** A paracompact Hausdorff space of covering
dimension less than `k` does not have the homotopy type of `S^{n - 1}` for `k < n`: otherwise the
equivalence to the sphere would be homotopic to a constant map, by the extension theorem. -/
theorem HasIndex.le_of_hasCoveringDimLT {A : Type*} [TopologicalSpace A] [ParacompactSpace A]
    [T2Space A] {n k : ℕ} (hA : HasIndex A n) (hk : HasCoveringDimLT A k) : n ≤ k := by
  by_contra! hlt
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rcases k with - | k
  · exact absurd (hA.zero_iff.2 (hasCoveringDimLT_zero_iff.1 hk)) (Nat.succ_ne_zero n)
  obtain ⟨e⟩ := hA
  have hdim : HasCoveringDimLE (A × I) n :=
    (HasCoveringDimLE.prod_Icc_of_paracompact (hk : HasCoveringDimLE A k) 0 1).mono (by lia)
  obtain ⟨c⟩ := nonempty_model n
  -- the map which is `e` at `0` and constant at `1`
  let S : Set (A × I) := {p | p.2 = 0 ∨ p.2 = 1}
  have hS : IsClosed S :=
    (isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  have h0 : IsClopen {p : S | p.1.2 = 0} := by
    refine ⟨isClosed_eq (by fun_prop) continuous_const, ?_⟩
    have : {p : S | p.1.2 = 0} = {p : S | p.1.2 ≠ 1} := by
      ext p
      exact ⟨fun h h' ↦ zero_ne_one ((show p.1.2 = 0 from h).symm.trans h'), p.2.resolve_right⟩
    rw [this]
    exact isOpen_ne_fun (by fun_prop) continuous_const
  classical
  let φ : C(S, Model (n + 1)) := ⟨fun p ↦ if p.1.2 = 0 then e p.1.1 else c,
    continuous_if (fun p hp ↦ by simp [h0.frontier_eq] at hp)
      (by fun_prop) continuousOn_const⟩
  obtain ⟨F, hF⟩ := exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hdim
    (isEuclideanNeighborhoodRetract_sphere _ (by simp)) (isConnBelow_sphere_of_finrank (by simp))
    hS φ
  have h1 : e.toFun.Homotopic (ContinuousMap.const A c) := by
    refine ⟨⟨F.comp ContinuousMap.prodSwap, fun x ↦ ?_, fun x ↦ ?_⟩⟩
    · exact (hF ⟨(x, 0), .inl rfl⟩).trans (ite_eq_left rfl)
    · exact (hF ⟨(x, 1), .inr rfl⟩).trans (ite_eq_right one_ne_zero)
  have h2 : (ContinuousMap.id (Model (n + 1))).Nullhomotopic :=
    ⟨c, e.right_inv.symm.trans (h1.comp (.refl e.invFun))⟩
  exact AntipodalCoincidence.not_nullhomotopic_of_odd (n := n) (.id _) (fun _ ↦ rfl) h2

/-- A homotopy `(n - 1)`-sphere of covering dimension at most `n - 1` has covering dimension
`n - 1`. -/
theorem HasIndex.hasExpectedDimension {A : Type*} [TopologicalSpace A] [ParacompactSpace A]
    [T2Space A] {n : ℕ} (hA : HasIndex A n) (hk : HasCoveringDimLT A n) :
    HasExpectedDimension A n :=
  hasExpectedDimension_iff.2 ⟨hk, fun _ hlt h ↦ not_lt.2 (hA.le_of_hasCoveringDimLT h) hlt⟩

end HomotopySphere

/-- **The dimension of a join.** If the compact metrizable spaces `X` and `Y` have dimension less
than `m` and `n`, their join has dimension less than `m + n`. -/
theorem hasCoveringDimLT_pairJoin {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] {m n : ℕ}
    (hX : HasCoveringDimLT X m) (hY : HasCoveringDimLT Y n) :
    HasCoveringDimLT (PairJoin X Y) (m + n) := by
  rcases m with - | m
  · have := hasCoveringDimLT_zero_iff.1 hX
    rw [zero_add]
    exact (((PairJoin.comm X Y).trans (PairJoin.emptyRight Y X)).hasCoveringDimLT n).2 hY
  rcases n with - | n
  · have := hasCoveringDimLT_zero_iff.1 hY
    exact ((PairJoin.emptyRight X Y).hasCoveringDimLT _).2 hX
  -- the closed subspaces `1/(k+2) ≤ t ≤ 1 - 1/(k+2)`, `t = 0` and `t = 1`
  let F : Option (Option ℕ) → Set (PairJoin X Y) := fun k ↦ k.elim {p | p.wt = 0} fun k ↦
    k.elim {p | p.wt = 1} fun k ↦ {p | (1 : ℝ) / (k + 2) ≤ p.wt ∧ (p.wt : ℝ) ≤ 1 - 1 / (k + 2)}
  have hw : Continuous fun p : PairJoin X Y ↦ (p.wt : ℝ) :=
    continuous_subtype_val.comp PairJoin.continuous_wt
  have hF : ∀ k, IsClosed (F k)
    | none => isClosed_eq PairJoin.continuous_wt continuous_const
    | some none => isClosed_eq PairJoin.continuous_wt continuous_const
    | some (some _) => (isClosed_le continuous_const hw).inter (isClosed_le hw continuous_const)
  refine hasCoveringDimLT_of_countable_isClosed_cover hF (eq_univ_of_forall fun p ↦ ?_) ?_
  · rcases eq_or_ne p.wt 0 with h0 | h0
    · exact mem_iUnion.2 ⟨none, h0⟩
    rcases eq_or_ne p.wt 1 with h1 | h1
    · exact mem_iUnion.2 ⟨some none, h1⟩
    have h2 : (0 : ℝ) < p.wt := unitInterval.pos_iff_ne_zero.2 h0
    have h3 : (p.wt : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min h2 (sub_pos.2 h3))
    have h4 : (1 : ℝ) / (k + 2) ≤ 1 / (k + 1) := by gcongr; norm_num
    refine mem_iUnion.2 ⟨some (some k), ?_, ?_⟩
    · exact h4.trans (hk.le.trans (min_le_left _ _))
    · linarith [h4.trans (hk.le.trans (min_le_right _ _))]
  · rintro (_ | _ | k)
    · let f : F none → Y := fun p ↦ p.1.snd ((show p.1.wt = 0 from p.2).trans_lt zero_lt_one)
      have hf : Continuous f := PairJoin.snd_comp continuous_subtype_val _
      have : CompactSpace (F none) := isCompact_iff_compactSpace.1 (hF none).isCompact
      refine ((hf.isClosedEmbedding fun p q hpq ↦ Subtype.ext ?_).hasCoveringDimLT hY).mono
        (by lia)
      refine PairJoin.ext ((show p.1.wt = 0 from p.2).trans (show q.1.wt = 0 from q.2).symm)
        (fun h _ ↦ absurd (show p.1.wt = 0 from p.2) h.ne') fun _ _ ↦ hpq
    · let f : F (some none) → X := fun p ↦
        p.1.fst (zero_lt_one.trans_eq (show p.1.wt = 1 from p.2).symm)
      have hf : Continuous f := PairJoin.fst_comp continuous_subtype_val _
      have : CompactSpace (F (some none)) := isCompact_iff_compactSpace.1 (hF _).isCompact
      refine ((hf.isClosedEmbedding fun p q hpq ↦ Subtype.ext ?_).hasCoveringDimLT hX).mono
        (by lia)
      refine PairJoin.ext ((show p.1.wt = 1 from p.2).trans (show q.1.wt = 1 from q.2).symm)
        (fun _ _ ↦ hpq) fun h _ ↦ absurd (show p.1.wt = 1 from p.2) h.ne
    · have hpos : (0 : ℝ) < 1 / (k + 2) := by positivity
      have h0 (p : F (some (some k))) : 0 < p.1.wt := hpos.trans_le p.2.1
      have h1 (p : F (some (some k))) : p.1.wt < 1 :=
        show (p.1.wt : ℝ) < 1 from p.2.2.trans_lt (by linarith)
      let f : F (some (some k)) → (X × Y) × I := fun p ↦ ((p.1.fst (h0 p), p.1.snd (h1 p)), p.1.wt)
      have hf : Continuous f :=
        ((PairJoin.fst_comp continuous_subtype_val _).prodMk
          (PairJoin.snd_comp continuous_subtype_val _)).prodMk
          (PairJoin.wt_comp continuous_subtype_val)
      have : CompactSpace (F (some (some k))) := isCompact_iff_compactSpace.1 (hF _).isCompact
      have h2 : HasCoveringDimLE ((X × Y) × I) (m + n + 1) :=
        HasCoveringDimLE.prod_Icc_of_paracompact (hasCoveringDimLE_prod hX hY) 0 1
      refine ((hf.isClosedEmbedding fun p q hpq ↦ Subtype.ext ?_).hasCoveringDimLT h2).mono
        (by lia)
      have h3 := Prod.ext_iff.1 hpq
      have h4 := Prod.ext_iff.1 h3.1
      exact PairJoin.ext h3.2 (fun _ _ ↦ h4.1) fun _ _ ↦ h4.2

/-! ### Joins of spaces with spherical fixed sets -/

namespace HomotopyRep

open HomotopySphere GHType

section Join

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type v} {Y : Type w} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] {d d' : Subgroup G → ℕ}

/-- **Joins** (tom Dieck, II (10.4), (10.5)). The join of two compact metrizable `G`-spaces with
spherical fixed sets, `G` a compact Lie group, has spherical fixed sets, and its dimension function
is the sum. -/
theorem SphericalSpace.join (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompactSpace X]
    [MetrizableSpace X] [CompactSpace Y] [MetrizableSpace Y] (hX : SphericalSpace X d)
    (hY : SphericalSpace Y d') : SphericalSpace (PairJoin X Y) (d + d') := by
  have := hX.continuous
  have := hY.continuous
  have hs (H : Subgroup G) : HasIndex (fixedPoints H (PairJoin X Y)) (d H + d' H) :=
    ⟨(PairJoin.fixed H).toHomotopyEquiv.trans ((hX.spheres H).join (hY.spheres H)).some⟩
  refine ⟨inferInstance, inferInstance, inferInstance, PairJoin.finite_orbitTypes_of_lie hG
    hX.isClosed_stabilizer hY.isClosed_stabilizer hX.orbitTypes hY.orbitTypes, hs, fun H ↦ ?_⟩
  have : CompactSpace (fixedPoints H X) :=
    isCompact_iff_compactSpace.1 (hX.isClosed_fixedPoints H).isCompact
  have : CompactSpace (fixedPoints H Y) :=
    isCompact_iff_compactSpace.1 (hY.isClosed_fixedPoints H).isCompact
  have h1 := hasCoveringDimLT_pairJoin (hX.hasCoveringDimLT H) (hY.hasCoveringDimLT H)
  have h2 := ((PairJoin.fixed (X := X) (Y := Y) H).hasCoveringDimLT _).2 h1
  have : CompactSpace (fixedPoints H (PairJoin X Y)) := (PairJoin.fixed H).symm.compactSpace
  exact (hs H).hasExpectedDimension h2

end Join

/-- Having spherical fixed sets is invariant under equivariant homeomorphisms. -/
theorem SphericalSpace.of_homeomorph {G : Type*} [Group G] [TopologicalSpace G] {X Y : Type*}
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}
    (h : SphericalSpace X d) (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    SphericalSpace Y d := by
  have := h.continuous
  have := h.t2
  have := h.paracompact
  have hst (x : X) : stabilizer G (e x) = stabilizer G x := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he, e.injective.eq_iff]
  let f (H : Subgroup G) : fixedPoints H X ≃ₜ fixedPoints H Y := e.subtype fun x ↦ by
    rw [mem_fixedPoints_iff_le_stabilizer, mem_fixedPoints_iff_le_stabilizer, hst]
  refine ⟨⟨?_⟩, e.symm.isEmbedding.t2Space, e.symm.isClosedEmbedding.paracompactSpace,
    h.orbitTypes.subset ?_, fun H ↦ ⟨(f H).symm.toHomotopyEquiv.trans (h.spheres H).some⟩,
    fun H ↦ ?_⟩
  · have h1 : Continuous fun p : G × Y ↦ e (p.1 • e.symm p.2) := by fun_prop
    exact h1.congr fun p ↦ by rw [he, e.apply_symm_apply]
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.symm y, congrArg OrbitType.mk ?_⟩
    rw [← hst, e.apply_symm_apply]
  · rw [hasExpectedDimension_iff]
    simpa only [(f H).hasCoveringDimLT] using hasExpectedDimension_iff.1 (h.dimension H)

section Types

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Compact retracts with spherical fixed sets.** The `G`-homotopy types of the compact `G`-ENRs
all of whose fixed sets are homotopy spheres of the corresponding dimension. For a compact Lie group
they form a monoid under the join (compare tom Dieck, II (10.7)). -/
def retractRepTypes (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : AddSubmonoid (GHType G) :=
  typesOf G (fun (X : GSpaceCat G) d ↦ CompactSpace X ∧ IsGENR G X ∧ SphericalSpace X d)
    ⟨inferInstanceAs (CompactSpace PEmpty), .inl (inferInstanceAs (IsEmpty PEmpty)), by
      have hE (H : Subgroup G) : IsEmpty (fixedPoints H PEmpty.{u + 1}) := inferInstance
      refine ⟨inferInstanceAs (ContinuousSMul G PEmpty), inferInstanceAs (T2Space PEmpty),
        inferInstanceAs (ParacompactSpace PEmpty), ?_, fun H ↦ ?_, hE⟩
      · rw [range_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty))]
        exact finite_empty
      · have := hE H
        have := HomotopySphere.empty_model
        exact ⟨(Homeomorph.empty : fixedPoints H PEmpty ≃ₜ Model 0).toHomotopyEquiv⟩⟩
    fun X Y d d' ⟨hXc, hX, hXs⟩ ⟨hYc, hY, hYs⟩ ↦ by
      have := hX.isENR.metrizableSpace
      have := hY.isENR.metrizableSpace
      have := hXs.continuous
      have := hYs.continuous
      exact ⟨⟨PairJoin X Y⟩, .refl G _, inferInstanceAs (CompactSpace (PairJoin X Y)),
        hX.pairJoin hG hY, hXs.join hG hYs⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

/-- The type of a compact `G`-ENR with spherical fixed sets lies in the monoid of these types. -/
theorem mk_mem_retractRepTypes {X : GSpaceCat.{u} G} [CompactSpace X] {d : Subgroup G → ℕ}
    (hX : IsGENR G X) (h : SphericalSpace X d) : mk (G := G) X ∈ retractRepTypes hG :=
  ⟨X, d, rfl, inferInstance, hX, h⟩

/-- The types of the compact `G`-ENRs with spherical fixed sets have continuous dimension functions,
so that `Dim` with values in `C(ψ(G), ℤ)` is defined on the group of these types. -/
theorem retractRepTypes_le_continuousTypes [IsTopologicalGroup G] :
    retractRepTypes hG ≤ continuousTypes G := by
  rintro _ ⟨X, d, rfl, -, -, h⟩
  have := h.t2
  have ha : mk (G := G) X ∈ sphereTypes G := ⟨X, d, rfl, h.hasDimensions⟩
  exact mem_continuousTypes.2
    ⟨ha, isLocallyConstant_dimension hG h.hasDimensions h.orbitTypes ha⟩

omit [CompactSpace G] in
/-- **The dimension function of a space with spherical fixed sets** as an element of `C(ψ(G), ℤ)`
(tom Dieck, II (10.3), (10.9)), for a compact Lie group `G`. -/
theorem SphericalSpace.exists_continuousMap [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : GSpaceCat.{u} G} {d : Subgroup G → ℕ}
    (h : SphericalSpace X d) :
    ∃ D : C(SubgroupClassSpace G, ℤ), ∀ H : SubgroupSpace G, D (.mk H) = d H.toSubgroup := by
  have := h.t2
  have ha : GHType.mk (G := G) X ∈ sphereTypes G := ⟨X, d, rfl, h.hasDimensions⟩
  exact ⟨⟨_, (isLocallyConstant_dimension hG h.hasDimensions h.orbitTypes ha).continuous⟩,
    dimension_mk ha h.hasDimensions⟩

/-- Every type in `retractRepTypes` is the type of a `G`-complex. -/
theorem exists_complex_of_mem_retractRepTypes {a : GHType G} (ha : a ∈ retractRepTypes hG) :
    ∃ Z : GSpaceCat.{u} G, mk (G := G) Z = a ∧ Nonempty (GCWComplex G (univ : Set Z)) := by
  obtain ⟨X, d, rfl, -, h, -⟩ := ha
  obtain ⟨Z, _, _, _, K, e⟩ := h.hasComplexType hG
  exact ⟨⟨Z⟩, mk_eq_mk.2 e.symm, ⟨K⟩⟩

/-- **Finite homotopy representations.** The type of a homotopy representation which is a finite
`G`-complex lies in `retractRepTypes`. Hence the join of two finite homotopy representations is a
compact `G`-ENR with spherical fixed sets. -/
theorem Geometric.mk_mem_retractRepTypes {X : GSpaceCat.{u} G} {d : Subgroup G → ℕ}
    (h : Geometric X d) (K : GCWComplex G (univ : Set X)) [Finite K.Cells] :
    GHType.mk (G := G) X ∈ retractRepTypes hG := by
  have := hG.isTopologicalGroup
  have := h.continuous
  have : T2Space X := Lashof.t2_of_complex K
  obtain ⟨_, -⟩ := K.compactSpace_metrizableSpace_of_finite hG
  exact HomotopyRep.mk_mem_retractRepTypes hG (K.isGENR_of_finite hG) h.spherical

/-- **Linear spheres.** The types of the unit spheres of orthogonal representations lie in
`retractRepTypes`. -/
theorem linearTypes_le_retractRepTypes : linearTypes G ≤ retractRepTypes hG := by
  have := hG.isTopologicalGroup
  rintro _ ⟨V, _, _, _, ρ, hρ, rfl⟩
  let _ : DistribMulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl
      smul_zero := fun g => (ρ g).map_zero
      smul_add := fun g => (ρ g).map_add }
  have : SMulCommClass G ℝ V := ⟨fun g c v => (ρ g).map_smul c v⟩
  have : ContinuousSMul G V := ⟨hρ.out⟩
  have h : IsLinearIsometricAction G V :=
    ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩
  have hS := sphericalSpace_linear hG h smul_add
  have hc : (h.sphere : Set V) = Metric.sphere 0 1 := Set.ext fun v => by
    rw [SetLike.mem_coe, h.mem_sphere_iff, mem_sphere_zero_iff_norm]
  let e : h.sphere ≃ₜ RepSphere ρ := Homeomorph.setCongr hc
  have : CompactSpace (RepSphere ρ) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact ⟨⟨RepSphere ρ⟩, _, rfl, this,
    isGENR_unitSphere_of_norm hG (fun g v => (ρ g).norm_map v) (.refl _) fun _ _ => rfl,
    hS.of_homeomorph e fun _ _ => rfl⟩

end Types

end HomotopyRep

end TopComb
