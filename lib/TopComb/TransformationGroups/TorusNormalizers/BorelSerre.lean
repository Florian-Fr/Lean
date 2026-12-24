module

public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Kronecker
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.NoncommCoprod
import TopComb.CompactLie.LieBridge
import TopComb.TransformationGroups.MaximalTori
import TopComb.TransformationGroups.TorusNormalizers.CentralFixedPoints

/-!
# Subgroups of compact Lie groups in the normalizer of a maximal torus

Let `A` be a subgroup of a compact Lie group `G` with a chain `{e} = A_n ⊆ … ⊆ A_0 = A` of normal
subgroups of `A` such that each `A_i / A_{i+1}` is a torus or a finite cyclic group. Then `A` is
contained in the normalizer of a maximal torus of `G` (`exists_isMaximalTorus_le_normalizer`). This
is Proposition IV.(6.13) of T. tom Dieck, *Transformation Groups*, due to A. Borel and J.-P. Serre.

The proof given here works in the Lie algebra of `G`; the group `G` need not be connected. By
induction on `i` there is a torus `S` that is maximal among the tori in the centralizer `Z(A_i)`
and is normalized by `A`. For `i = 0`, every element of `A` centralizes `S`. For the step, there is
`a ∈ A_i` with `Z(A_i) = Z(A_{i+1}) ∩ Z(a)`, a representative of a topological generator of
`A_i / A_{i+1}`. The Lie algebra of `L = Z(A_{i+1}) ∩ Z(S)` is mapped to itself by `Ad(a)`, and the
vectors fixed by `Ad(a)` belong to the Lie algebra of `S`, by the maximality of `S`; so they are
central, and the Lie algebra of `L` is abelian (`lie_eq_zero_of_fixed_central`). The identity
component of `L` is a torus, normalized by `A`, and maximal among the tori in `Z(A_{i+1})`. For
`i = n` it is a maximal torus of `G`.

* `IsTorusOrCyclicFactor K H`: the quotient `H / K` is a torus or a finite cyclic group;
* `IsTorusOrCyclicFactor.exists_generator`: the element `a` of the proof;
* `exists_maximal_isTorus_le_of_inf_centralizer`: the step of the induction;
* `exists_isMaximalTorus_le_normalizer`: the theorem.
-/

public section

noncomputable section

open Set Function TauCeti TauCeti.Lie

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Topological generators of the factors -/

section Factors

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For a normal subgroup `K` of `H`, the quotient `H / K` is a torus, that is, isomorphic as a
topological group to a product of circles, or a finite cyclic group. -/
def IsTorusOrCyclicFactor (K H : Subgroup G) : Prop :=
  ∃ _ : (K.subgroupOf H).Normal,
    (∃ k : ℕ, Nonempty (H ⧸ K.subgroupOf H ≃ₜ* (Fin k → Circle))) ∨
      (Finite (H ⧸ K.subgroupOf H) ∧ IsCyclic (H ⧸ K.subgroupOf H))

/-- A product of circles has an element whose powers are dense. -/
theorem exists_closedZpowers_eq_top_pi_circle (k : ℕ) :
    ∃ t : Fin k → Circle, closedZpowers t = ⊤ := by
  have h : TopologicalGroup.HasNoSmallSubgroups (Fin k → Circle) := by
    obtain ⟨N, hN, h⟩ := exists_nhds_one_forall_eq_bot_pi_circle k
    exact ⟨N, hN, h⟩
  obtain ⟨-, d, cs, hcs⟩ := isFiniteDimRealLieGroup_iff_exists_orthogonal.2
    (hasNoSmallSubgroups_iff_exists_orthogonal.1 h)
  have : LieGroup (𝓡 d) ∞ (Fin k → Circle) := hcs
  exact exists_closedZpowers_eq_top (𝓡 d) (G := Fin k → Circle)

/-- If `H / K` is a torus or a finite cyclic group, then there is `a ∈ H` such that every closed
subgroup of the ambient group that contains `K` and `a` contains `H`. -/
theorem IsTorusOrCyclicFactor.exists_generator {K H : Subgroup G}
    (h : IsTorusOrCyclicFactor K H) :
    ∃ a ∈ H, ∀ C : Subgroup G, IsClosed (C : Set G) → K ≤ C → a ∈ C → H ≤ C := by
  obtain ⟨hn, h⟩ := h
  let N := K.subgroupOf H
  -- A generator of the quotient.
  obtain ⟨q, hq⟩ : ∃ q : H ⧸ N, ∀ D : Subgroup (H ⧸ N), IsClosed (D : Set (H ⧸ N)) →
      q ∈ D → D = ⊤ := by
    rcases h with ⟨k, ⟨e⟩⟩ | ⟨-, hc⟩
    · obtain ⟨t, ht⟩ := exists_closedZpowers_eq_top_pi_circle k
      refine ⟨e.symm t, fun D hD hqD ↦ ?_⟩
      have h1 : IsClosed ((D.comap (e.symm : (Fin k → Circle) →* H ⧸ N) :
          Subgroup (Fin k → Circle)) : Set (Fin k → Circle)) := hD.preimage e.symm.continuous
      have hqD' : t ∈ D.comap (e.symm : (Fin k → Circle) →* H ⧸ N) := hqD
      have h2 : closedZpowers t ≤ D.comap (e.symm : (Fin k → Circle) →* H ⧸ N) := by
        rw [closedZpowers_def]
        exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hqD') h1
      rw [ht, top_le_iff] at h2
      refine (Subgroup.eq_top_iff' _).2 fun x ↦ ?_
      have h3 : e x ∈ D.comap (e.symm : (Fin k → Circle) →* H ⧸ N) := h2 ▸ Subgroup.mem_top _
      have h4 : e.symm (e x) ∈ D := h3
      rwa [e.symm_apply_apply] at h4
    · obtain ⟨q, hq⟩ := hc.exists_generator
      exact ⟨q, fun D _ hqD ↦ (Subgroup.eq_top_iff' _).2 fun x ↦
        (Subgroup.zpowers_le.2 hqD) (hq x)⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨a, a.2, fun C hC hKC haC ↦ ?_⟩
  let C' := C.subgroupOf H
  have hNC : N ≤ C' := fun x hx ↦ hKC hx
  let D := C'.map (QuotientGroup.mk' N)
  have hcomap : D.comap (QuotientGroup.mk' N) = C' := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]
    exact hNC
  have hD : IsClosed (D : Set (H ⧸ N)) := by
    refine (QuotientGroup.isQuotientMap_mk (N := N)).isClosed_preimage.1 ?_
    have h1 : ((↑) : H → H ⧸ N) ⁻¹' (D : Set (H ⧸ N)) = (C' : Set H) :=
      congrArg (fun P : Subgroup H ↦ (P : Set H)) hcomap
    rw [h1]
    exact hC.preimage continuous_subtype_val
  have h2 := hq D hD ⟨a, haC, rfl⟩
  intro x hx
  have h3 : (⟨x, hx⟩ : H) ∈ D.comap (QuotientGroup.mk' N) := by
    rw [h2]
    exact Subgroup.mem_top _
  rw [hcomap] at h3
  exact h3

end Factors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-! ### Maximal tori of closed subgroups -/

variable (I) in
include I in
omit [T2Space G] in
/-- A subgroup of a Lie group contains a torus that is maximal among the tori in it. -/
theorem exists_maximal_isTorus_le (C : Subgroup G) :
    ∃ S : Subgroup G, Maximal (fun T ↦ IsTorus T ∧ T ≤ C) S := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨S, ⟨hS, hle⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun T : Subgroup G ↦ IsTorus T ∧ T ≤ C) (lieSubalgebraOfSubgroup (I := I))
      ⟨⊥, isTorus_bot, bot_le⟩
  refine ⟨S, ⟨hS, hle⟩, fun T hT hST ↦ ?_⟩
  rw [hS.eq_of_lieSubalgebraOfSubgroup_eq hT.1 (le_antisymm (lieSubalgebraOfSubgroup_mono hST)
    (hmax hT (lieSubalgebraOfSubgroup_mono hST)))]

variable [CompactSpace G]

/-- If a one-parameter subgroup of the closed subgroup `D` centralizes the torus `S ⊆ D`, then a
torus in `D` contains `S` and the one-parameter subgroup. -/
theorem _root_.TauCeti.Lie.IsTorus.exists_isTorus_le_of_centralizer {S D : Subgroup G}
    (hS : IsTorus S) (hD : IsClosed (D : Set G)) (hSD : S ≤ D) {X : LeftInvariantDerivation I G}
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) (D ⊓ Subgroup.centralizer (S : Set G))) :
    ∃ T : Subgroup G, IsTorus T ∧ T ≤ D ∧ S ≤ T ∧ X ∈ lieSubalgebraOfSubgroup (I := I) T := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hZ : IsClosed (Subgroup.centralizer (S : Set G) : Set G) :=
    Set.isClosed_centralizer (S : Set G)
  rw [mem_lieSubalgebraOfSubgroup (hD.inter hZ)] at hX
  have := hS.isMulCommutative
  have hcomm : ∀ (t : S) (s : Multiplicative ℝ),
      Commute (S.subtype t) (oneParameterSubgroup (I := I) X s) := by
    intro t s
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
    rw [oneParameterSubgroup_apply]
    exact Subgroup.mem_centralizer_iff.mp (hX s).2 t t.2
  let φ : S × Multiplicative ℝ →* G :=
    S.subtype.noncommCoprod (oneParameterSubgroup (I := I) X).toMonoidHom hcomm
  have hφa (p : S × Multiplicative ℝ) :
      φ p = (p.1 : G) * oneParameterSubgroup (I := I) X p.2 := by
    rw [MonoidHom.noncommCoprod_apply, Subgroup.coe_subtype, ContinuousMonoidHom.coe_toMonoidHom,
      MonoidHom.coe_ofClass]
  have hφ : Continuous φ :=
    ((continuous_subtype_val.comp continuous_fst).mul
      ((oneParameterSubgroup (I := I) X).continuous.comp continuous_snd)).congr
        fun p ↦ (hφa p).symm
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS.isConnected
  have : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have : IsMulCommutative φ.range := by
    rw [MonoidHom.range_eq_map]
    infer_instance
  refine ⟨φ.range.topologicalClosure,
    { isCompact := φ.range.isClosed_topologicalClosure.isCompact
      isConnected := by
        rw [Subgroup.topologicalClosure_coe, MonoidHom.coe_range]
        exact (isConnected_range hφ).closure
      isMulCommutative := Subgroup.isMulCommutative_topologicalClosure _ },
    Subgroup.topologicalClosure_minimal _ ?_ hD, fun t ht ↦ ?_,
    mem_lieSubalgebraOfSubgroup_of_forall fun s ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [hφa]
    refine D.mul_mem (hSD p.1.2) ?_
    obtain ⟨s, hs⟩ := Multiplicative.ofAdd.surjective p.2
    rw [← hs, oneParameterSubgroup_apply]
    exact (hX s).1
  · exact Subgroup.le_topologicalClosure _ ⟨(⟨t, ht⟩, 1), by rw [hφa, map_one, mul_one]⟩
  · exact Subgroup.le_topologicalClosure _ ⟨(1, Multiplicative.ofAdd s), by
      rw [hφa, oneParameterSubgroup_apply, Subgroup.coe_one, one_mul]⟩

/-- Let `a` normalize the closed subgroup `L` of the compact Lie group `G`. If the vectors of the
Lie algebra of `L` fixed by `Ad(a)` are central in it, then the Lie algebra of `L` is abelian. -/
theorem lie_eq_zero_of_Ad_fixed_central {L : Subgroup G} {a : G}
    (hL : IsClosed (L : Set G)) (ha : a ∈ Subgroup.normalizer (L : Set G))
    (hfix : ∀ X ∈ lieSubalgebraOfSubgroup (I := I) L, Ad (I := I) a X = X →
      ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) L, ⁅X, Y⁆ = 0) :
    ∀ X ∈ lieSubalgebraOfSubgroup (I := I) L, ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) L,
      ⁅X, Y⁆ = 0 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨B, hsymm, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hinv := lieInvariant_of_isInvariantForm hAd
  let 𝔩 := lieSubalgebraOfSubgroup (I := I) L
  have : FiniteDimensional ℝ 𝔩 := inferInstanceAs (FiniteDimensional ℝ 𝔩.toSubmodule)
  let i : 𝔩 →ₗ[ℝ] LeftInvariantDerivation I G := 𝔩.toSubmodule.subtype
  let B' : LinearMap.BilinForm ℝ 𝔩 := B.compl₁₂ i i
  have hmaps : ∀ X ∈ 𝔩.toSubmodule, Ad (I := I) a X ∈ 𝔩.toSubmodule := fun X hX ↦
    (mem_lieSubalgebraOfSubgroup hL).2
      (lieExp_smul_Ad_mem ha ((mem_lieSubalgebraOfSubgroup hL).1 hX))
  let θ : Module.End ℝ 𝔩 :=
    ((Ad (I := I) a : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G) :
      LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G).restrict hmaps
  intro X hX Y hY
  have h := lie_eq_zero_of_fixed_central (L := 𝔩) (B := B')
    ⟨fun x y ↦ hsymm.eq (x : LeftInvariantDerivation I G) y⟩
    (fun x hx ↦ hpos x fun h ↦ hx (Subtype.ext h)) (fun x y z ↦ hinv x y z) θ
    (fun x y ↦ Subtype.ext (LieEquiv.map_lie (Ad (I := I) a) x y))
    (fun x y ↦ by
      have h1 := hAd.apply a (x : LeftInvariantDerivation I G) y
      simp only [ContRepresentation.toRepresentation_apply,
        continuousAdjointRepresentation_apply] at h1
      exact h1)
    (fun x hx y ↦ Subtype.ext (hfix x x.2 (congrArg Subtype.val hx) y y.2)) ⟨X, hX⟩ ⟨Y, hY⟩
  exact congrArg Subtype.val h

/-! ### The induction step -/

variable (I) in
include I in
/-- **The induction step.** Let `C` be a closed subgroup of the compact Lie group `G`, let `a ∈ G`
normalize `C`, and let `S` be maximal among the tori in `C ∩ Z(a)`. Then there is a torus `T ⊇ S`,
maximal among the tori in `C`, that is normalized by every element normalizing `C` and `S`. -/
theorem exists_maximal_isTorus_le_of_inf_centralizer {C S : Subgroup G} {a : G}
    (hC : IsClosed (C : Set G)) (ha : a ∈ Subgroup.normalizer (C : Set G))
    (hS : Maximal (fun T ↦ IsTorus T ∧ T ≤ C ⊓ Subgroup.centralizer {a}) S) :
    ∃ T : Subgroup G, Maximal (fun T ↦ IsTorus T ∧ T ≤ C) T ∧ S ≤ T ∧
      ∀ g ∈ Subgroup.normalizer (C : Set G), g ∈ Subgroup.normalizer (S : Set G) →
        g ∈ Subgroup.normalizer (T : Set G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨hSt, hSC⟩ := hS.prop
  let Z := Subgroup.centralizer (S : Set G)
  let L := C ⊓ Z
  have hL : IsClosed (L : Set G) := hC.inter (Set.isClosed_centralizer (S : Set G))
  have hSZ : S ≤ Z := by
    have := hSt.isMulCommutative
    exact Subgroup.le_centralizer S
  have hSL : S ≤ L := le_inf (hSC.trans inf_le_left) hSZ
  -- Elements normalizing `C` and `S` normalize `L`.
  have hnorm (g : G) (hgC : g ∈ Subgroup.normalizer (C : Set G))
      (hgS : g ∈ Subgroup.normalizer (S : Set G)) : ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
    rintro x ⟨hxC, hxZ⟩
    refine ⟨(Subgroup.mem_normalizer_iff.1 hgC x).1 hxC, Subgroup.mem_centralizer_iff.2 ?_⟩
    intro s hs
    have h1 := Subgroup.mem_centralizer_iff.1 hxZ (g⁻¹ * s * g)
      ((Subgroup.mem_normalizer_iff''.1 hgS s).1 hs)
    calc s * (g * x * g⁻¹) = g * ((g⁻¹ * s * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * s * g)) * g⁻¹ := by rw [h1]
      _ = g * x * g⁻¹ * s := by group
  have hinvN {P : Subgroup G} {g : G} (h : g ∈ Subgroup.normalizer (P : Set G)) :
      g⁻¹ ∈ Subgroup.normalizer (P : Set G) := (Subgroup.normalizer (P : Set G)).inv_mem h
  have haS : a ∈ Subgroup.normalizer (S : Set G) := by
    refine Subgroup.mem_normalizer_iff.2 fun s ↦ ?_
    have h1 (s : G) (hs : s ∈ S) : a * s * a⁻¹ = s := by
      have h2 := Subgroup.mem_centralizer_iff.1 (hSC hs).2 a rfl
      rw [h2, mul_inv_cancel_right]
    refine ⟨fun hs ↦ (h1 s hs).symm ▸ hs, fun hs ↦ ?_⟩
    have h3 := h1 _ hs
    have h4 : a * s * a⁻¹ = s := mul_left_cancel (a := a) (mul_right_cancel (b := a⁻¹) h3)
    exact h4 ▸ hs
  have haL : a ∈ Subgroup.normalizer (L : Set G) := by
    refine Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨hnorm a ha haS x, fun hx ↦ ?_⟩
    have h1 := hnorm a⁻¹ (hinvN ha) (hinvN haS) _ hx
    simpa [mul_assoc] using h1
  -- The Lie algebra of `L` is abelian.
  have hab := lie_eq_zero_of_Ad_fixed_central (I := I) hL haL fun X hX hXa Y hY ↦ by
    have hD : IsClosed ((C ⊓ Subgroup.centralizer {a} : Subgroup G) : Set G) :=
      hC.inter (Set.isClosed_centralizer {a})
    have hX' : X ∈ lieSubalgebraOfSubgroup (I := I)
        ((C ⊓ Subgroup.centralizer {a}) ⊓ Subgroup.centralizer (S : Set G)) := by
      refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
      have h1 := (mem_lieSubalgebraOfSubgroup hL).1 hX t
      refine ⟨⟨h1.1, Subgroup.mem_centralizer_iff.2 ?_⟩, h1.2⟩
      intro b hb
      have h2 := conj_lieExp (I := I) a (t • X)
      rw [map_smul, hXa] at h2
      rw [mem_singleton_iff.1 hb]
      exact mul_inv_eq_iff_eq_mul.1 h2
    obtain ⟨T, hT, hTD, hST, hXT⟩ := hSt.exists_isTorus_le_of_centralizer hD hSC hX'
    have hTS : T ≤ S := hS.le_of_ge ⟨hT, hTD⟩ hST
    rw [← lie_skew, lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer (K := S)
      (lieSubalgebraOfSubgroup_mono inf_le_right hY) (lieSubalgebraOfSubgroup_mono hTS hXT),
      neg_zero]
  -- The identity component of `L`.
  let T := (Subgroup.connectedComponentOfOne L).map L.subtype
  have hTco : (T : Set G) = Subtype.val '' connectedComponent (1 : L) := by
    rw [Subgroup.coe_map, Subgroup.coe_connectedComponentOfOne]
    rfl
  have hTL : T ≤ L := Subgroup.map_subtype_le _
  have hTcl : IsClosed (T : Set G) := by
    rw [hTco]
    exact hL.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hTconn : IsConnected (T : Set G) := by
    rw [hTco]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hTmax (P : Subgroup G) (hPL : P ≤ L) (hP : IsPreconnected (P : Set G)) : P ≤ T := by
    have h1 : Subtype.val '' ((P.subgroupOf L : Subgroup L) : Set L) = (P : Set G) := by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hPL hx⟩, hx, rfl⟩⟩
    rw [← h1, Topology.IsInducing.subtypeVal.isPreconnected_image] at hP
    have h2 := hP.subset_connectedComponent (P.subgroupOf L).one_mem
    rw [← SetLike.coe_subset_coe, ← h1, hTco]
    exact image_mono h2
  have hTcomm : IsMulCommutative T := by
    have h1 : T ≤ Subgroup.centralizer (T : Set G) := by
      refine le_of_lieSubalgebraOfSubgroup_le (I := I) hTcl hTconn.isPreconnected
        (Set.isClosed_centralizer (T : Set G)) fun X hX ↦ ?_
      refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
      refine (mem_centralizer_iff_forall_Ad_apply_eq_self (I := I) hTcl
        hTconn.isPreconnected _).2 fun Y hY ↦ ?_
      refine Ad_apply_eq_self_of_forall_commute fun s ↦ commute_lieExp_of_lie_eq_zero ?_
      rw [smul_lie, lie_smul, hab X (lieSubalgebraOfSubgroup_mono hTL hX) Y
        (lieSubalgebraOfSubgroup_mono hTL hY), smul_zero, smul_zero]
    exact ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_centralizer_iff.1 (h1 y.2) x x.2)⟩⟩
  have hTt : IsTorus T := ⟨hTcl.isCompact, hTconn, hTcomm⟩
  have hST : S ≤ T := hTmax S hSL hSt.isConnected.isPreconnected
  refine ⟨T, ⟨⟨hTt, hTL.trans inf_le_left⟩, fun P hP hTP ↦ ?_⟩, hST, fun g hgC hgS ↦ ?_⟩
  · refine hTmax P (le_inf hP.2 fun p hp ↦ Subgroup.mem_centralizer_iff.2 fun s hs ↦ ?_)
      hP.1.isConnected.isPreconnected
    have := hP.1.isMulCommutative
    exact congrArg Subtype.val (mul_comm' (⟨s, hTP (hST hs)⟩ : P) ⟨p, hp⟩)
  · have h1 (g : G) (hgC : g ∈ Subgroup.normalizer (C : Set G))
        (hgS : g ∈ Subgroup.normalizer (S : Set G)) : ∀ x ∈ T, g * x * g⁻¹ ∈ T := by
      intro x hx
      refine hTmax (T.map (MulAut.conj g).toMonoidHom) ?_ ?_ ⟨x, hx, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hnorm g hgC hgS y (hTL hy)
      · exact hTconn.isPreconnected.image _
          (IsTopologicalGroup.continuous_conj g).continuousOn
    refine Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨h1 g hgC hgS x, fun hx ↦ ?_⟩
    have h2 := h1 g⁻¹ (hinvN hgC) (hinvN hgS) _ hx
    simpa [mul_assoc] using h2

/-! ### The theorem -/

variable (I) in
include I in
/-- **Subgroups in the normalizer of a maximal torus** (A. Borel and J.-P. Serre; T. tom Dieck,
*Transformation Groups*, Proposition IV.(6.13)). Let `A` be a subgroup of the compact Lie group `G`
with a chain `{e} = A_n ⊆ … ⊆ A_0 = A` of normal subgroups of `A` such that each `A_i / A_{i+1}` is
a torus or a finite cyclic group. Then `A` is contained in the normalizer of a maximal torus of
`G`. -/
theorem exists_isMaximalTorus_le_normalizer {A : Subgroup G} {n : ℕ} {F : ℕ → Subgroup G}
    (h0 : F 0 = A) (hn : F n = ⊥) (hle : ∀ i < n, F (i + 1) ≤ F i)
    (hnormal : ∀ i ≤ n, ((F i).subgroupOf A).Normal)
    (hfactor : ∀ i < n, IsTorusOrCyclicFactor (F (i + 1)) (F i)) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ A ≤ Subgroup.normalizer (T : Set G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hFA (i : ℕ) (hi : i ≤ n) : F i ≤ A := by
    induction i with
    | zero => exact h0.le
    | succ i ih => exact (hle i hi).trans (ih (Nat.le_of_succ_le hi))
  -- Elements normalizing a subgroup normalize its centralizer.
  have hcent (P : Subgroup G) : Subgroup.normalizer (P : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (P : Set G) : Set G) := by
    have h1 (g : G) (hg : g ∈ Subgroup.normalizer (P : Set G)) :
        ∀ x ∈ Subgroup.centralizer (P : Set G),
          g * x * g⁻¹ ∈ Subgroup.centralizer (P : Set G) := by
      intro x hx
      refine Subgroup.mem_centralizer_iff.2 fun p hp ↦ ?_
      have h2 := Subgroup.mem_centralizer_iff.1 hx (g⁻¹ * p * g)
        ((Subgroup.mem_normalizer_iff''.1 hg p).1 hp)
      calc p * (g * x * g⁻¹) = g * ((g⁻¹ * p * g) * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * p * g)) * g⁻¹ := by rw [h2]
        _ = g * x * g⁻¹ * p := by group
    intro g hg
    refine Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨h1 g hg x, fun hx ↦ ?_⟩
    have h3 := h1 g⁻¹ ((Subgroup.normalizer (P : Set G)).inv_mem hg) _ hx
    simpa [mul_assoc] using h3
  have hAn (i : ℕ) (hi : i ≤ n) : A ≤ Subgroup.normalizer (F i : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hFA i hi)).1 (hnormal i hi)
  have key (i : ℕ) (hi : i ≤ n) : ∃ S : Subgroup G,
      Maximal (fun T ↦ IsTorus T ∧ T ≤ Subgroup.centralizer (F i : Set G)) S ∧
        A ≤ Subgroup.normalizer (S : Set G) := by
    induction i with
    | zero =>
      obtain ⟨S, hS⟩ := exists_maximal_isTorus_le I (Subgroup.centralizer (F 0 : Set G))
      refine ⟨S, hS, fun g hg ↦ ?_⟩
      have h1 (g : G) (hg : g ∈ A) (s : G) (hs : s ∈ S) : g * s * g⁻¹ = s := by
        have h2 := Subgroup.mem_centralizer_iff.1 (hS.prop.2 hs) g (h0.symm ▸ hg)
        rw [h2, mul_inv_cancel_right]
      refine Subgroup.mem_normalizer_iff.2 fun s ↦ ⟨fun hs ↦ (h1 g hg s hs).symm ▸ hs, fun hs ↦ ?_⟩
      have h3 := h1 g⁻¹ (A.inv_mem hg) _ hs
      have h4 : s = g * s * g⁻¹ := by simpa [mul_assoc] using h3
      exact h4 ▸ hs
    | succ i ih =>
      obtain ⟨S, hS, hAS⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨a, haF, hgen⟩ := (hfactor i hi).exists_generator
      have hZ : Subgroup.centralizer (F i : Set G) =
          Subgroup.centralizer (F (i + 1) : Set G) ⊓ Subgroup.centralizer {a} := by
        refine le_antisymm (le_inf (Subgroup.centralizer_le (hle i hi))
          (Subgroup.centralizer_le (singleton_subset_iff.2 haF))) ?_
        rintro x ⟨hx1, hx2⟩
        have h1 : F i ≤ Subgroup.centralizer {x} := by
          refine hgen _ (Set.isClosed_centralizer {x}) (fun y hy ↦ ?_) ?_
          · refine Subgroup.mem_centralizer_iff.2 ?_
            rintro _ rfl
            exact (Subgroup.mem_centralizer_iff.1 hx1 y hy).symm
          · refine Subgroup.mem_centralizer_iff.2 ?_
            rintro _ rfl
            exact (Subgroup.mem_centralizer_iff.1 hx2 a rfl).symm
        exact Subgroup.mem_centralizer_iff.2 fun y hy ↦
          (Subgroup.mem_centralizer_iff.1 (h1 hy) x rfl).symm
      rw [hZ] at hS
      have haA : a ∈ A := hFA i (Nat.le_of_succ_le hi) haF
      obtain ⟨T, hT, -, hnT⟩ := exists_maximal_isTorus_le_of_inf_centralizer I
        (Set.isClosed_centralizer (F (i + 1) : Set G)) (hcent _ (hAn (i + 1) hi haA)) hS
      exact ⟨T, hT, fun g hg ↦ hnT g (hcent _ (hAn (i + 1) hi hg)) (hAS hg)⟩
  obtain ⟨T, hT, hAT⟩ := key n le_rfl
  refine ⟨T, isMaximalTorus_iff.2 ⟨hT.prop.1, fun P hP hTP ↦
    hT.le_of_ge ⟨hP, fun x _ ↦ ?_⟩ hTP⟩, hAT⟩
  refine Subgroup.mem_centralizer_iff.2 fun y hy ↦ ?_
  rw [hn] at hy
  rw [Subgroup.mem_bot.1 hy, one_mul, mul_one]

end TopComb
