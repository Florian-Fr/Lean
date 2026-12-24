module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TopComb.BurnsideRing.Congruences
public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Chapter IV, Section 6: finiteness theorems

T. tom Dieck, *Transformation Groups*, IV §6, pp. 260–266: (6.2), (6.3), (6.7), (6.8), (6.10),
(6.11), the statements about solvable groups on p. 263, and (6.15) for finite groups. The book quotes
(6.1) from I(5.11), which is `TomDieck.theorem_I_5_11`. Jordan's theorem (6.4) is in
`TomDieck.ChapterIV.Section6Jordan`.

A Lie group is Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real
space; a compact Lie group adds `CompactSpace G`. The instance `IsTopologicalGroup G` holds for
every Lie group; it is an argument where the closed derived series occurs. Subgroups of a compact Lie
group are closed, as in the book, and closedness is a hypothesis where it is used.

* The conjugacy class `(H)` is `TopComb.OrbitType.mk H`.
* `H⁽ⁿ⁾` is `TopComb.closedDerivedSeries H n`: `H⁽⁰⁾ = H`, and `H⁽ⁿ⁺¹⁾` is the closure of the
  commutator subgroup of `H⁽ⁿ⁾`. A subgroup is perfect if `H⁽¹⁾ = H` and solvable if some `H⁽ⁿ⁾` is
  trivial. By `solvable_iff` this is Mathlib's `Group.IsSolvable`, which is used for quotients.
* `H_s` is `TopComb.closedSolvableResidual H`, the intersection of the groups `H⁽ⁿ⁾`.
  `proposition_IV_6_7_i` characterizes it as in the book.
-/

@[expose] public section

open Set Topology Manifold TopComb TopComb.BurnsideRing
open scoped ContDiff

namespace TomDieck

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I

/-- **Proposition IV.(6.2)** (p. 261). For a compact Lie group `G` there is only a finite number of
conjugacy classes of subgroups which are normalizers of (closed) connected subgroups. -/
theorem proposition_IV_6_2 :
    {o : OrbitType G | ∃ H : Subgroup G, IsClosed (H : Set G) ∧ IsConnected (H : Set G) ∧
      o = OrbitType.mk (Subgroup.normalizer (H : Set G))}.Finite := by
  have : T2Space G := (isFiniteDimRealLieGroup_of_lieGroup I G).t2Space
  refine (finite_orbitType_normalizers I (G := G)).subset ?_
  rintro _ ⟨H, hH, hc, rfl⟩
  exact ⟨_, ⟨H, hH, hc, rfl⟩, rfl⟩

/-- **Proposition IV.(6.3)** (p. 261). A compact Lie group `G` contains only a finite number of
conjugacy classes `(K)` of subgroups `K` which are centralizers of closed subgroups. -/
theorem proposition_IV_6_3 :
    {o : OrbitType G | ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      o = OrbitType.mk (Subgroup.centralizer (H : Set G))}.Finite := by
  refine (finite_orbitType_centralizers (isFiniteDimRealLieGroup_of_lieGroup I G)).subset ?_
  rintro _ ⟨H, -, rfl⟩
  exact ⟨_, ⟨(H : Set G), rfl⟩, rfl⟩

/-- **IV(6.10)** (p. 264). For a closed subgroup `H` of a compact Lie group `G`, the group
`WH = NH/H` is finite if and only if `ZH/(ZH ∩ H)` is finite. -/
theorem display_IV_6_10 (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Finite (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))) ↔
      Finite (Subgroup.centralizer (H : Set G) ⧸
        H.subgroupOf (Subgroup.centralizer (H : Set G))) :=
  finite_weyl_iff_finite_centralizer_quotient (isFiniteDimRealLieGroup_of_lieGroup I G) hH

/-- **IV(6.10)**, proof (p. 264). For a closed subgroup `H` of a compact Lie group `G`, the group
`NH/(ZH · H)` is finite. -/
theorem display_IV_6_10_finite (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Finite (Subgroup.normalizer (H : Set G) ⧸
      (Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf (Subgroup.normalizer (H : Set G))) :=
  finite_normalizer_quotient (isFiniteDimRealLieGroup_of_lieGroup I G) hH

/-- **IV(6.11)** (p. 264). For each closed subgroup `H` of a compact Lie group `G`, the group
`ZH · H` has finite index in its normalizer. -/
theorem display_IV_6_11 (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ((Subgroup.centralizer (H : Set G) ⊔ H).subgroupOf (Subgroup.normalizer
      ((Subgroup.centralizer (H : Set G) ⊔ H : Subgroup G) : Set G))).FiniteIndex := by
  have := finite_normalizer_quotient_centralizer_sup (isFiniteDimRealLieGroup_of_lieGroup I G) hH
  exact Subgroup.finiteIndex_of_finite_quotient

end Lie

/-! ### Solvable groups -/

/-- **Solvable groups** (p. 263). For a closed subgroup `H` of a Hausdorff topological group, `H⁽ⁿ⁾`
is trivial for some `n` if and only if `H` is solvable as an abstract group. -/
theorem solvable_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (∃ n, closedDerivedSeries H n = ⊥) ↔ Group.IsSolvable H :=
  (isSolvable_iff_exists_closedDerivedSeries_eq_bot hH).symm

/-- **Solvable groups** (p. 263). For a Hausdorff topological group `G`, for example a compact Lie
group, `G⁽ⁿ⁾` is trivial for some `n` if and only if `G` is solvable as an abstract group. -/
theorem solvable_iff_isSolvable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] : (∃ n, closedDerivedSeries (⊤ : Subgroup G) n = ⊥) ↔ Group.IsSolvable G := by
  rw [solvable_iff ⊤ isClosed_univ]
  exact ⟨fun _ => Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype) fun x =>
    ⟨⟨x, trivial⟩, rfl⟩, fun _ => inferInstance⟩

/-- **Extensions of solvable groups** (p. 263). Let `1 → A → B → C → 1` be an exact sequence of
Hausdorff topological groups, for example of compact Lie groups. Then `B` is solvable if and only if
`A` and `C` are solvable. -/
theorem solvable_iff_of_exact {A B C : Type*}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    (i : A →* B) (p : B →* C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : i.range = p.ker) :
    (∃ n, closedDerivedSeries (⊤ : Subgroup B) n = ⊥) ↔
      (∃ n, closedDerivedSeries (⊤ : Subgroup A) n = ⊥) ∧
        ∃ n, closedDerivedSeries (⊤ : Subgroup C) n = ⊥ := by
  rw [solvable_iff_isSolvable, solvable_iff_isSolvable, solvable_iff_isSolvable]
  exact ⟨fun _ => ⟨Group.isSolvable_of_isSolvable_injective hi, Group.isSolvable_of_surjective hp⟩,
    fun ⟨_, _⟩ => Group.isSolvable_of_ker_le_range i p hip.ge⟩

section Solvable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [IsTopologicalGroup G]

include I

/-- **Solvable compact Lie groups** (p. 263). A compact Lie group is solvable if and only if it is an
extension of a torus by a finite solvable group: it has a normal torus `T` such that `G/T` is finite
and solvable. -/
theorem solvable_iff_torus_extension :
    (∃ n, closedDerivedSeries (⊤ : Subgroup G) n = ⊥) ↔
      ∃ (T : Subgroup G) (_ : T.Normal), TauCeti.Lie.IsTorus T ∧ Finite (G ⧸ T) ∧
        Group.IsSolvable (G ⧸ T) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.t2Space
  rw [solvable_iff_isSolvable]
  constructor
  · intro hs
    obtain ⟨C, -, hC, hCc, hN, hi⟩ := exists_identity_component hG (H := ⊤) isClosed_univ
    have hn : C.Normal := Subgroup.normalizer_eq_top_iff.1 (top_le_iff.1 hN)
    have hcomm := commutator_eq_bot_of_isConnected_of_isSolvable hG hC hCc inferInstance
    refine ⟨C, hn, ⟨hC.isCompact, hCc, ⟨⟨fun a b => Subtype.ext ?_⟩⟩⟩, ?_, inferInstance⟩
    · have h1 := Subgroup.commutator_mem_commutator a.2 b.2
      rw [hcomm, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
    · rw [Subgroup.relIndex_top_right] at hi
      exact Nat.finite_of_card_ne_zero hi
  · rintro ⟨T, hT, hTt, -, hs⟩
    have := hTt.isMulCommutative
    exact Group.isSolvable_of_subgroup_quotient T

/-- **Proposition IV.(6.7)(i)** (p. 263). Each closed subgroup `H` of a compact Lie group `G` has a
unique minimal (closed) normal subgroup `H_s` such that `H/H_s` is solvable: the subgroup
`closedSolvableResidual H` has this property, and it is contained in every closed subgroup `K ≤ H`
that is normal in `H` with solvable quotient. In particular, it is the only minimal one. -/
theorem proposition_IV_6_7_i (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsLeast {K : Subgroup G | IsClosed (K : Set G) ∧ K ≤ H ∧ ∃ _ : (K.subgroupOf H).Normal,
      Group.IsSolvable (H ⧸ K.subgroupOf H)} (closedSolvableResidual H) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  refine ⟨⟨isClosed_closedSolvableResidual hH, closedSolvableResidual_le H,
    closedSolvableResidual_subgroupOf_normal H,
    isSolvable_quotient_closedSolvableResidual hG hH⟩, ?_⟩
  rintro K ⟨hK, -, hn, hs⟩
  exact closedSolvableResidual_le_of_isSolvable_quotient hH hK hs

/-- **Proposition IV.(6.7)(ii)** (p. 263). For each closed subgroup `H` of a compact Lie group there
is an integer `n` such that `H⁽ⁿ⁾ = H_s`; then `H⁽ᵐ⁾ = H_s` for all `m ≥ n`. -/
theorem proposition_IV_6_7_ii (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ n, ∀ m, n ≤ m → closedDerivedSeries H m = closedSolvableResidual H :=
  exists_closedDerivedSeries_eq (isFiniteDimRealLieGroup_of_lieGroup I G) hH

/-- **Proposition IV.(6.7)(iii)** (p. 263). `H_s` is a perfect characteristic subgroup of `H`: its
derived group is `H_s`, and every automorphism of the topological group `H` maps `H_s` onto
itself. -/
theorem proposition_IV_6_7_iii (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    closedDerivedSeries (closedSolvableResidual H) 1 = closedSolvableResidual H ∧
      ∀ α : H ≃ₜ* H, ((closedSolvableResidual H).subgroupOf H).map (α : H →* H) =
        (closedSolvableResidual H).subgroupOf H :=
  ⟨closedDerivedSeries_one_closedSolvableResidual (isFiniteDimRealLieGroup_of_lieGroup I G) hH,
    closedSolvableResidual_map_automorphism hH⟩

end Solvable

section Residual

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Proposition IV.(6.7)(iv)** (p. 263). `H = H_s` if and only if `H` is perfect. -/
theorem proposition_IV_6_7_iv (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    H = closedSolvableResidual H ↔ closedDerivedSeries H 1 = H := by
  rw [eq_comm]
  exact closedSolvableResidual_eq_self_iff hH

/-- **Proposition IV.(6.7)(v)** (p. 263). If `H` and `K` are conjugate, then `H_s` and `K_s` are
conjugate. -/
theorem proposition_IV_6_7_v (H K : Subgroup G)
    (h : OrbitType.mk H = OrbitType.mk K) :
    OrbitType.mk (closedSolvableResidual H) = OrbitType.mk (closedSolvableResidual K) := by
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  exact orbitType_mk_eq_mk_iff.2 ⟨g, (closedSolvableResidual_map_conj g H).symm⟩

/-- **Proposition IV.(6.7)(vi)** (p. 263). If the closed subgroup `K` is normal in the closed
subgroup `H` and `H/K` is solvable, then `K_s = H_s`. -/
theorem proposition_IV_6_7_vi (H K : Subgroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hKH : K ≤ H)
    [(K.subgroupOf H).Normal] (hs : Group.IsSolvable (H ⧸ K.subgroupOf H)) :
    closedSolvableResidual K = closedSolvableResidual H :=
  closedSolvableResidual_eq_of_isSolvable_quotient hH hK hKH hs

end Residual

/-- **Theorem IV.(6.8)** (p. 264). Let `G` be a compact Lie group. There is an integer `n` such that
the equality `H⁽ⁿ⁾ = H_s` holds for all closed subgroups `H` of `G`. -/
theorem theorem_IV_6_8
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] [IsTopologicalGroup G] :
    ∃ n, ∀ H : Subgroup G, IsClosed (H : Set G) →
      closedDerivedSeries H n = closedSolvableResidual H := by
  obtain ⟨n, hn⟩ := exists_forall_closedDerivedSeries_eq
    (isFiniteDimRealLieGroup_of_lieGroup I G)
  exact ⟨n, fun H hH => hn H hH n le_rfl⟩

/-! ### The cokernel of the Burnside ring in the ghost ring -/

/-- **Proposition IV.(6.15)** (p. 266) for finite groups `G`. Let `n` be the least common multiple of
the numbers `|NH/H|`, for the subgroups `H` of `G`. Then the cokernel of `φ : A(G) → C(G)` has
exponent `n`: an integer `k` satisfies `k C(G) ⊆ φ(A(G))` if and only if `n` divides `k`. -/
theorem proposition_IV_6_15 {G : Type*} [Group G] [Finite G] [Fintype (OrbitType G)] (k : ℤ) :
    (∀ f : OrbitType G → ℤ, k • f ∈ range (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ))) ↔
      ((Finset.univ.lcm fun o : OrbitType G => Nat.card o.out.WeylGroup : ℕ) : ℤ) ∣ k := by
  have hrepr : ∀ (x : BurnsideRing G) (o : OrbitType G),
      ghostBasis.repr (ghostHom x) o = o.weylCard * BurnsideRing.basis.repr x o := fun x o => by
    conv_lhs => rw [← BurnsideRing.basis.sum_repr x]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single o]
    · rw [map_zsmul, basis_apply, ← weylCard_smul_ghostBasisFun, ← ghostBasis_apply, map_zsmul,
        map_zsmul, Module.Basis.repr_self]
      simp [mul_comm]
    · intro o' _ ho'
      rw [map_zsmul, basis_apply, ← weylCard_smul_ghostBasisFun, ← ghostBasis_apply, map_zsmul,
        map_zsmul, Module.Basis.repr_self]
      simp [ho']
    · exact fun h => absurd (Finset.mem_univ o) h
  constructor
  · intro h
    rw [Int.natCast_dvd]
    refine Finset.lcm_dvd fun o _ => ?_
    rw [← Int.natCast_dvd]
    obtain ⟨x, hx⟩ := h (ghostBasis o)
    have h1 := hrepr x o
    rw [hx, map_zsmul, Module.Basis.repr_self] at h1
    rw [← weylCard_out]
    exact ⟨_, by simpa using h1⟩
  · rintro ⟨c, rfl⟩ f
    change _ ∈ (ghostHom : BurnsideRing G →+* _).range.toAddSubgroup
    rw [← ghostBasis.sum_repr f, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ fun o _ => ?_
    obtain ⟨m, hm⟩ : Nat.card o.out.WeylGroup ∣
        Finset.univ.lcm fun o : OrbitType G => Nat.card o.out.WeylGroup :=
      Finset.dvd_lcm (Finset.mem_univ o)
    refine ⟨(m * c * ghostBasis.repr f o) • orbitClass o, ?_⟩
    rw [map_zsmul, ← weylCard_smul_ghostBasisFun, hm, ghostBasis_apply, weylCard_out, smul_smul,
      smul_smul]
    congr 1
    push_cast
    ring

end TomDieck
