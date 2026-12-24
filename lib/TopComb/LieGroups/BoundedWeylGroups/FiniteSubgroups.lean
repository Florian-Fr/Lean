module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TopComb.TransformationGroups.TorusNormalizers.BorelSerre
import all TopComb.TransformationGroups.TorusNormalizers.BorelSerre
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TopComb.CompactLie.LieBridge
import TopComb.CompactLie.SemisimpleCenter
import TopComb.LieGroups.BoundedWeylGroups.CentralElements
import TopComb.LieGroups.BoundedWeylGroups.InnerPowers
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.BoundedWeylGroups.WeylGroupOrder
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Finite centres, and the normalizers of finite subgroups

All bounds in this file depend only on a bound `d` for the dimension and a bound `c` for the number
of components of a compact Lie group `G`. No classification of compact Lie groups is used.

* `card_center_le`: if the centre of `G` is finite, its order is at most `c (c (3ᵈ)!)ᵈ`.
* `pow_eq_one_of_mem_centralizer`: if the centralizer of a subgroup `H` is finite, then
  `x ^ (c! (c (3ᵈ)!)!) = 1` for all its elements `x`. For `a = x ^ |G/G₀|` the centre of the
  centralizer `L` of `a` is contained in the centralizer of `H`, so it is finite, and it
  contains `a`; the exponent of the finite centre of `L` is bounded by the order of a Weyl group.
* `card_le_of_forall_pow_eq_one`: a finite abelian subgroup of `G` with `xᵉ = 1` for all its
  elements has order at most `c (3ᵈ)! eᵈ`. By the theorem of Borel and Serre it lies in the
  normalizer of a maximal torus.
* `exists_forall_relIndex_normalizer_le`: there is a number `b = b(d, c)` with `|N(H)/H| ≤ b` for
  all finite subgroups `H` of `G` with finite centralizer.

Reference: T. tom Dieck, *Transformation Groups* (1987), IV.(6.9) and IV.(6.14).
-/

@[expose] public section

open Module Set TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold

namespace TopComb

/-! ### Finite abelian groups -/

section Abelian

variable {G : Type*} [Group G]

/-- If `A` is a finite abelian subgroup and `aᵉ ∈ H` for all `a ∈ A`, then the index of `A ∩ H` in
`A` is at most the number of elements `a ∈ A` with `aᵉ = 1`. -/
theorem relIndex_le_card_torsion {A H : Subgroup G} [Finite A]
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {e : ℕ} (h : ∀ a ∈ A, a ^ e ∈ H) :
    H.relIndex A ≤ Nat.card {a : A // a ^ e = 1} := by
  let p : A →* A :=
    { toFun := fun a => a ^ e
      map_one' := one_pow e
      map_mul' := fun a b => Commute.mul_pow (Subtype.ext (hcomm a a.2 b b.2)) e }
  have hle : p.range ≤ H.subgroupOf A := by
    rintro _ ⟨a, rfl⟩
    exact h a a.2
  have hker : Nat.card {a : A // a ^ e = 1} = Nat.card p.ker := rfl
  have h1 : p.range.index = Nat.card p.ker := by
    have h2 := Subgroup.index_mul_card p.ker
    rw [Subgroup.index_ker] at h2
    have h3 := Subgroup.index_mul_card p.range
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := p.range)) ?_
    rw [h3, ← h2, mul_comm]
  rw [hker, ← h1]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le hle)

/-- A finite cyclic quotient is a torus or cyclic factor. -/
theorem isTorusOrCyclicFactor_of_isCyclic [TopologicalSpace G] {K L : Subgroup G}
    [hn : (K.subgroupOf L).Normal] [Finite (L ⧸ K.subgroupOf L)]
    [IsCyclic (L ⧸ K.subgroupOf L)] : IsTorusOrCyclicFactor K L :=
  ⟨hn, Or.inr ⟨inferInstance, inferInstance⟩⟩

/-- A finite abelian subgroup `P` of a topological group has a chain
`{1} = F n ≤ … ≤ F 1 ≤ F 0 = P` of subgroups with cyclic factors. -/
theorem exists_chain_isTorusOrCyclicFactor [TopologicalSpace G] {P : Subgroup G} [Finite P]
    (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) :
    ∃ (n : ℕ) (F : ℕ → Subgroup G), F 0 = P ∧ F n = ⊥ ∧ (∀ i < n, F (i + 1) ≤ F i) ∧
      (∀ i ≤ n, ((F i).subgroupOf P).Normal) ∧
      ∀ i < n, IsTorusOrCyclicFactor (F (i + 1)) (F i) := by
  let q := (Finite.equivFin P).symm
  set n := Nat.card P
  let S : ℕ → Set G := fun i => {x | ∃ (j : ℕ) (hj : j < n), i ≤ j ∧ x = q ⟨j, hj⟩}
  let F : ℕ → Subgroup G := fun i => Subgroup.closure (S i)
  have hFP : ∀ i, F i ≤ P := fun i => (Subgroup.closure_le _).2 (by
    rintro _ ⟨j, hj, -, rfl⟩
    exact (q ⟨j, hj⟩).2)
  have hstep : ∀ i, F (i + 1) ≤ F i := fun i => Subgroup.closure_mono (by
    rintro _ ⟨j, hj, hij, rfl⟩
    exact ⟨j, hj, (Nat.le_succ i).trans hij, rfl⟩)
  have hnorm : ∀ {K L : Subgroup G}, K ≤ P → L ≤ P → (K.subgroupOf L).Normal :=
    fun {K L} hK hL => ⟨fun x hx g => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      have := hcomm g (hL g.2) x (hL x.2)
      rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, this, mul_inv_cancel_right]⟩
  refine ⟨n, F, ?_, ?_, fun i _ => hstep i, fun i _ => hnorm (hFP i) le_rfl, fun i hi => ?_⟩
  · refine le_antisymm (hFP 0) fun x hx => Subgroup.subset_closure ?_
    refine ⟨q.symm ⟨x, hx⟩, (q.symm ⟨x, hx⟩).2, Nat.zero_le _, ?_⟩
    simp
  · refine (Subgroup.closure_eq_bot_iff).2 ?_
    rintro x ⟨j, hj, hnj, -⟩
    exact absurd hj (not_lt.2 hnj)
  · have hn := hnorm (hFP (i + 1)) (hFP i)
    have hfin : Finite (F i) := Finite.of_injective _ (Subgroup.inclusion_injective (hFP i))
    suffices IsCyclic (F i ⧸ (F (i + 1)).subgroupOf (F i)) from isTorusOrCyclicFactor_of_isCyclic
    have hx : (q ⟨i, hi⟩ : G) ∈ F i := Subgroup.subset_closure ⟨i, hi, le_rfl, rfl⟩
    let g : F i ⧸ (F (i + 1)).subgroupOf (F i) := QuotientGroup.mk ⟨_, hx⟩
    refine ⟨g, fun y => ?_⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    let Z := (Subgroup.zpowers g).comap (QuotientGroup.mk' ((F (i + 1)).subgroupOf (F i)))
    have hZ : F i ≤ Z.map (F i).subtype := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨j, hj, hij, rfl⟩
      rcases hij.eq_or_lt with rfl | hlt
      · exact ⟨⟨_, hx⟩, Subgroup.mem_zpowers g, rfl⟩
      · have hy : (q ⟨j, hj⟩ : G) ∈ F (i + 1) := Subgroup.subset_closure ⟨j, hj, hlt, rfl⟩
        refine ⟨⟨_, hstep i hy⟩, ?_, rfl⟩
        have h1 : QuotientGroup.mk' ((F (i + 1)).subgroupOf (F i)) ⟨_, hstep i hy⟩ = 1 :=
          (QuotientGroup.eq_one_iff _).2 hy
        change QuotientGroup.mk' ((F (i + 1)).subgroupOf (F i)) ⟨_, hstep i hy⟩ ∈
          Subgroup.zpowers g
        rw [h1]
        exact one_mem _
    obtain ⟨z, hz, hzy⟩ := hZ y.2
    have : z = y := Subtype.ext hzy
    subst this
    exact hz

end Abelian

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

include I

/-! ### Finite centres -/

/-- The identity component of a compact Lie group has finite index. -/
theorem index_connectedComponentOfOne_ne_zero [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).index ≠ 0 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
  exact ((finiteIndex_iff_connectedComponentOfOne_le (L := G)
    (H := Subgroup.connectedComponentOfOne G) isClosed_connectedComponent).2 le_rfl).index_ne_zero

/-- A maximal torus has finite index in its normalizer, and the index is at most
`c (3ᵈ)!` for a compact Lie group of dimension at most `d` with at most `c` components. -/
theorem relIndex_normalizer_ne_zero_and_le [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsMaximalTorus T) {d c : ℕ} (hd : finrank ℝ E ≤ d)
    (hc : (Subgroup.connectedComponentOfOne G).index ≤ c) :
    T.relIndex (Subgroup.normalizer (T : Set G)) ≠ 0 ∧
      T.relIndex (Subgroup.normalizer (T : Set G)) ≤ c * (3 ^ d).factorial :=
  ⟨relIndex_normalizer_ne_zero_of_isMaximalTorus (isFiniteDimRealLieGroup_of_lieGroup I G) hT,
    (relIndex_normalizer_le I hT (index_connectedComponentOfOne_ne_zero I) hd).trans
      (Nat.mul_le_mul_right _ hc)⟩

/-- **The order of a finite centre.** Let `G` be a compact Lie group of dimension at most `d` with
at most `c` components. If the centre of `G` is finite, then its order is at most `c (c (3ᵈ)!)ᵈ`. -/
theorem card_center_le [IsTopologicalGroup G] [Finite (Subgroup.center G)] {d c : ℕ}
    (hd : finrank ℝ E ≤ d) (hc : (Subgroup.connectedComponentOfOne G).index ≤ c) :
    Nat.card (Subgroup.center G) ≤ c * (c * (3 ^ d).factorial) ^ d := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (G := G) I
  obtain ⟨hw0, hw⟩ := relIndex_normalizer_ne_zero_and_le I hT hd hc
  set w := T.relIndex (Subgroup.normalizer (T : Set G)) with hwdef
  have : NeZero w := ⟨hw0⟩
  let G₀ := Subgroup.connectedComponentOfOne G
  obtain ⟨hfin, hcard⟩ := card_torsion_le I hT.isTorus w hd
  let f : (G₀ ⊓ Subgroup.center G : Subgroup G) → {t : G // t ∈ T ∧ t ^ w = 1} := fun x =>
    have hxT : (x : G) ∈ T := mem_of_mem_centralizer_of_mem_connectedComponentOfOne I hT
      (Subgroup.center_le_centralizer _ x.2.2) x.2.1
    ⟨x, hxT, pow_relIndex_normalizer_eq_one I hT hxT x.2.2⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  have h1 := (Nat.card_le_card_of_injective f hf).trans hcard
  have h2 : G₀.relIndex (Subgroup.center G) ≤ c := by
    have : G₀.Normal := inferInstance
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_connectedComponentOfOne_ne_zero I))
      (Subgroup.relIndex_dvd_index_of_normal _ _)).trans hc
  rw [← Subgroup.relIndex_mul_card G₀ (Subgroup.center G)]
  exact Nat.mul_le_mul h2 (h1.trans (Nat.pow_le_pow_left hw d))

/-- Every element of the identity component of a compact Lie group lies in a maximal torus of the
group. -/
theorem exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne [IsTopologicalGroup G] {a : G}
    (ha : a ∈ Subgroup.connectedComponentOfOne G) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ a ∈ T := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let G₀ := Subgroup.connectedComponentOfOne G
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  obtain ⟨-, d, cs, hd⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_of_lieGroup I G) G₀ hcl
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G₀ := hd
  have : CompactSpace G₀ := isCompact_iff_compactSpace.mp hcl.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨S, hS, haS⟩ := exists_isMaximalTorus_mem (𝓡 d) (⟨a, ha⟩ : G₀)
  obtain ⟨T, hT, hST⟩ :=
    (hS.isTorus.map G₀.subtype continuous_subtype_val).exists_isMaximalTorus_le I
  exact ⟨T, hT, hST ⟨_, haS, rfl⟩⟩

/-- **The exponent of a finite centralizer.** Let `G` be a compact Lie group of dimension at most
`d` with at most `c` components, and let `H` be a subgroup of `G` with finite centralizer. Then
`x ^ (c! (c (3ᵈ)!)!) = 1` for all `x` in the centralizer of `H`. -/
theorem pow_eq_one_of_mem_centralizer [IsTopologicalGroup G] {d c : ℕ}
    (hd : finrank ℝ E ≤ d) (hc : (Subgroup.connectedComponentOfOne G).index ≤ c)
    {H : Subgroup G} [Finite (Subgroup.centralizer (H : Set G))] {x : G}
    (hx : x ∈ Subgroup.centralizer (H : Set G)) :
    x ^ (c.factorial * (c * (3 ^ d).factorial).factorial) = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hc0 := index_connectedComponentOfOne_ne_zero I (G := G)
  set k := (Subgroup.connectedComponentOfOne G).index with hk
  have hG₀ : (Subgroup.connectedComponentOfOne G).Normal := inferInstance
  -- A power `a` of `x` in a maximal torus of `G`.
  set a := x ^ k with ha
  obtain ⟨T, hT, haT⟩ := exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne I
    (Subgroup.pow_index_mem (Subgroup.connectedComponentOfOne G) x)
  have haH : a ∈ Subgroup.centralizer (H : Set G) := Subgroup.pow_mem _ hx k
  let L : Subgroup G := Subgroup.centralizer {a}
  have hL : IsClosed (L : Set G) := Set.isClosed_centralizer {a}
  have hTc := hT.isTorus.isMulCommutative
  have hTL : T ≤ L := fun t ht => Subgroup.mem_centralizer_singleton_iff.2
    (congrArg Subtype.val (hTc.is_comm.comm (⟨t, ht⟩ : T) ⟨a, haT⟩))
  have hHL : H ≤ L := fun h hh => Subgroup.mem_centralizer_singleton_iff.2
    (Subgroup.mem_centralizer_iff.1 haH h hh)
  obtain ⟨-, r, cs, hr⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hL
  let _ := cs
  have : LieGroup (𝓡 r) ∞ L := hr
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  -- The centre of `L` is contained in the centralizer of `H`.
  have hfin : Finite (Subgroup.center L) := by
    let f : Subgroup.center L → Subgroup.centralizer (H : Set G) := fun z =>
      ⟨(z : L), Subgroup.mem_centralizer_iff.2 fun h hh =>
        congrArg Subtype.val (Subgroup.mem_center_iff.1 z.2 ⟨h, hHL hh⟩)⟩
    exact Finite.of_injective f fun y z h =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have haL : a ∈ L := Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hacen : (⟨a, haL⟩ : L) ∈ Subgroup.center L := Subgroup.mem_center_iff.2 fun g =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.2)
  have h1 := pow_relIndex_normalizer_eq_one (𝓡 r) (hT.subgroupOf hTL) (a := ⟨a, haL⟩) haT hacen
  -- The Weyl group of `T` in `L` is a subgroup of the Weyl group of `T` in `G`.
  have hdvd : (T.subgroupOf L).relIndex (Subgroup.normalizer (T.subgroupOf L : Set L)) ∣
      T.relIndex (Subgroup.normalizer (T : Set G)) := by
    set N' := Subgroup.normalizer (T.subgroupOf L : Set L)
    have hN' : N'.map L.subtype ≤ Subgroup.normalizer (T : Set G) := by
      have h2 := Subgroup.le_normalizer_map (H := T.subgroupOf L) L.subtype
      rwa [Subgroup.map_subgroupOf_eq_of_le hTL] at h2
    have h3 : (T.subgroupOf L).relIndex N' = T.relIndex (N'.map L.subtype) := by
      rw [← Subgroup.relIndex_map_map_of_injective _ _ L.subtype_injective,
        Subgroup.map_subgroupOf_eq_of_le hTL]
    have h4 : T ≤ N'.map L.subtype := by
      rw [← Subgroup.map_subgroupOf_eq_of_le hTL]
      exact Subgroup.map_mono Subgroup.le_normalizer
    rw [h3, ← Subgroup.relIndex_mul_relIndex _ _ _ h4 hN']
    exact dvd_mul_right _ _
  obtain ⟨hw0, hw⟩ := relIndex_normalizer_ne_zero_and_le I hT hd hc
  have h5 : a ^ (c * (3 ^ d).factorial).factorial = 1 := by
    obtain ⟨l, hl⟩ := hdvd.trans (Nat.dvd_factorial (Nat.pos_of_ne_zero hw0) hw)
    rw [hl, pow_mul]
    have h6 := congrArg Subtype.val h1
    rw [show a ^ _ = 1 from h6, one_pow]
  obtain ⟨l, hl⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hc0) hc
  rw [hl, mul_assoc, pow_mul, ← ha, mul_comm l, pow_mul, h5, one_pow]

/-! ### Finite abelian subgroups of bounded exponent -/

/-- **Finite abelian subgroups of bounded exponent.** Let `G` be a compact Lie group of dimension at
most `d` with at most `c` components, and let `P` be a finite abelian subgroup of `G` with `xᵉ = 1`
for all `x ∈ P`, `e > 0`. Then `P` has at most `c (3ᵈ)! eᵈ` elements. -/
theorem card_le_of_forall_pow_eq_one [IsTopologicalGroup G] {d c : ℕ}
    (hd : finrank ℝ E ≤ d) (hc : (Subgroup.connectedComponentOfOne G).index ≤ c)
    {P : Subgroup G} [Finite P] (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) {e : ℕ} [NeZero e]
    (he : ∀ x ∈ P, x ^ e = 1) : Nat.card P ≤ c * (3 ^ d).factorial * e ^ d := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, F, h0, hn, hle, hnormal, hfactor⟩ := exists_chain_isTorusOrCyclicFactor hcomm
  obtain ⟨T, hT, hPT⟩ := exists_isMaximalTorus_le_normalizer (I := I) h0 hn hle hnormal hfactor
  obtain ⟨hw0, hw⟩ := relIndex_normalizer_ne_zero_and_le I hT hd hc
  obtain ⟨hfin, hcard⟩ := card_torsion_le I hT.isTorus e hd
  let f : (T ⊓ P : Subgroup G) → {t : G // t ∈ T ∧ t ^ e = 1} := fun x =>
    ⟨x, x.2.1, he x x.2.2⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  rw [← Subgroup.relIndex_mul_card T P]
  exact Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right hPT hw0).trans hw)
    ((Nat.card_le_card_of_injective f hf).trans hcard)

end Lie

/-! ### Normalizers of finite subgroups -/

/-- **Finite subgroups with finite centralizer.** For all `d` and `c` there is a number `b` with the
following property. Let `G` be a compact Lie group of dimension at most `d` with at most `c`
components, and let `H` be a finite subgroup of `G` with finite centralizer. Then `|N(H)/H| ≤ b`. -/
theorem exists_forall_relIndex_normalizer_le (d c : ℕ) :
    ∃ b : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G] [IsTopologicalGroup G], finrank ℝ E ≤ d →
        (Subgroup.connectedComponentOfOne G).index ≤ c → ∀ H : Subgroup G, Finite H →
          Finite (Subgroup.centralizer (H : Set G)) →
            H.relIndex (Subgroup.normalizer (H : Set G)) ≤ b := by
  choose m hm using exists_forall_isJordanFamily_lieGroup
  let j := c * ∑ k ∈ Finset.range (d + 1), m k
  let e := j.factorial * j.factorial * (c.factorial * (c * (3 ^ d).factorial).factorial)
  refine ⟨c * (3 ^ d).factorial * e ^ d * j, ?_⟩
  intro E _ _ _ MG _ I G _ _ _ _ _ _ hd hc H hH hZ
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨A, hA⟩ := hm _ I G rfl
  have hA' : IsJordanFamily A j := hA.mono_bound (Nat.mul_le_mul
    ((index_connectedComponentOfOne G).symm.le.trans hc) (Finset.single_le_sum
      (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hd))))
  -- The normalizer `K` of `H` is finite.
  set K := Subgroup.normalizer (H : Set G) with hKdef
  have hHcl : IsClosed (H : Set G) := (Set.toFinite (H : Set G)).isClosed
  have hW : Finite (K ⧸ H.subgroupOf K) :=
    (finite_weyl_iff_finite_centralizer_quotient hG hHcl).2 inferInstance
  have hHK : H ≤ K := Subgroup.le_normalizer
  have hK : Finite K := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [← Subgroup.relIndex_mul_card H K, inf_eq_left.2 hHK]
    exact mul_ne_zero (Subgroup.index_ne_zero_of_finite (H := H.subgroupOf K)) Nat.card_pos.ne'
  -- The abelian normal subgroup `A K` of Jordan's theorem.
  have hAK := hA'.le K
  have hAcomm := hA'.comm K hK
  have hAfin : Finite (A K) := Finite.of_injective _ (Subgroup.inclusion_injective hAK)
  have hAi := hA'.relIndex_lt K hK
  have hAi0 : (A K).relIndex K ≠ 0 := Subgroup.index_ne_zero_of_finite (H := (A K).subgroupOf K)
  have hpow : ∀ a ∈ A K, a ^ e ∈ H := fun a ha =>
    pow_mem_of_commute hAcomm hAK (hHK.trans
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hAK).1 (hA'.normal K)))
      (Subgroup.index_ne_zero_of_finite (H := (A K).subgroupOf H))
      ((Subgroup.relIndex_le_of_le_right hHK hAi0).trans_lt hAi)
      (fun x hx => pow_eq_one_of_mem_centralizer I hd hc hx) ha
  have : NeZero e := ⟨by positivity⟩
  -- The elements `a` of `A K` with `aᵉ = 1`.
  let P : Subgroup G :=
    { carrier := {a | a ∈ A K ∧ a ^ e = 1}
      one_mem' := ⟨one_mem _, one_pow e⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hAcomm a ha.1 b hb.1), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hPA : P ≤ A K := fun a ha => ha.1
  have hPfin : Finite P := Finite.of_injective _ (Subgroup.inclusion_injective hPA)
  have h1 : H.relIndex (A K) ≤ c * (3 ^ d).factorial * e ^ d := by
    refine (relIndex_le_card_torsion hAcomm hpow).trans (le_trans ?_
      (card_le_of_forall_pow_eq_one I hd hc (P := P)
        (fun x hx y hy => hAcomm x hx.1 y hy.1) (e := e) fun x hx => hx.2))
    exact Nat.card_le_card_of_injective
      (fun a : {a : A K // a ^ e = 1} => (⟨a.1, a.1.2, congrArg Subtype.val a.2⟩ : P))
      fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have h2 := Subgroup.relIndex_inf_mul_relIndex H (A K) K
  rw [inf_eq_left.2 hAK] at h2
  have h3 : (H ⊓ A K).relIndex K ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := (H ⊓ A K).subgroupOf K)
  refine (Subgroup.relIndex_le_of_le_left inf_le_left h3).trans ?_
  rw [← h2]
  exact Nat.mul_le_mul h1 hAi.le

end TopComb
