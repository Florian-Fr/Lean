module

public import TopComb.BurnsideRing.CartanTori
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.SliceTheorem

/-!
# Finitely many Cartan classes in a compact Lie group

Tom Dieck, *Transformation Groups*, IV (10.19). Apply the slice theorem to
conjugation near x. Each nearby element is conjugate to x times an element of the
identity component of the centralizer of x, hence to x times an element of a fixed
maximal torus in that component. If the element generates a Cartan subgroup, the
finite Weyl condition forces the whole torus into it. Thus near x all generators of
Cartan subgroups yield at most one conjugacy class. Compactness finishes the proof.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Manifold TauCeti TauCeti.Lie
open scoped ContDiff

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

section Lie

variable [IsTopologicalGroup G] [T2Space G]

include hG

omit [T2Space G] in
/-- A small conjugation carries each nearby element into the centralizer of x.
Indeed y belongs to its own stabilizer under conjugation. -/
lemma exists_nhds_conj_mem_centralizer (x : G) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ u ∈ U, MulAut.conj u⁻¹ y ∈ Subgroup.centralizer {x} := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  let ρ : MulAction G G :=
    { smul := fun a x => a * x * a⁻¹
      one_smul := fun x => by change 1 * x * (1 : G)⁻¹ = x; simp
      mul_smul := fun a b x => by
        change a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹
        simp only [mul_inv_rev, mul_assoc] }
  let : SMul G G := ρ.toSMul
  have : ContinuousSMul G G := by
    constructor
    change Continuous (fun z : G × G => z.1 * z.2 * z.1⁻¹)
    fun_prop
  obtain ⟨V, hV, h⟩ := exists_nhds_conj_le_of_lieGroup (G := G) (𝓡 d) x hU
  refine ⟨V, hV, fun y hy => ?_⟩
  obtain ⟨u, hu, he⟩ := h y hy
  have hy' : y ∈ stabilizer G y := by
    rw [mem_stabilizer_iff]
    change y * y * y⁻¹ = y
    exact mul_inv_cancel_right _ _
  have hz := mem_stabilizer_iff.mp (he (Subgroup.mem_map.mpr ⟨y, hy', rfl⟩))
  let z := MulAut.conj u⁻¹ y
  change z * x * z⁻¹ = x at hz
  exact ⟨u, hu, Subgroup.mem_centralizer_singleton_iff.mpr
    (show Commute z x from (mul_inv_eq_iff_eq_mul.mp hz))⟩

/-- The conjugated elements can be taken in x times the identity component of
the centralizer. -/
lemma exists_nhds_conj_mem_component (x : G) :
    let C := Subgroup.centralizer ({x} : Set G)
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ (u : G) (c : C), c ∈ Subgroup.connectedComponentOfOne C ∧
      MulAut.conj u y = x * c.val := by
  let C := Subgroup.centralizer ({x} : Set G)
  have hC := isFiniteDimRealLieGroup_subgroup_of_isClosed hG C (Set.isClosed_centralizer _)
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp (hC.isOpen_connectedComponent 1)
  have hw : (1 : G) ∈ W := by
    change (1 : C) ∈ Subtype.val ⁻¹' W
    rw [he]
    exact mem_connectedComponent
  let f (z : G × G) := x⁻¹ * MulAut.conj z.1⁻¹ z.2
  have hf : Continuous f := by
    unfold f
    simp only [MulAut.conj_apply]
    fun_prop
  have hv : f ⁻¹' W ∈ 𝓝 ((1 : G), x) := (hW.preimage hf).mem_nhds (by simpa [f] using hw)
  rw [nhds_prod_eq] at hv
  obtain ⟨U, hU, V, hV, huv⟩ := Filter.mem_prod_iff.mp hv
  obtain ⟨V', hV', h⟩ := exists_nhds_conj_mem_centralizer hG x hU
  refine ⟨V ∩ V', Filter.inter_mem hV hV', fun y hy => ?_⟩
  obtain ⟨u, hu, hux⟩ := h y hy.2
  have hx : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x)
  let c : C := ⟨f (u, y), C.mul_mem (C.inv_mem hx) hux⟩
  refine ⟨u⁻¹, c, ?_, (mul_inv_cancel_left x _).symm⟩
  change c ∈ connectedComponent (1 : C)
  rw [← he]
  exact huv (show (u, y) ∈ U ×ˢ V from ⟨hu, hy.1⟩)

omit [T2Space G] in
/-- A fixed torus in a closed subgroup meets every conjugacy class of its
identity component. -/
lemma exists_torus_conj_mem {C : Subgroup G} (hc : IsClosed (C : Set G)) :
    ∃ T : Subgroup G, IsTorus T ∧ T ≤ C ∧ ∀ c : C, c ∈ Subgroup.connectedComponentOfOne C →
      ∃ a : C, MulAut.conj (a : G) (c : G) ∈ T := by
  let D := Subgroup.connectedComponentOfOne C
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  have hC := isFiniteDimRealLieGroup_subgroup_of_isClosed hG C hc
  have hD : IsClosed (D : Set C) := Subgroup.isClosed_connectedComponentOfOne
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hC D hD
  have : LieGroup (𝓡 d) ∞ D := hL
  obtain ⟨T, hT, _⟩ := exists_isMaximalTorus_mem (𝓡 d) (1 : D)
  let f := C.subtype.comp D.subtype
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨T.map f, hT.isTorus.map f hf, ?_, fun c hc => ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact t.val.2
  · let t : D := ⟨c, hc⟩
    obtain ⟨S, hS, ht⟩ := exists_isMaximalTorus_mem (𝓡 d) t
    obtain ⟨a, ha⟩ := hS.exists_map_conj_eq (𝓡 d) hT
    exact ⟨a.val, MulAut.conj a t, ha ▸ (show MulAut.conj a t ∈
      S.map (MulAut.conj a).toMonoidHom from ⟨t, ht, rfl⟩), rfl⟩

omit hG

/-- Conjugating a generator conjugates the closed cyclic subgroup it generates. -/
lemma isConjugate_closedZpowers (u y : G) :
    (closedZpowers y).IsConjugate (closedZpowers (MulAut.conj u y)) := by
  have h : Continuous (MulAut.conj u).toMonoidHom := by
    change Continuous (fun z => u * z * u⁻¹)
    fun_prop
  exact Subgroup.isConjugate_iff.mpr ⟨u,
    (MulAut.conj u).toMonoidHom.map_closedZpowers h (isClosed_closedZpowers y).isCompact⟩

omit [CompactSpace G] in
/-- In a translate xT by an element commuting with the torus T, each Cartan
generator generates the same closed subgroup. -/
lemma closedZpowers_eq_of_mem_torus {x t : G} {T : Subgroup G} (hT : IsTorus T)
    (hc : T ≤ Subgroup.centralizer {x}) (ht : t ∈ T)
    (hf : Finite (closedZpowers (x * t)).WeylGroup) :
    closedZpowers (x * t) = (Subgroup.zpowers x ⊔ T).topologicalClosure := by
  let S := closedZpowers (x * t)
  have hS : IsCartanSubgroup S :=
    ⟨isClosed_closedZpowers _, hf, ⟨x * t, mem_closedZpowers _⟩,
      (dense_zpowers_iff_closedZpowers (isClosed_closedZpowers _) _).mpr rfl⟩
  have hTS : T ≤ S := by
    apply hS.le_of_le_normalizer hT.isConnected
    intro a ha
    apply Subgroup.centralizer_le_normalizer
    have hax : Commute a x := Subgroup.mem_centralizer_singleton_iff.mp (hc ha)
    have hat : Commute a t := by
      have := hT.isMulCommutative
      exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : T) ⟨t, ht⟩)
    have hle : S ≤ Subgroup.centralizer {a} :=
      (closedZpowers_le (Set.isClosed_centralizer _)).mpr
        (Subgroup.mem_centralizer_singleton_iff.mpr (hax.mul_right hat).symm)
    exact Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (Subgroup.mem_centralizer_singleton_iff.mp (hle hb)).eq
  have hx : x ∈ S := by
    have hxt : x * t ∈ S := mem_closedZpowers _
    simpa using S.mul_mem hxt (S.inv_mem (hTS ht))
  refine le_antisymm ((closedZpowers_le (Subgroup.isClosed_topologicalClosure _)).mpr ?_)
    (Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.mpr hx) hTS) hS.1)
  apply Subgroup.le_topologicalClosure
  exact Subgroup.mul_mem _ ((le_sup_left : Subgroup.zpowers x ≤ Subgroup.zpowers x ⊔ T)
    (Subgroup.mem_zpowers x)) ((le_sup_right : T ≤ Subgroup.zpowers x ⊔ T) ht)

include hG

/-- Every point has a neighborhood in which all generators of Cartan subgroups
determine a single possible Cartan class. -/
theorem exists_nhds_cartanClass (x : G) :
    ∃ V ∈ 𝓝 x, ∃ o : OrbitType G, ∀ y ∈ V, Finite (closedZpowers y).WeylGroup →
      OrbitType.mk (closedZpowers y) = o := by
  obtain ⟨V, hV, hv⟩ := exists_nhds_conj_mem_component hG x
  obtain ⟨T, hT, hc, ht⟩ := exists_torus_conj_mem hG
    (C := Subgroup.centralizer {x}) (Set.isClosed_centralizer _)
  refine ⟨V, hV, OrbitType.mk (Subgroup.zpowers x ⊔ T).topologicalClosure, fun y hy hf => ?_⟩
  obtain ⟨u, c, h₀, hue⟩ := hv y hy
  obtain ⟨a, ha⟩ := ht c h₀
  have hax := Subgroup.mem_centralizer_singleton_iff.mp a.2
  have hx : MulAut.conj (a : G) x = x := by
    rw [MulAut.conj_apply, hax.eq, mul_inv_cancel_right]
  have h := Subgroup.isConjugate_trans (isConjugate_closedZpowers u y)
    (isConjugate_closedZpowers (a : G) (MulAut.conj u y))
  rw [hue, map_mul, hx] at h
  have hw : Finite (closedZpowers (x * MulAut.conj (a : G) (c : G))).WeylGroup :=
    Nat.finite_of_card_ne_zero (by rw [← h.weylCard_eq]; exact Nat.card_pos.ne')
  rw [← closedZpowers_eq_of_mem_torus hT hc ha hw]
  exact OrbitType.mk_eq_mk_iff.mpr h

end Lie

include hG in
/-- **IV (10.19)**. A compact Lie group has finitely many conjugacy classes of
Cartan subgroups, without a connectedness assumption. -/
theorem finite_cartanClasses_of_compactLie :
    Set.Finite (OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S}) := by
  classical
  have := hG.isTopologicalGroup
  have := hG.t2Space
  choose V hV o ho using exists_nhds_cartanClass hG
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hV x)
  refine (t.finite_toSet.image o).subset ?_
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨s, hs⟩ := hS.2.2
  obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp (ht (mem_univ (s : G)))
  have he := (dense_zpowers_iff_closedZpowers hS.1 s).mp hs
  exact ⟨x, hx, (ho x _ hv (by rw [he]; exact hS.2.1)).symm.trans (congrArg OrbitType.mk he)⟩

end TopComb.BurnsideRing
