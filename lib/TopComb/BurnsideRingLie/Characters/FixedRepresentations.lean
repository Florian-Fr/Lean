module

public import TopComb.BurnsideRingLie.Characters.EulerCharacter
public import TopComb.BurnsideRingLie.MaximalTorusOrbits
public import TopComb.GroupTheory.RepresentationDimensions

/-!
# Fixed point representations and the equivariant Euler characteristic

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.2, p. 243. For a subgroup `H`
of a topological group `G`, with Weyl group `WH = NH/H`, the assignment `V ↦ V^H` defines an
additive homomorphism `ρ_H : R(G) → R(WH)`, in analogy to the ring homomorphism
`φ̃_H : A(G) → A(WH)`, `[X] ↦ [X^H]` (2.13).

* `contFixed H`: the additive functor `V ↦ V^H` on continuous representations;
* `fixedRepHom H`: the homomorphism `ρ_H : R(G) → R(WH)`;
* `LieBurnsideRing.rank_eulerCharacter_weylFixed`: the virtual dimension of `χ_{WH}(φ̃_H(x))` is
  `φ_H(x)`; it is `|S^H|` for a finite `G`-set `S`;
* `LieBurnsideRing.rank_fixedRepHom_eulerCharacter`: the virtual dimension of `ρ_H(χ_G(x))` is a
  mean value of the character of `χ_G(x)`; it is `|S/H|` for a finite `G`-set `S`
  (`LieBurnsideRing.rank_fixedRepHom_eulerCharacter_of_finite`);
* `LieBurnsideRing.fixedRepHom_eulerCharacter_iff`: `φ̃_H` and `ρ_H` are compatible with the
  equivariant Euler characteristic for all closed subgroups `H` of the compact Lie group `G` if and
  only if `G` is a torus.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module TauCeti CategoryTheory MonoidalCategory

namespace TopComb

/-! ### The fixed space as a representation of the Weyl group -/

section Algebra

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (H : Subgroup G)

/-- The subspace `V^H` of a representation `V` of `G`. -/
abbrev invariantSubspace : Submodule k V := Representation.invariants (ρ.comp H.subtype)

/-- `v ∈ V^H` if and only if `h v = v` for all `h ∈ H`. -/
theorem mem_invariantSubspace {v : V} : v ∈ invariantSubspace ρ H ↔ ∀ h ∈ H, ρ h v = v :=
  ⟨fun hv h hh => hv ⟨h, hh⟩, fun hv h => hv h h.2⟩

/-- The normalizer `NH` carries `V^H` into itself. -/
theorem apply_mem_invariantSubspace (n : Subgroup.normalizer (H : Set G)) :
    ∀ v ∈ invariantSubspace ρ H, ρ n v ∈ invariantSubspace ρ H := fun v hv => by
  refine (mem_invariantSubspace ρ H).2 fun h hh => ?_
  have h1 := (mem_invariantSubspace ρ H).1 hv _ ((Subgroup.mem_normalizer_iff''.1 n.2 h).1 hh)
  conv_rhs => rw [← h1]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_assoc,
    mul_inv_cancel_left]

/-- **The representation of the Weyl group `WH = NH/H` on `V^H`.** -/
def weylRepresentation : Representation k (NormalizerQuotient H) (invariantSubspace ρ H) :=
  QuotientGroup.lift (H.subgroupOf (Subgroup.normalizer (H : Set G)))
    { toFun := fun n => (ρ n).restrict (apply_mem_invariantSubspace ρ H n)
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        change ρ ((1 : Subgroup.normalizer (H : Set G)) : G) v.1 = v.1
        rw [Subgroup.coe_one, map_one, one_apply_eq_self])
      map_mul' := fun n m => LinearMap.ext fun v => Subtype.ext (by
        change ρ ((n * m : Subgroup.normalizer (H : Set G)) : G) v.1 = ρ n (ρ m v.1)
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]) }
    fun n hn => LinearMap.ext fun v => Subtype.ext ((mem_invariantSubspace ρ H).1 v.2 n hn)

/-- The class of `n ∈ NH` acts on `V^H` by the action of `n` on `V`. -/
@[simp]
theorem coe_weylRepresentation_mk (n : Subgroup.normalizer (H : Set G))
    (v : invariantSubspace ρ H) :
    (weylRepresentation ρ H (n : NormalizerQuotient H) v : V) = ρ n v := rfl

end Algebra

/-! ### The functor `V ↦ V^H` -/

section Functor

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {G : Type v} [Group G] [TopologicalSpace G]
  (H : Subgroup G)

/-- The representation of `WH` on `V^H` is continuous if `V` is a continuous representation. -/
theorem isContinuous_weylRepresentation (V : ContFDRep k G) :
    FDRep.isContinuous k (NormalizerQuotient H) (FDRep.of (weylRepresentation V.obj.ρ H)) := by
  refine FDRep.isContinuous_iff.2 fun f v => ?_
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have h := (FDRep.isContinuous_iff.1 V.property F v.1).comp
    (continuous_subtype_val (p := fun g => g ∈ Subgroup.normalizer (H : Set G)))
  refine h.congr fun n => ?_
  exact LinearMap.congr_fun hF (weylRepresentation V.obj.ρ H (n : NormalizerQuotient H) v)

omit [TopologicalSpace k] [TopologicalSpace G] in
/-- An equivariant map `V → W` maps `V^H` into `W^H`. -/
theorem hom_mem_invariantSubspace {V W : FDRep k G} (f : V ⟶ W) :
    ∀ v ∈ invariantSubspace V.ρ H, f.hom.hom.hom v ∈ invariantSubspace W.ρ H := fun v hv =>
  (mem_invariantSubspace W.ρ H).2 fun h hh => by
    rw [← LinearMap.comp_apply, ← FDRep.hom_hom_hom_comm, LinearMap.comp_apply,
      (mem_invariantSubspace V.ρ H).1 hv h hh]

/-- The equivariant map `V^H → W^H` of representations of `WH` induced by an equivariant map
`V → W` of representations of `G`. -/
def fixedHom {V W : FDRep k G} (f : V ⟶ W) :
    FDRep.of (weylRepresentation V.ρ H) ⟶ FDRep.of (weylRepresentation W.ρ H) where
  hom := FGModuleCat.ofHom (f.hom.hom.hom.restrict (hom_mem_invariantSubspace H f))
  comm g := FGModuleCat.hom_ext <| by
    rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
      FDRep.hom_hom_action_ρ, FDRep.of_ρ', FDRep.of_ρ']
    induction g using QuotientGroup.induction_on with | H n => ?_
    exact LinearMap.ext fun v => Subtype.ext
      (LinearMap.congr_fun (FDRep.hom_hom_hom_comm f (n : G)) v.1)

/-- **The functor `V ↦ V^H`** from the continuous representations of `G` to those of the Weyl group
`WH = NH/H`. -/
def contFixed : ContFDRep k G ⥤ ContFDRep k (NormalizerQuotient H) :=
  (FDRep.isContinuous k (NormalizerQuotient H)).lift
    { obj := fun V => FDRep.of (weylRepresentation V.obj.ρ H)
      map := fun f => fixedHom H f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
    (isContinuous_weylRepresentation H)

/-- The functor `V ↦ V^H` is additive. -/
instance contFixed_additive : (contFixed (k := k) H).Additive where
  map_add := rfl

end Functor

/-! ### The homomorphism `ρ_H` -/

section Hom

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k] {G : Type v} [Group G]
  [TopologicalSpace G]

/-- **The homomorphism `ρ_H : R(G) → R(WH)`**, `V ↦ V^H` (tom Dieck, *Transformation Groups*, p.
243), of the additive groups of the representation rings. -/
def fixedRepHom (H : Subgroup G) : contRepRing k G →+ contRepRing k (NormalizerQuotient H) :=
  SplitK0.map (contFixed H)

/-- `ρ_H(V) = V^H`. -/
theorem fixedRepHom_of (H : Subgroup G) (V : ContFDRep k G) :
    fixedRepHom H (SplitK0.of V) = SplitK0.of ((contFixed H).obj V) := SplitK0.map_of _ V

/-- `ρ_H(1) = 1`. -/
theorem fixedRepHom_one (H : Subgroup G) : fixedRepHom (k := k) H 1 = 1 := by
  have h (v : (𝟙_ (FDRep k G) : FDRep k G)) : v ∈ invariantSubspace (𝟙_ (FDRep k G)).ρ H :=
    (mem_invariantSubspace _ H).2 fun g _ => by rw [FDRep.tensorUnit_ρ]; rfl
  rw [SplitK0.one_def, fixedRepHom_of, SplitK0.one_def]
  let e : (FDRep.of (weylRepresentation (𝟙_ (FDRep k G)).ρ H)) ≃ₗ[k]
      (𝟙_ (FDRep k (NormalizerQuotient H)) : FDRep k (NormalizerQuotient H)) :=
    LinearEquiv.ofTop _ (Submodule.eq_top_iff'.2 h)
  refine SplitK0.of_congr ((FDRep.isContinuous k (NormalizerQuotient H)).isoMk
    (LinearEquiv.toFDRepIso e fun g v => ?_))
  induction g using QuotientGroup.induction_on with | H n => ?_
  rfl

/-- `ρ_H(n) = n` for integers `n`. -/
theorem fixedRepHom_intCast (H : Subgroup G) (n : ℤ) : fixedRepHom (k := k) H n = n := by
  rw [← zsmul_one, map_zsmul, fixedRepHom_one, zsmul_one]

/-- **The virtual dimension of `ρ_H(y)`** for the inflation `y` of an element `x ∈ R(G/N; k)`,
where `G/N` is finite: it is the dimension function of `x` at the image of `H` in `G/N`. -/
theorem rank_fixedRepHom_inflation [CharZero k] [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : IsOpen (N : Set G)) [Fintype (G ⧸ N)] (H : Subgroup G) (x : repRing k (G ⧸ N)) :
    repRingCharacter k _ (contRepRingToRepRing k _ (fixedRepHom H (inflation N hN x))) 1 =
      (BorelSmith.dim k (G ⧸ N) x (H.map (QuotientGroup.mk' N)) : k) := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  refine DFunLike.congr_fun (f := (((Pi.evalRingHom (fun _ => k) 1).comp
    ((repRingCharacter k _).comp (contRepRingToRepRing k _))).toAddMonoidHom.comp
      (fixedRepHom H)).comp (inflation N hN).toAddMonoidHom)
    (g := ((Int.castAddHom k).comp (Pi.evalAddMonoidHom (fun _ => ℤ)
      (H.map (QuotientGroup.mk' N)))).comp (BorelSmith.dim k (G ⧸ N)).toAddMonoidHom)
    (SplitK0.hom_ext fun V => ?_) x
  change repRingCharacter k _ (contRepRingToRepRing k _
      (fixedRepHom H (inflation N hN (SplitK0.of V)))) 1 =
    (BorelSmith.dim k (G ⧸ N) (SplitK0.of V) (H.map (QuotientGroup.mk' N)) : k)
  rw [inflation_of N hN V (FDRep.isContinuous_of_discreteTopology V), fixedRepHom_of,
    contRepRingToRepRing_of, repRingCharacter_of, FDRep.char_one, BorelSmith.dim_of,
    Int.cast_natCast]
  have heq : invariantSubspace (V.ρ.comp (QuotientGroup.mk' N)) H =
      invariantSubspace V.ρ (H.map (QuotientGroup.mk' N)) := Submodule.ext fun v => by
    refine (mem_invariantSubspace _ H).trans (Iff.trans ?_ (mem_invariantSubspace V.ρ _).symm)
    constructor
    · rintro h _ ⟨g, hg, rfl⟩
      exact h g hg
    · exact fun h g hg => h _ ⟨g, hg, rfl⟩
  exact congrArg (Nat.cast (R := k)) (LinearEquiv.ofEq _ _ heq).finrank_eq

end Hom

/-! ### Comparison with the homomorphism `φ̃_H : A(G) → A(WH)` -/

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

variable (k : Type) [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The closed subgroup generated by `1` is the trivial subgroup. -/
theorem _root_.TopComb.SubgroupSpace.toSubgroup_closedCyclic_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] :
    (SubgroupSpace.closedCyclic (1 : G)).toSubgroup = ⊥ := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ ?_ isClosed_singleton) bot_le
  rw [Subgroup.zpowers_one_eq_bot]

/-- **The virtual dimension of `χ_{WH}(φ̃_H(x))` is `φ_H(x)`.** For a finite `G`-set `S` it is the
number of elements of `S^H`, the dimension of `k(S^H)` (tom Dieck, *Transformation Groups*, p. 243).
-/
theorem rank_eulerCharacter_weylFixed (H : SubgroupSpace G) (x : LieBurnsideRing G) :
    repRingCharacter k _ (contRepRingToRepRing k _ (eulerCharacter k _ (weylFixed H x))) 1 =
      (mark H x : k) := by
  rw [character_eulerCharacter, mark_weylFixed]
  refine congrArg (fun K => ((mark K x : ℤ) : k)) (SubgroupSpace.toSubgroup_injective ?_)
  change weylPreimage H.toSubgroup (SubgroupSpace.closedCyclic 1).toSubgroup = H.toSubgroup
  rw [SubgroupSpace.toSubgroup_closedCyclic_one]
  exact BurnsideRing.weylPreimage_bot _

/-- **The virtual dimension of `ρ_H(χ_G(x))`** is the mean value of the character of
`χ_G(x) ∈ R(G/G₀; k)` on the image of `H` in the finite group `G/G₀`. -/
theorem rank_fixedRepHom_eulerCharacter [Fintype (G ⧸ Subgroup.connectedComponentOfOne G)]
    (H : Subgroup G) (x : LieBurnsideRing G)
    [Fintype (H.map (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)))] :
    ∑ q : H.map (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)),
        repRingCharacter k _ (componentEulerCharacter k G x) q =
      (Nat.card (H.map (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G))) : k) *
        repRingCharacter k _ (contRepRingToRepRing k _
          (fixedRepHom H (eulerCharacter k G x))) 1 := by
  rw [eulerCharacter_eq_inflation, rank_fixedRepHom_inflation, ← BorelSmith.sum_character]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The identity component of `G` acts trivially on a finite Hausdorff `G`-space. -/
theorem _root_.TopComb.smul_eq_of_mem_connectedComponentOfOne {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X] [Finite X]
    [MulAction G X] [ContinuousSMul G X] {g : G} (hg : g ∈ Subgroup.connectedComponentOfOne G)
    (x : X) : g • x = x := by
  have h := (isPreconnected_connectedComponent (x := (1 : G))).image (fun g => g • x)
    (continuous_id.smul continuous_const).continuousOn
  exact (h.subsingleton ⟨g, hg, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩).trans (one_smul G x)

/-- **Finite `G`-sets** (tom Dieck, *Transformation Groups*, p. 243): the virtual dimension of
`ρ_H(χ_G[S])`, i.e. the dimension of `k(S)^H`, is the number of elements of `S/H`. By
`rank_eulerCharacter_weylFixed` the dimension of `k(S^H)` is the number of elements of `S^H`. -/
theorem rank_fixedRepHom_eulerCharacter_of_finite (H : Subgroup G) (S : CompactGENR G) [Finite S] :
    repRingCharacter k _ (contRepRingToRepRing k _
      (fixedRepHom H (eulerCharacter k G (ofGENR S)))) 1 =
        (Nat.card (orbitRel.Quotient H S) : k) := by
  classical
  have := S.isGENR.continuousSMul
  have := S.isGENR.isENR.metrizableSpace
  have := finite_quotient_connectedComponentOfOne (G := G)
  have := Fintype.ofFinite (G ⧸ Subgroup.connectedComponentOfOne G)
  have := Fintype.ofFinite S
  let N := Subgroup.connectedComponentOfOne G
  let _ : MulAction (G ⧸ N) S := MulAction.compHom S
    (QuotientGroup.lift N (MulAction.toPermHom G S) fun g hg =>
      Equiv.ext fun x => smul_eq_of_mem_connectedComponentOfOne hg x)
  have hsmul (g : G) (x : S) : (g : G ⧸ N) • x = g • x := rfl
  let K := H.map (QuotientGroup.mk' N)
  have hcard : (Nat.card K : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_left_cancel₀ hcard ((rank_fixedRepHom_eulerCharacter k H _).symm.trans ?_)
  have hchar (q : K) : repRingCharacter k _ (componentEulerCharacter k G (ofGENR S)) q =
      (Fintype.card (fixedBy S q) : k) := by
    obtain ⟨_, g, hg, rfl⟩ := q
    refine (character_componentEulerCharacter k (ofGENR S) g).trans ?_
    rw [mark_closedCyclic_ofGENR, (Cech.eulerChar_of_finite _).2, Int.cast_natCast,
      ← Nat.card_eq_fintype_card]
    rfl
  have horb : Nat.card (orbitRel.Quotient H S) = Fintype.card (orbitRel.Quotient K S) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Quotient.congr (Equiv.refl S) fun a b => ?_)
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨⟨(h : G ⧸ N), h, h.2, rfl⟩, hh⟩
    · rintro ⟨⟨_, h, hh, rfl⟩, hq⟩
      exact ⟨⟨h, hh⟩, hq⟩
  rw [Finset.sum_congr rfl fun q _ => hchar q, ← Nat.cast_sum,
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K S, horb, Nat.cast_mul, mul_comm,
    Nat.card_eq_fintype_card]

/-- An element of `A(G)` with constant value `n` on the closed subgroups generated by one element
has the equivariant Euler characteristic `n`. -/
theorem eulerCharacter_eq_intCast {x : LieBurnsideRing G} {n : ℤ}
    (h : ∀ g : G, mark (.closedCyclic g) x = n) : eulerCharacter k G x = n := by
  rw [← sub_eq_zero, ← map_intCast (eulerCharacter k G) n, ← map_sub, eulerCharacter_eq_zero_iff]
  intro g
  rw [map_sub, h, map_intCast, Int.cast_id, sub_self]

/-- **`φ̃_G` and `ρ_G` are not compatible** if `G` is not a torus: for a maximal torus `T` of `G`
the virtual dimension of `ρ_G(χ_G[G/T])` is not zero, whereas `φ_G[G/T] = 0`. -/
theorem fixedRepHom_eulerCharacter_orbit_ne {T : SubgroupSpace G}
    (hT : Lie.IsMaximalTorus T.toSubgroup) (h : ¬ Lie.IsTorus (⊤ : Subgroup G)) :
    fixedRepHom (SubgroupSpace.mk (⊤ : Subgroup G) isClosed_univ).toSubgroup
        (eulerCharacter k G (orbit T)) ≠
      eulerCharacter k _ (weylFixed (.mk ⊤ isClosed_univ) (orbit T)) := by
  classical
  intro heq
  have := finite_quotient_connectedComponentOfOne (G := G)
  have := Fintype.ofFinite (G ⧸ Subgroup.connectedComponentOfOne G)
  have hle : T.toSubgroup ≤ Subgroup.connectedComponentOfOne G := fun t ht =>
    hT.isTorus.isConnected.isPreconnected.subset_connectedComponent (one_mem _) ht
  have h0 : mark (.mk (⊤ : Subgroup G) isClosed_univ) (orbit T) = 0 := by
    have : IsEmpty (fixedSubMulAction (⊤ : Subgroup G) (G ⧸ T.toSubgroup)) := by
      refine ⟨fun ⟨q, hq⟩ => ?_⟩
      induction q using QuotientGroup.induction_on with | H g => ?_
      refine h ((?_ : (⊤ : Subgroup G) = T.toSubgroup) ▸ hT.isTorus)
      refine (eq_top_iff.2 fun t _ => ?_).symm
      simpa [mul_assoc] using (mem_fixedSubMulAction_mk_iff g).1 hq (g * t * g⁻¹) trivial
    exact Cech.eulerChar_of_isEmpty (fixedSubMulAction (⊤ : Subgroup G) (G ⧸ T.toSubgroup)) ∅
  have h1 := rank_eulerCharacter_weylFixed k (.mk (⊤ : Subgroup G) isClosed_univ) (orbit T)
  rw [← heq, h0, Int.cast_zero] at h1
  have h2 := rank_fixedRepHom_eulerCharacter k (⊤ : Subgroup G) (orbit T)
  rw [show repRingCharacter k _ (contRepRingToRepRing k _ (fixedRepHom (⊤ : Subgroup G)
    (eulerCharacter k G (orbit T)))) 1 = 0 from h1, mul_zero, Finset.sum_eq_single 1] at h2
  · have h3 := character_componentEulerCharacter k (orbit T) (1 : G)
    have h4 : mark (.closedCyclic (1 : G)) (orbit T) =
        Nat.card (NormalizerQuotient T.toSubgroup) := by
      rw [mark_orbit, SubgroupSpace.toSubgroup_closedCyclic_one,
        fixedEulerChar_quotient_eq_eulerChar hG.out Lie.isTorus_bot T.isClosed_toSubgroup,
        cechEulerChar_quotient_maximalTorus hG.out hT]
    have h5 : (mark (.closedCyclic (1 : G)) (orbit T) : k) = 0 := h3.symm.trans h2
    rw [h4, Int.cast_natCast, Nat.cast_eq_zero] at h5
    exact relIndex_normalizer_maximalTorus_ne_zero hG.out hT h5
  · rintro ⟨_, g, hgt, rfl⟩ - hg
    refine (character_componentEulerCharacter k (orbit T) g).trans ?_
    have hempty : IsEmpty (fixedSubMulAction (SubgroupSpace.closedCyclic g).toSubgroup
        (G ⧸ T.toSubgroup)) := by
      refine ⟨fun ⟨q, hq⟩ => hg (Subtype.ext ((QuotientGroup.eq_one_iff g).2 ?_))⟩
      induction q using QuotientGroup.induction_on with | H x => ?_
      have hx := hle ((mem_fixedSubMulAction_mk_iff x).1 hq g
        (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)))
      simpa [mul_assoc] using
        (inferInstance : (Subgroup.connectedComponentOfOne G).Normal).conj_mem _ hx x
    rw [mark_orbit, fixedEulerChar, Cech.eulerChar_of_isEmpty, Int.cast_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **`φ̃_H` and `ρ_H` are compatible with the equivariant Euler characteristic**,
`ρ_H(χ_G(x)) = χ_{WH}(φ̃_H(x))` for all closed subgroups `H` of the compact Lie group `G` and all
`x ∈ A(G)`, if and only if `G` is a torus (tom Dieck, *Transformation Groups*, p. 243). -/
theorem fixedRepHom_eulerCharacter_iff :
    (∀ (H : SubgroupSpace G) (x : LieBurnsideRing G),
      fixedRepHom H.toSubgroup (eulerCharacter k G x) = eulerCharacter k _ (weylFixed H x)) ↔
        Lie.IsTorus (⊤ : Subgroup G) := by
  constructor
  · intro h
    by_contra hT
    obtain ⟨T, hT', -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG.out isClosed_univ
      (K := ⊤) Lie.isTorus_bot bot_le
    rw [isMaximalTorusOf_top_iff] at hT'
    exact fixedRepHom_eulerCharacter_orbit_ne k (T := .mk T hT'.isTorus.isClosed) hT' hT (h _ _)
  · intro hT H x
    have hx (S : SubgroupSpace G) : mark S x = mark (.mk ⊤ isClosed_univ) x :=
      apply_eq_of_torus x (.of_isTorus hG.out S.isClosed_toSubgroup le_top hT)
    rw [eulerCharacter_eq_intCast k fun g => hx _, fixedRepHom_intCast]
    exact (eulerCharacter_eq_intCast k fun g => (mark_weylFixed H _ x).trans (hx _)).symm

end LieBurnsideRing

end TopComb
