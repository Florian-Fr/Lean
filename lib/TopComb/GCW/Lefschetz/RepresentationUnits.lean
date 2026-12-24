module

public import TopComb.GCW.Lefschetz.FiniteOrderDeterminant
public import TopComb.BurnsideRing.CartanCharacters
public import TopComb.BurnsideRing.Congruences
public import TopComb.TransformationGroups.OrbitStructure

/-!
# Units of the Burnside ring from real representations

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.10), pp. 242–243, for finite groups.
Let `G` be a finite group and `V` a finite-dimensional real representation of `G`.

* The function `H ↦ (-1)^(dim V^H)` satisfies Dress' congruences for the Burnside ring
  (`dressCongruences_neg_one_pow`): for `w ∈ WH = NH/H` one has
  `(-1)^(dim (V^H)^w) = (-1)^(dim V^H) det (w | V^H)`, and the sum of the values of the homomorphism
  `det : WH → {±1}` is `0` or `|WH|`.
* `representationUnit ρ = e(V)` is the element of `A(G)` with `φ_H(e(V)) = (-1)^(dim V^H)`
  (`mark_representationUnit`). It satisfies `e(V)² = 1` (`representationUnit_sq`).
* `unitHom : R(G; ℝ) → A(G)ˣ`, `[V] ↦ e(V)`, is a homomorphism from the additive group of the real
  representation ring to the group of units of `A(G)`.
-/

@[expose] public section

noncomputable section

open Module CategoryTheory Limits TauCeti

namespace TopComb

/-! ### Fixed spaces of representations -/

section FixedSpace

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)

/-- The fixed space `V^H` of a subgroup `H` in a real representation `V` of `G`. -/
def repFixedSpace (H : Subgroup G) : Submodule ℝ V :=
  Representation.invariants (ρ.comp H.subtype : Representation ℝ H V)

/-- `v ∈ V^H` if and only if `h v = v` for all `h ∈ H`. -/
theorem mem_repFixedSpace {H : Subgroup G} {v : V} :
    v ∈ repFixedSpace ρ H ↔ ∀ g ∈ H, ρ g v = v :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

/-- `dim V^H` depends only on the conjugacy class of `H`. -/
theorem finrank_repFixedSpace_of_mk_eq {H K : Subgroup G} (h : OrbitType.mk H = OrbitType.mk K) :
    finrank ℝ (repFixedSpace ρ H) = finrank ℝ (repFixedSpace ρ K) := by
  obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  have hinv : ∀ (g : G) (v : V), ρ g⁻¹ (ρ g v) = v := fun g v => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hinv' : ∀ (g : G) (v : V), ρ g (ρ g⁻¹ v) = v := fun g v => by
    simp
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap (ρ a) (ρ a⁻¹) (LinearMap.ext (hinv' a))
    (LinearMap.ext (hinv a))
  have hm : (repFixedSpace ρ H).map (e : V →ₗ[ℝ] V) =
      repFixedSpace ρ (H.map (MulAut.conj a).toMonoidHom) := by
    ext v
    rw [Submodule.mem_map, mem_repFixedSpace]
    constructor
    · rintro ⟨w, hw, rfl⟩ _ ⟨g, hg, rfl⟩
      change ρ (a * g * a⁻¹) (ρ a w) = ρ a w
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hinv,
        (mem_repFixedSpace ρ).1 hw g hg]
    · intro hv
      refine ⟨ρ a⁻¹ v, (mem_repFixedSpace ρ).2 fun g hg => ?_, hinv' a v⟩
      have h1 := hv _ ⟨g, hg, rfl⟩
      change ρ (a * g * a⁻¹) v = v at h1
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
      conv_rhs => rw [← h1]
      rw [hinv]
  rw [← hm]
  exact (LinearEquiv.finrank_map_eq e _).symm

variable (H : Subgroup G)

/-- The normalizer `NH` carries `V^H` to itself. -/
theorem rho_mem_repFixedSpace (n : Subgroup.normalizer (H : Set G)) :
    ∀ v ∈ repFixedSpace ρ H, ρ n v ∈ repFixedSpace ρ H := by
  intro v hv
  refine (mem_repFixedSpace ρ).2 fun h hh => ?_
  have hn : (n : G)⁻¹ * h * n ∈ H := by
    have := (Subgroup.mem_normalizer_iff'' (H := H)).mp n.2 h
    simpa [mul_assoc] using this.mp hh
  have h1 := (mem_repFixedSpace ρ).1 hv _ hn
  have h2 : ρ h (ρ n v) = ρ n (ρ ((n : G)⁻¹ * h * n) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  rw [h2, h1]

/-- The action of the normalizer `NH` on `V^H`. -/
def normalizerRep : Subgroup.normalizer (H : Set G) →* Module.End ℝ (repFixedSpace ρ H) where
  toFun n := (ρ n).restrict (rho_mem_repFixedSpace ρ H n)
  map_one' := LinearMap.ext fun v => Subtype.ext (by
    change ρ ((1 : Subgroup.normalizer (H : Set G)) : G) v.1 = v.1
    rw [Subgroup.coe_one, map_one, one_apply_eq_self])
  map_mul' n m := LinearMap.ext fun v => Subtype.ext (by
    change ρ ((n * m : Subgroup.normalizer (H : Set G)) : G) v.1 = ρ n (ρ m v.1)
    rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp])

/-- The action of the Weyl group `WH = NH/H` on `V^H`. -/
def weylRep : H.WeylGroup →* Module.End ℝ (repFixedSpace ρ H) :=
  H.normalizerQuotientLift (normalizerRep ρ H) fun n hn =>
    LinearMap.ext fun v => Subtype.ext ((mem_repFixedSpace ρ).1 v.2 n hn)

/-- `(V^H)^w = V^(⟨w⟩H)` for `w ∈ WH`, where `⟨w⟩H ≤ NH` is the preimage of `⟨w⟩`. -/
theorem mem_repFixedSpace_weylPreimage (w : H.WeylGroup) (v : repFixedSpace ρ H) :
    v.1 ∈ repFixedSpace ρ (weylPreimage H (Subgroup.zpowers w)) ↔ weylRep ρ H w v = v := by
  rw [mem_repFixedSpace]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    exact Subtype.ext (h _ ⟨n, Subgroup.mem_zpowers _, rfl⟩)
  · rintro h _ ⟨n, hn, rfl⟩
    have h1 : ∀ x ∈ Subgroup.zpowers w, weylRep ρ H x v = v := by
      let S : Subgroup H.WeylGroup :=
        { carrier := {x | weylRep ρ H x v = v}
          one_mem' := by
            change weylRep ρ H 1 v = v
            rw [map_one, one_apply_eq_self]
          mul_mem' := fun {x y} hx hy => by
            change weylRep ρ H (x * y) v = v
            rw [map_mul, mul_apply_eq_comp, show weylRep ρ H y v = v from hy]
            exact hx
          inv_mem' := fun {x} hx => by
            change weylRep ρ H x⁻¹ v = v
            conv_lhs => rw [← show weylRep ρ H x v = v from hx]
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] }
      exact fun x hx => (Subgroup.zpowers_le (H := S)).2 h hx
    exact congrArg Subtype.val (h1 _ hn)

end FixedSpace

/-! ### The congruences -/

section Congruence

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ρ : Representation ℝ G V)

/-- `(-1)^(dim V^(⟨w⟩H)) = (-1)^(dim V^H) det (w | V^H)` for `w ∈ WH`. -/
theorem neg_one_pow_finrank_weylPreimage (H : Subgroup G) (w : H.WeylGroup) :
    (-1 : ℝ) ^ finrank ℝ (repFixedSpace ρ (weylPreimage H (Subgroup.zpowers w))) =
      (-1) ^ finrank ℝ (repFixedSpace ρ H) * LinearMap.det (weylRep ρ H w) := by
  let W := (repFixedSpace ρ (weylPreimage H (Subgroup.zpowers w))).comap
    (repFixedSpace ρ H).subtype
  have hle : repFixedSpace ρ (weylPreimage H (Subgroup.zpowers w)) ≤ repFixedSpace ρ H :=
    fun v hv => (mem_repFixedSpace ρ).2 fun g hg =>
      (mem_repFixedSpace ρ).1 hv g (le_weylPreimage H _ hg)
  rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  refine neg_one_pow_finrank_fixed (m := Nat.card H.WeylGroup) Nat.card_pos.ne' ?_ W
    fun v => mem_repFixedSpace_weylPreimage ρ H w v
  rw [← map_pow, pow_card_eq_one', map_one]

/-- The function `(H) ↦ (-1)^(dim V^H)` on the orbit types. -/
def signFunction (o : OrbitType G) : ℤ := (-1) ^ finrank ℝ (repFixedSpace ρ o.out)

omit [Finite G] [FiniteDimensional ℝ V] in
/-- The value of the sign function at the type `(H)` is `(-1)^(dim V^H)`. -/
theorem signFunction_mk (H : Subgroup G) :
    signFunction ρ (OrbitType.mk H) = (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  rw [signFunction, finrank_repFixedSpace_of_mk_eq ρ (OrbitType.mk_out (OrbitType.mk H))]

/-- **The function `(H) ↦ (-1)^(dim V^H)` satisfies the congruences of the Burnside ring.** -/
theorem dressCongruences_neg_one_pow : BurnsideRing.DressCongruences (signFunction ρ) := by
  intro H
  have := Fintype.ofFinite H.WeylGroup
  let χ : H.WeylGroup →* ℝ := (LinearMap.det).comp (weylRep ρ H)
  have hsum : ((∑ᶠ w : H.WeylGroup,
      signFunction ρ (OrbitType.mk (weylPreimage H (Subgroup.zpowers w))) : ℤ) : ℝ) =
      (-1) ^ finrank ℝ (repFixedSpace ρ H) * ∑ w, χ w := by
    rw [finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [signFunction_mk, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact neg_one_pow_finrank_weylPreimage ρ H w
  classical
  rw [sum_hom_units] at hsum
  split_ifs at hsum
  · refine ⟨(-1) ^ finrank ℝ (repFixedSpace ρ H), ?_⟩
    have h : ((∑ᶠ w : H.WeylGroup,
      signFunction ρ (OrbitType.mk (weylPreimage H (Subgroup.zpowers w))) : ℤ) : ℝ) =
        (((Nat.card H.WeylGroup : ℤ) * (-1) ^ finrank ℝ (repFixedSpace ρ H) : ℤ) : ℝ) := by
      rw [hsum, Nat.card_eq_fintype_card, mul_comm]
      push_cast
      rfl
    exact_mod_cast h
  · rw [Nat.cast_zero, mul_zero] at hsum
    rw [Int.cast_eq_zero.1 hsum]
    exact dvd_zero _

end Congruence

/-! ### The units -/

namespace BurnsideRing

section Unit

variable {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)

/-- There is an element of `A(G)` with the marks `(-1)^(dim V^H)`. -/
theorem exists_mark_eq_neg_one_pow : ∃ x : BurnsideRing G, ∀ H : Subgroup G,
    mark H x = (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  obtain ⟨x, hx⟩ := (mem_range_ghostHom_iff _).2 (dressCongruences_neg_one_pow ρ)
  exact ⟨x, fun H => by rw [← signFunction_mk, ← hx, ghostHom_apply_mk]⟩

/-- **The element `e(V)`** of the Burnside ring of a real representation `V`: the element with the
marks `φ_H(e(V)) = (-1)^(dim V^H)`. -/
def representationUnit : BurnsideRing G := (exists_mark_eq_neg_one_pow ρ).choose

/-- `φ_H(e(V)) = (-1)^(dim V^H)`. -/
@[simp]
theorem mark_representationUnit (H : Subgroup G) :
    mark H (representationUnit ρ) = (-1) ^ finrank ℝ (repFixedSpace ρ H) :=
  (exists_mark_eq_neg_one_pow ρ).choose_spec H

/-- `e(V)` is the only element of `A(G)` with the marks `(-1)^(dim V^H)`. -/
theorem representationUnit_unique {x : BurnsideRing G}
    (h : ∀ H : Subgroup G, mark H x = (-1) ^ finrank ℝ (repFixedSpace ρ H)) :
    x = representationUnit ρ :=
  ext_mark fun H => by rw [h, mark_representationUnit]

/-- `e(V)² = 1`. -/
theorem representationUnit_sq : representationUnit ρ ^ 2 = 1 :=
  ext_mark fun H => by
    rw [map_pow, mark_representationUnit, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow,
      map_one]

/-- `e(V)` as a unit of the Burnside ring; it is its own inverse. -/
def representationUnits : (BurnsideRing G)ˣ :=
  ⟨representationUnit ρ, representationUnit ρ, by rw [← sq, representationUnit_sq],
    by rw [← sq, representationUnit_sq]⟩

/-- The unit `e(V)` as an element of `A(G)`. -/
@[simp]
theorem coe_representationUnits :
    ((representationUnits ρ : (BurnsideRing G)ˣ) : BurnsideRing G) = representationUnit ρ := rfl

/-- `e(V)` depends only on the dimensions of the fixed spaces. -/
theorem representationUnit_congr {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (σ : Representation ℝ G W)
    (h : ∀ H : Subgroup G, finrank ℝ (repFixedSpace ρ H) = finrank ℝ (repFixedSpace σ H)) :
    representationUnit ρ = representationUnit σ :=
  representationUnit_unique σ fun H => by rw [mark_representationUnit, h]

/-- `e(V ⊕ W) = e(V) e(W)`. -/
theorem representationUnit_prod {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (σ : Representation ℝ G W) :
    representationUnit (ρ.prod σ) = representationUnit ρ * representationUnit σ := by
  refine (representationUnit_unique _ fun H => ?_).symm
  rw [map_mul, mark_representationUnit, mark_representationUnit, ← pow_add,
    ← Module.finrank_prod]
  have hmem : ∀ z : V × W, z ∈ repFixedSpace (ρ.prod σ) H ↔
      z.1 ∈ repFixedSpace ρ H ∧ z.2 ∈ repFixedSpace σ H := by
    intro z
    simp only [mem_repFixedSpace, ← forall₂_and]
    exact forall₂_congr fun g _ => Prod.ext_iff
  let e : repFixedSpace (ρ.prod σ) H ≃ₗ[ℝ] repFixedSpace ρ H × repFixedSpace σ H :=
    { toFun := fun z => (⟨z.1.1, ((hmem z.1).1 z.2).1⟩, ⟨z.1.2, ((hmem z.1).1 z.2).2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), (hmem _).2 ⟨z.1.2, z.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]

end Unit

/-! ### The homomorphism on the real representation ring -/

section RepresentationRing

variable {G : Type*} [Group G] [Finite G]

/-- `dim V^H = |H|⁻¹ ∑_{h ∈ H} χ_V(h)`. -/
theorem finrank_repFixedSpace_eq_average (V : FDRep ℝ G) (H : Subgroup G) [Fintype H] :
    (finrank ℝ (repFixedSpace V.ρ H) : ℝ) =
      (Nat.card H : ℝ)⁻¹ * ∑ h : H, repRingCharacter ℝ G (SplitK0.of V) h := by
  have : Invertible (Nat.card H : ℝ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have h := FDRep.average_char_eq_finrank_invariants
    (FDRep.of (V.ρ.comp H.subtype : Representation ℝ H V))
  refine h.symm.trans (congrArg _ (Finset.sum_congr rfl fun g _ => ?_))
  rw [repRingCharacter_of]
  rfl

/-- `V ↦ e(V)` as an additive invariant of the real representations of `G`. -/
def unitInvariant (G : Type*) [Group G] [Finite G] :
    SplitK0.AdditiveInvariant (FDRep ℝ G) (Additive (BurnsideRing G)ˣ) where
  obj V := Additive.ofMul (representationUnits V.ρ)
  map_iso V W e := by
    refine congrArg Additive.ofMul (Units.ext (representationUnit_congr _ _ fun H => ?_))
    have := Fintype.ofFinite H
    have h := finrank_repFixedSpace_eq_average V H
    rw [SplitK0.of_congr e, ← finrank_repFixedSpace_eq_average W H] at h
    exact_mod_cast h
  map_biprod V W := by
    refine congrArg Additive.ofMul (Units.ext (ext_mark fun H => ?_))
    have := Fintype.ofFinite H
    have h := finrank_repFixedSpace_eq_average (V ⊞ W) H
    rw [SplitK0.of_biprod, map_add] at h
    simp only [Pi.add_apply] at h
    rw [Finset.sum_add_distrib, mul_add, ← finrank_repFixedSpace_eq_average V H,
      ← finrank_repFixedSpace_eq_average W H] at h
    have h' : finrank ℝ (repFixedSpace (V ⊞ W).ρ H) =
        finrank ℝ (repFixedSpace V.ρ H) + finrank ℝ (repFixedSpace W.ρ H) := by
      exact_mod_cast h
    change mark H (representationUnit (V ⊞ W).ρ) =
      mark H (representationUnit V.ρ * representationUnit W.ρ)
    rw [map_mul, mark_representationUnit, mark_representationUnit, mark_representationUnit, h',
      pow_add]

/-- **The homomorphism `ν : R(G; ℝ) → A(G)ˣ`**, `[V] ↦ e(V)` (tom Dieck IV (2.10)), from the
additive group of the real representation ring to the group of units of the Burnside ring. -/
def unitHom (G : Type*) [Group G] [Finite G] : repRing ℝ G →+ Additive (BurnsideRing G)ˣ :=
  SplitK0.lift (unitInvariant G)

/-- `ν([V]) = e(V)`. -/
theorem unitHom_of (V : FDRep ℝ G) :
    unitHom G (SplitK0.of V) = Additive.ofMul (representationUnits V.ρ) :=
  SplitK0.lift_of _ _

end RepresentationRing

end BurnsideRing

end TopComb
