module

public import TopComb.BurnsideRing.Exercises.CyclicSubgroups
public import TopComb.BurnsideRing.Exercises.InducedBundles
public import TopComb.BurnsideRing.Exercises.MackeySplitting

/-!
# Equivariant K-theory after inversion of the group order

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 10, p. 293, for a finite
`G`-set `X`.

Let `G` be a finite group of order `m`. For a cyclic subgroup `C` let `E_C ⊂ R(C)` be the set of
Euler classes of the representations without trivial direct summand. For a finite set `X` the group
`E_C⁻¹R(C) ⊗ K(X^C)` is the group of functions `X^C → E_C⁻¹R(C)`, and its elements which are
invariant under `WC` form the ring `cyclicFunctions C X`. The restriction of the fibres of a bundle
to the points of `X^C` gives a ring homomorphism `K_G(X) → cyclicFunctions C X`.

* `cyclicRestriction`: the product of these homomorphisms over the conjugacy classes of cyclic
  subgroups. It is injective (`injective_cyclicRestriction`), and every element of the product has a
  multiple by a power of `m` in the image (`exists_cyclicRestriction_eq`).
* `cyclicSplitting`: the resulting isomorphism after inversion of `m` on both sides.
* `not_nonempty_addEquiv_cyclicFunctions`: for a nontrivial group and `X` a point the right-hand
  side is not a `ℤ[1/m]`-module, so that the inversion of `m` on this side cannot be omitted.
-/

@[expose] public section

noncomputable section

open TauCeti MulAction TopComb.BurnsideRing

open scoped Pointwise

namespace TopComb.ExteriorCharacters

universe v w

section Euler

variable {G : Type v} [Group G] [Finite G]

/-- Restriction along an isomorphism of groups maps Euler classes of representations without
trivial direct summand to such classes. -/
lemma repRingResEquiv_mem_eulerSubmonoid {H : Type*} [Group H] [Finite H] (e : H ≃* G)
    {x : repRing ℂ G} (hx : x ∈ eulerSubmonoid ℂ G) :
    repRingResEquiv (k := ℂ) e x ∈ eulerSubmonoid ℂ H := by
  obtain ⟨V, hV, rfl⟩ := hx
  let ρ : Representation ℂ H V.V := V.ρ.comp e.toMonoidHom
  refine ⟨FDRep.ofShrink ρ, (fixedPointFree_ofShrink_iff ρ).mpr fun w hw => hV w fun g => ?_, ?_⟩
  · have := hw (e.symm g)
    change V.ρ (e (e.symm g)) w = w at this
    rwa [e.apply_symm_apply] at this
  · refine repRingCharacter_injective (funext fun h => ?_)
    rw [character_lambda_ofShrink, repRingResEquiv_apply, repRingCharacter_repRingRes_apply,
      character_lambda]
    rfl

variable {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hg

/-- An element of the representation ring of a cyclic group becomes zero after localization at the
Euler classes if and only if its character vanishes at a generator. -/
lemma algebraMap_euler_eq_zero_iff (x : repRing ℂ G) :
    algebraMap (repRing ℂ G) (Localization (eulerSubmonoid ℂ G)) x = 0 ↔
      repRingCharacter ℂ G x g = 0 := by
  rw [IsLocalization.map_eq_zero_iff (eulerSubmonoid ℂ G)]
  constructor
  · rintro ⟨s, hs⟩
    have h := congrFun (congrArg (repRingCharacter ℂ G) hs) g
    rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (character_ne_zero_of_generator hg s.2)
  · intro h
    have hu := Complex.isPrimitiveRoot_exp (Nat.card G) Nat.card_pos.ne'
    exact ⟨⟨_, reducedRegularEuler_mem hg hu⟩, reducedRegularEuler_mul_eq_zero hg hu h⟩

lemma algebraMap_euler_eq_iff (x y : repRing ℂ G) :
    algebraMap (repRing ℂ G) (Localization (eulerSubmonoid ℂ G)) x = algebraMap _ _ y ↔
      repRingCharacter ℂ G x g = repRingCharacter ℂ G y g := by
  rw [← sub_eq_zero, ← map_sub, algebraMap_euler_eq_zero_iff hg, map_sub, Pi.sub_apply,
    sub_eq_zero]

/-- Every element of the localization of the representation ring of a cyclic group at the Euler
classes has a multiple by a power of the group order which comes from the representation ring. -/
lemma exists_pow_mul_eq_algebraMap (z : Localization (eulerSubmonoid ℂ G)) :
    ∃ (k : ℕ) (x : repRing ℂ G),
      (Nat.card G : Localization (eulerSubmonoid ℂ G)) ^ k * z = algebraMap _ _ x := by
  have hu := Complex.isPrimitiveRoot_exp (Nat.card G) Nat.card_pos.ne'
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (eulerSubmonoid ℂ G) z
  obtain ⟨w, hw, k, hk⟩ := exists_mul_eq_pow_card hg hu s.2
  rw [← Subalgebra.mem_toSubring, ← range_atElement hg hu] at hw
  obtain ⟨w, rfl⟩ := hw
  refine ⟨k, w * r, ?_⟩
  have h1 : (Nat.card G : Localization (eulerSubmonoid ℂ G)) ^ k =
      algebraMap (repRing ℂ G) _ (w * s) := by
    have h2 : (Nat.card G : Localization (eulerSubmonoid ℂ G)) ^ k =
        algebraMap (repRing ℂ G) _ ((Nat.card G : repRing ℂ G) ^ k) := by
      rw [map_pow, map_natCast]
    rw [h2, algebraMap_euler_eq_iff hg, map_pow, map_natCast, map_mul, Pi.mul_apply, mul_comm]
    exact hk.symm
  rw [h1, map_mul, mul_assoc, mul_comm (algebraMap _ _ (s : repRing ℂ G)),
    IsLocalization.mk'_spec, ← map_mul]

omit hg in
/-- There is an element of the representation ring whose character is the group order at the
generators of the group and zero at the other elements. -/
lemma exists_character_generators : ∃ x : repRing ℂ G, ∀ h : G,
    (Subgroup.zpowers h = ⊤ → repRingCharacter ℂ G x h = Nat.card G) ∧
      (Subgroup.zpowers h ≠ ⊤ → repRingCharacter ℂ G x h = 0) := by
  obtain ⟨a, h1, h2⟩ := MackeyFunctor.exists_mark_eq (⊤ : Subgroup G)
  refine ⟨linearization ℂ G a, fun h => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · rw [character_linearization, hh, h1, Int.cast_natCast]
  · rw [character_linearization, h2 _ fun h3 => hh ?_, Int.cast_zero]
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [(OrbitType.mk_eq_mk_iff.mp h3).card_eq, Subgroup.card_top]

end Euler

variable {G : Type v} [Group G] [Finite G]

/-- The localization `E_C⁻¹R(C)` of the representation ring of a subgroup `C` at the Euler classes
of the representations of `C` without trivial direct summand. -/
abbrev EulerLocalization (C : Subgroup G) := Localization (eulerSubmonoid ℂ C)

/-- The action of an element of the normalizer of `C` on `E_C⁻¹R(C)`. -/
def conjEuler {C : Subgroup G} (n : Subgroup.normalizer (C : Set G)) :
    EulerLocalization C →+* EulerLocalization C :=
  IsLocalization.map (M := eulerSubmonoid ℂ C) (EulerLocalization C)
    (T := eulerSubmonoid ℂ C) (conjRepRing n).toRingHom
    fun _ hx => repRingResEquiv_mem_eulerSubmonoid _ hx

lemma conjEuler_algebraMap {C : Subgroup G} (n : Subgroup.normalizer (C : Set G))
    (x : repRing ℂ C) : conjEuler n (algebraMap _ _ x) = algebraMap _ _ (conjRepRing n x) :=
  IsLocalization.map_eq _ x

variable (C : Subgroup G) (X : Type w) [MulAction G X]

/-- The `WC`-invariant elements of `E_C⁻¹R(C) ⊗ K(X^C)` for a `G`-set `X`: the functions `f` on
`X^C` with values in `E_C⁻¹R(C)` such that `f(ny) = n f(y)` for `n` in the normalizer of `C`. -/
def cyclicFunctions : Subring (fixedPointsSet C X → EulerLocalization C) where
  carrier := {f | ∀ (n : Subgroup.normalizer (C : Set G)) (y y' : fixedPointsSet C X),
    (n : G) • (y : X) = y' → f y' = conjEuler n (f y)}
  zero_mem' := fun n _ _ _ => (map_zero (conjEuler n)).symm
  one_mem' := fun n _ _ _ => (map_one (conjEuler n)).symm
  add_mem' := fun hf hf' n y y' h =>
    (congrArg₂ _ (hf n y y' h) (hf' n y y' h)).trans (map_add (conjEuler n) _ _).symm
  mul_mem' := fun hf hf' n y y' h =>
    (congrArg₂ _ (hf n y y' h) (hf' n y y' h)).trans (map_mul (conjEuler n) _ _).symm
  neg_mem' := fun hf n y y' h =>
    (congrArg _ (hf n y y' h)).trans (map_neg (conjEuler n) _).symm

variable {C X}

/-- The inclusion of `C` into the isotropy group of a point fixed by `C`. -/
def toStabilizer (y : fixedPointsSet C X) : C →* stabilizer G (y : X) :=
  Subgroup.inclusion fun h hh => BurnsideOver.mem_fixedPointsSet_iff'.mp y.2 h hh

/-- The fibre over a point fixed by `C`, as an element of the representation ring of `C`. -/
def fixedFibre (y : fixedPointsSet C X) : DiscreteK ℂ G X →+* repRing ℂ C :=
  (repRingRes ℂ (toStabilizer y)).comp (fibreK ℂ G (y : X))

omit [Finite G] in
lemma character_fixedFibre (y : fixedPointsSet C X) (x : DiscreteK ℂ G X) (h : C) :
    repRingCharacter ℂ C (fixedFibre y x) h =
      repRingCharacter ℂ _ (fibreK ℂ G (y : X) x) (toStabilizer y h) :=
  repRingCharacter_repRingRes_apply _ _ _

lemma conjRepRing_fixedFibre (n : Subgroup.normalizer (C : Set G)) (y y' : fixedPointsSet C X)
    (h : (n : G) • (y : X) = y') (x : DiscreteK ℂ G X) :
    fixedFibre y' x = conjRepRing n (fixedFibre y x) := by
  refine repRingCharacter_injective (funext fun c => ?_)
  rw [character_conjRepRing, character_fixedFibre, character_fixedFibre]
  refine character_fibreK_smul x (n : G) h _ _ ?_
  change (c : G) = n * (Subgroup.normalizerMonoidHom C n⁻¹ c : G) * (n : G)⁻¹
  rw [coe_normalizerMonoidHom_inv]
  group

variable (C X)

/-- The homomorphism `K_G(X) → (E_C⁻¹R(C) ⊗ K(X^C))^{WC}` which restricts a bundle to `X^C` and the
action on its fibres to `C`. -/
def toCyclicFunctions : DiscreteK ℂ G X →+* cyclicFunctions C X :=
  (RingHom.pi fun y => (algebraMap (repRing ℂ C) (EulerLocalization C)).comp
    (fixedFibre y)).codRestrict _ fun x n y y' h => by
      change algebraMap _ _ (fixedFibre y' x) = conjEuler n (algebraMap _ _ (fixedFibre y x))
      rw [conjEuler_algebraMap, conjRepRing_fixedFibre n y y' h]

lemma toCyclicFunctions_apply (x : DiscreteK ℂ G X) (y : fixedPointsSet C X) :
    (toCyclicFunctions C X x).1 y = algebraMap _ _ (fixedFibre y x) := rfl

variable (G) in
/-- The conjugacy classes of cyclic subgroups. -/
abbrev CyclicClass := {o : OrbitType G // IsCyclic o.out}

variable (G)

/-- The homomorphism from `K_G(X)` to the product of the groups `(E_C⁻¹R(C) ⊗ K(X^C))^{WC}` over the
conjugacy classes of cyclic subgroups `C`. -/
def cyclicRestriction :
    DiscreteK ℂ G X →+* ∀ o : CyclicClass G, cyclicFunctions o.1.out X :=
  RingHom.pi fun o => toCyclicFunctions o.1.out X

variable {G}

lemma cyclicRestriction_apply (x : DiscreteK ℂ G X) (o : CyclicClass G) :
    cyclicRestriction G X x o = toCyclicFunctions o.1.out X x := rfl

/-- The restriction to the fixed point sets of cyclic subgroups is injective on `K_G(X)`. -/
theorem injective_cyclicRestriction : Function.Injective (cyclicRestriction G X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [discreteK_eq_zero_iff]
  intro z g
  let o := OrbitType.mk (Subgroup.zpowers (g : G))
  obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out o).symm
  have hmem : ∀ n : G, n ∈ o.out ↔ a⁻¹ * n * a ∈ Subgroup.zpowers (g : G) := fun n => by
    rw [← ha]
    exact TopComb.mem_conj_smul_iff
  have hgen : a * g * a⁻¹ ∈ o.out := (hmem _).mpr (by
    simp [mul_assoc])
  let g' : o.out := ⟨_, hgen⟩
  have hg' : ∀ h : o.out, h ∈ Subgroup.zpowers g' := fun h => by
    obtain ⟨n, hn⟩ := (hmem h).mp h.2
    refine ⟨n, Subtype.ext ?_⟩
    change (g' ^ n : o.out).1 = h
    rw [Subgroup.coe_zpow]
    change (a * (g : G) * a⁻¹) ^ n = h
    rw [conj_zpow]
    change (g : G) ^ n = _ at hn
    rw [hn]
    group
  have hz : a • z ∈ fixedPointsSet o.out X :=
      BurnsideOver.mem_fixedPointsSet_iff'.mpr fun h hh => by
    obtain ⟨n, hn⟩ := (hmem h).mp hh
    change (g : G) ^ n = _ at hn
    have h1 : (g : G) ^ n • z = z := (stabilizer G z).zpow_mem g.2 n
    rw [hn, mul_smul, mul_smul, inv_smul_eq_iff] at h1
    exact h1
  have h1 := congrFun (congrArg Subtype.val (congrFun hx ⟨o, ⟨g', hg'⟩⟩)) ⟨a • z, hz⟩
  have h2 := (algebraMap_euler_eq_zero_iff hg' _).mp h1
  rw [character_fixedFibre] at h2
  exact (character_fibreK_smul x a rfl g (toStabilizer ⟨a • z, hz⟩ g') rfl).symm.trans h2

section Surjective

variable {C X}

omit [Finite G] in
/-- If `a c = g a` for generators `c` and `g` of the subgroups `C` and `D`, then `D = a C a⁻¹`. -/
lemma conj_eq_of_generators {C D : Subgroup G} {c : C} {g : D} (hc : Subgroup.zpowers c = ⊤)
    (hg : Subgroup.zpowers g = ⊤) {a : G} (h : a * c = g * a) : MulAut.conj a • C = D := by
  have h1 := zpowers_generator (fun x => (hc ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers c))
  have h2 := zpowers_generator (fun x => (hg ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers g))
  have h3 : MulAut.conj a • Subgroup.zpowers (c : G) = Subgroup.zpowers (g : G) := by
    refine (MonoidHom.map_zpowers (MulAut.conj a).toMonoidHom _).trans ?_
    congr 1
    change a * c * a⁻¹ = g
    rw [h, mul_inv_cancel_right]
  rwa [h1, h2] at h3

variable [Finite X]

/-- For a cyclic subgroup `C` and an invariant function `f` there is an element of `K_G(X)` which
restricts to a multiple of `f` by a power of the group order at `C` and to zero at the cyclic
subgroups which are not conjugate to `C`. -/
lemma exists_toCyclicFunctions_eq [IsCyclic C] (f : cyclicFunctions C X) :
    ∃ (N : ℕ) (x : DiscreteK ℂ G X), toCyclicFunctions C X x = Nat.card G ^ N • f ∧
      ∀ D : Subgroup G, IsCyclic D → OrbitType.mk D ≠ OrbitType.mk C →
        toCyclicFunctions D X x = 0 := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite C
  have := Fintype.ofFinite (fixedPointsSet C X)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hgt : Subgroup.zpowers g = ⊤ := top_le_iff.mp fun x _ => hg x
  -- a common power of the order of `C` for all points of `X^C`
  choose k₀ v₀ hv₀ using fun y => exists_pow_mul_eq_algebraMap hg (f.1 y)
  let k := ∑ y, k₀ y
  have hk : ∀ y, ∃ v : repRing ℂ C,
      (Nat.card C : EulerLocalization C) ^ k * f.1 y = algebraMap _ _ v := fun y => by
    refine ⟨(Nat.card C : repRing ℂ C) ^ (k - k₀ y) * v₀ y, ?_⟩
    rw [map_mul, ← hv₀, map_pow, map_natCast, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))]
  choose v hv using hk
  have hinv : ∀ (n : Subgroup.normalizer (C : Set G)) (y y' : fixedPointsSet C X),
      (n : G) • (y : X) = y' → ∀ c : C, (n : G) * c = g * n →
        repRingCharacter ℂ C (v y) c = repRingCharacter ℂ C (v y') g := fun n y y' h c hc => by
    have h1 : algebraMap (repRing ℂ C) (EulerLocalization C) (v y') =
        algebraMap _ _ (conjRepRing n (v y)) := by
      rw [← hv, f.2 n y y' h, ← conjEuler_algebraMap, ← hv, map_mul, map_pow, map_natCast]
    rw [(algebraMap_euler_eq_iff hg _ _).mp h1, character_conjRepRing]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_normalizerMonoidHom_inv, mul_assoc, ← hc, inv_mul_cancel_left]
  obtain ⟨E, hE⟩ := exists_character_generators (G := C)
  -- the sum of the bundles induced from the virtual representations `E v_y`
  choose x hx using fun y : fixedPointsSet C X => exists_discreteK_character (G := G)
    (fun h hh => BurnsideOver.mem_fixedPointsSet_iff'.mp y.2 h hh) (E * v y)
  have hterm : ∀ (y : fixedPointsSet C X) (c : C), repRingCharacter ℂ C (E * v y) c =
      if Subgroup.zpowers c = ⊤ then (Nat.card C : ℂ) * repRingCharacter ℂ C (v y) c else 0 :=
    fun y c => by
      rw [map_mul, Pi.mul_apply]
      split_ifs with hc
      · rw [(hE c).1 hc]
      · rw [(hE c).2 hc, zero_mul]
  have hC : (Nat.card C : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hvalue : ∀ z : fixedPointsSet C X, repRingCharacter ℂ C (fixedFibre z (∑ y, x y)) g =
      Nat.card (Subgroup.normalizer (C : Set G)) * repRingCharacter ℂ C (v z) g := fun z => by
    rw [character_fixedFibre, map_sum, map_sum, Finset.sum_apply]
    simp_rw [hx]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ a : G, (∑ y : fixedPointsSet C X, ∑ h : C,
        if a • (y : X) = z ∧ a * h = (toStabilizer z g : G) * a then
          repRingCharacter ℂ C (E * v y) h else 0) =
        if a ∈ Subgroup.normalizer (C : Set G) then
          (Nat.card C : ℂ) * repRingCharacter ℂ C (v z) g else 0 := fun a => by
      change (∑ y : fixedPointsSet C X, ∑ h : C, if a • (y : X) = z ∧ a * h = (g : G) * a then
          repRingCharacter ℂ C (E * v y) h else 0) = _
      split_ifs with ha
      · have hy : a⁻¹ • (z : X) ∈ fixedPointsSet C X := BurnsideOver.mem_fixedPointsSet_iff'.mpr
          fun h hh => by
            have h2 := BurnsideOver.mem_fixedPointsSet_iff'.mp z.2 _
              ((Subgroup.mem_normalizer_iff.mp ha h).mp hh)
            rw [mul_smul, mul_smul] at h2
            rw [eq_inv_smul_iff, h2]
        have hc : a⁻¹ * g * a ∈ C := by
          have h2 := (Subgroup.mem_normalizer_iff.mp (inv_mem ha) (g : G)).mp g.2
          rwa [inv_inv] at h2
        have hac : a * (a⁻¹ * g * a) = g * a := by group
        rw [Finset.sum_eq_single ⟨_, hy⟩, Finset.sum_eq_single ⟨_, hc⟩]
        · rw [ite_eq_left ⟨smul_inv_smul a (z : X), hac⟩, hterm, ite_eq_left,
            hinv ⟨a, ha⟩ ⟨_, hy⟩ z (smul_inv_smul a (z : X)) ⟨_, hc⟩ hac]
          refine Subgroup.eq_top_of_card_eq _ ?_
          rw [Nat.card_zpowers, ← orderOf_generator hg, ← Subgroup.orderOf_coe g,
            ← Subgroup.orderOf_coe]
          have h3 := (MulAut.conj a⁻¹).orderOf_eq (g : G)
          rw [MulAut.conj_apply, inv_inv] at h3
          exact h3
        · intro h _ hne
          rw [ite_eq_right]
          rintro ⟨-, h2⟩
          exact hne (Subtype.ext (mul_left_cancel (h2.trans hac.symm)))
        · simp
        · intro y _ hne
          refine Finset.sum_eq_zero fun h _ => ite_eq_right ?_
          rintro ⟨h2, -⟩
          exact hne (Subtype.ext (eq_inv_smul_iff.mpr h2))
        · simp
      · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun h _ => ?_
        by_cases h2 : a • (y : X) = z ∧ a * h = (g : G) * a
        · rw [ite_eq_left h2, hterm, ite_eq_right]
          intro hh
          have h3 := conj_eq_of_generators hh hgt h2.2
          refine ha (Subgroup.mem_normalizer_iff.mpr fun h' => ?_)
          constructor
          · intro h4
            rw [← h3, TopComb.mem_conj_smul_iff]
            convert h4 using 1
            group
          · intro h4
            have h4 : a * h' * a⁻¹ ∈ C := h4
            rw [← h3, TopComb.mem_conj_smul_iff] at h4
            convert h4 using 1
            group
        · rw [ite_eq_right h2]
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, ← mul_assoc, mul_right_comm _ _ (Nat.card C : ℂ), inv_mul_cancel₀ hC, one_mul]
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the values at a cyclic subgroup which is not conjugate to `C`
  have hzero : ∀ D : Subgroup G, IsCyclic D → OrbitType.mk D ≠ OrbitType.mk C →
      toCyclicFunctions D X (∑ y, x y) = 0 := fun D hD hne => by
    obtain ⟨d, hd⟩ := hD.exists_generator
    refine Subtype.ext (funext fun z => ?_)
    refine (algebraMap_euler_eq_zero_iff hd _).mpr ?_
    rw [character_fixedFibre, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hx, Finset.sum_eq_zero, mul_zero]
    refine fun a _ => Finset.sum_eq_zero fun h _ => ?_
    split_ifs with h2
    · rw [hterm, ite_eq_right]
      intro hh
      exact hne (OrbitType.mk_eq_mk_iff.mpr ⟨a, conj_eq_of_generators hh
        (top_le_iff.mp fun x _ => hd x) h2.2⟩).symm
    · rfl
  obtain ⟨d, hd⟩ : Nat.card (Subgroup.normalizer (C : Set G)) * Nat.card C ^ k ∣
      Nat.card G ^ (k + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul (Subgroup.card_subgroup_dvd_card _)
      (pow_dvd_pow_of_dvd (Subgroup.card_subgroup_dvd_card _) k)
  refine ⟨k + 1, d • ∑ y, x y, ?_, fun D hD hne => by rw [map_nsmul, hzero D hD hne, smul_zero]⟩
  have hf : toCyclicFunctions C X (∑ y, x y) =
      (Nat.card (Subgroup.normalizer (C : Set G)) * Nat.card C ^ k) • f := by
    refine Subtype.ext (funext fun z => ?_)
    rw [toCyclicFunctions_apply]
    change _ = (Nat.card (Subgroup.normalizer (C : Set G)) * Nat.card C ^ k) • f.1 z
    rw [mul_smul, nsmul_eq_mul (Nat.card C ^ k), Nat.cast_pow, hv, ← map_nsmul,
      algebraMap_euler_eq_iff hg, hvalue, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  rw [map_nsmul, hf, smul_smul, mul_comm d, ← hd]

variable (X) in
/-- Every element of the product of the groups `(E_C⁻¹R(C) ⊗ K(X^C))^{WC}` has a multiple by a power
of the group order which comes from `K_G(X)`. -/
theorem exists_cyclicRestriction_eq (f : ∀ o : CyclicClass G, cyclicFunctions o.1.out X) :
    ∃ (N : ℕ) (x : DiscreteK ℂ G X), cyclicRestriction G X x = Nat.card G ^ N • f := by
  classical
  have := Fintype.ofFinite (OrbitType G)
  have := Fintype.ofFinite (CyclicClass G)
  choose N x hx h0 using fun o : CyclicClass G =>
    have := o.2
    exists_toCyclicFunctions_eq (f o)
  refine ⟨∑ o, N o, ∑ o, Nat.card G ^ (∑ o, N o - N o) • x o, funext fun o => ?_⟩
  rw [cyclicRestriction_apply, map_sum, Finset.sum_eq_single o (fun o' _ hne => ?_) (by simp),
    map_nsmul, hx, smul_smul, ← pow_add,
    Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))]
  · rfl
  · rw [map_nsmul, h0 o' _ o.2, smul_zero]
    rw [OrbitType.mk_out, OrbitType.mk_out]
    exact fun h => hne (Subtype.ext h).symm

variable (G X)

/-- The powers of the order of `G`. -/
abbrev cardPowers : Submonoid ℤ := Submonoid.powers (Nat.card G : ℤ)

/-- The homomorphism of the localizations away from the group order which is induced by the
restrictions to the fixed point sets of the cyclic subgroups. -/
def localizedCyclicRestriction : LocalizedModule (cardPowers G) (DiscreteK ℂ G X) →ₗ[
    Localization (cardPowers G)] LocalizedModule (cardPowers G)
      (∀ o : CyclicClass G, cyclicFunctions o.1.out X) :=
  LocalizedModule.map (cardPowers G) (cyclicRestriction G X).toAddMonoidHom.toIntLinearMap

omit [Finite X] in
lemma localizedCyclicRestriction_mk (x : DiscreteK ℂ G X) (s : cardPowers G) :
    localizedCyclicRestriction G X (LocalizedModule.mk x s) =
      LocalizedModule.mk (cyclicRestriction G X x) s :=
  LocalizedModule.map_mk _ _ _ _

/-- After inversion of the order of `G`, the restriction to the cyclic subgroups is bijective. -/
theorem bijective_localizedCyclicRestriction :
    Function.Bijective (localizedCyclicRestriction G X) := by
  constructor
  · exact LocalizedModule.map_injective _ _ (injective_cyclicRestriction X)
  · intro z
    induction z using LocalizedModule.induction_on with
    | h f s =>
      obtain ⟨N, x, hx⟩ := exists_cyclicRestriction_eq X f
      refine ⟨LocalizedModule.mk x (⟨_, N, rfl⟩ * s), ?_⟩
      rw [localizedCyclicRestriction_mk, hx]
      refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
      rw [one_smul, one_smul, mul_comm, mul_smul]
      congr 1
      change _ = ((Nat.card G : ℤ) ^ N) • f
      rw [← Nat.cast_pow, natCast_zsmul]

/-- **IV(10.22), Exercise 10**, for a finite `G`-set `X`. Let `m` be the order of `G`. The
restrictions to the fixed point sets of the cyclic subgroups induce an isomorphism
`K_G(X)[1/m] ≅ (∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[1/m]`, where `C` runs through the conjugacy classes of
cyclic subgroups of `G`. -/
def cyclicSplitting : LocalizedModule (cardPowers G) (DiscreteK ℂ G X) ≃ₗ[
    Localization (cardPowers G)] LocalizedModule (cardPowers G)
      (∀ o : CyclicClass G, cyclicFunctions o.1.out X) :=
  LinearEquiv.ofBijective (localizedCyclicRestriction G X)
    (bijective_localizedCyclicRestriction G X)

omit [Finite X] in
/-- If `G` is not the trivial group and `X` is not empty, then the product of the groups
`(E_C⁻¹R(C) ⊗ K(X^C))^{WC}` is not isomorphic to `K_G(X)[1/m]`: at the trivial subgroup the constant
function `1` is not divisible by the group order `m`. For a point and `C = 1` the factor is `ℤ`. -/
theorem not_nonempty_addEquiv_cyclicFunctions [Nontrivial G] [Nonempty X] :
    ¬ Nonempty (LocalizedModule (cardPowers G) (DiscreteK ℂ G X) ≃+
      ∀ o : CyclicClass G, cyclicFunctions o.1.out X) := by
  rintro ⟨e⟩
  have hdiv : ∀ z : LocalizedModule (cardPowers G) (DiscreteK ℂ G X),
      ∃ w, (Nat.card G : ℤ) • w = z := fun z => by
    induction z using LocalizedModule.induction_on with
    | h x s =>
      let t : cardPowers G := ⟨(Nat.card G : ℤ), Submonoid.mem_powers _⟩
      refine ⟨LocalizedModule.mk x (t * s), ?_⟩
      have h : (Nat.card G : ℤ) • LocalizedModule.mk x (t * s) =
          LocalizedModule.mk ((Nat.card G : ℤ) • x) (t * s) := by
        rw [natCast_zsmul, natCast_zsmul]
        induction Nat.card G with
        | zero => rw [zero_smul, zero_smul, LocalizedModule.zero_mk]
        | succ n ih => rw [succ_nsmul, ih, LocalizedModule.mk_add_mk, ← smul_add,
            LocalizedModule.mk_cancel_common_left, ← succ_nsmul]
      exact h.trans (LocalizedModule.mk_cancel_common_left t s x)
  obtain ⟨w, hw⟩ := hdiv (e.symm 1)
  have h1 : (Nat.card G : ℤ) • e w = 1 := by rw [← map_zsmul, hw, e.apply_symm_apply]
  have hcard : Nat.card (OrbitType.mk (⊥ : Subgroup G)).out = 1 := by
    rw [(OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk (⊥ : Subgroup G)))).card_eq,
      Subgroup.card_bot]
  let o : CyclicClass G := ⟨OrbitType.mk ⊥,
    have := (Nat.card_eq_one_iff_unique.mp hcard).1
    inferInstance⟩
  have hsub : Subsingleton o.1.out := (Nat.card_eq_one_iff_unique.mp hcard).1
  have hg : ∀ h : o.1.out, h ∈ Subgroup.zpowers (1 : o.1.out) := fun h => by
    rw [Subsingleton.elim h 1]
    exact one_mem _
  obtain ⟨x⟩ := ‹Nonempty X›
  let y : fixedPointsSet o.1.out X := ⟨x, BurnsideOver.mem_fixedPointsSet_iff'.mpr fun h hh => by
    have : h = 1 := congrArg Subtype.val (Subsingleton.elim (⟨h, hh⟩ : o.1.out) 1)
    rw [this, one_smul]⟩
  have h2 : (Nat.card G : ℤ) • (e w o).1 y = 1 :=
    congrFun (congrArg Subtype.val (congrFun h1 o)) y
  obtain ⟨k, r, hr⟩ := exists_pow_mul_eq_algebraMap hg ((e w o).1 y)
  have hc1 : Nat.card o.1.out = 1 := hcard
  rw [hc1, Nat.cast_one, one_pow, one_mul] at hr
  rw [hr, ← map_zsmul, ← map_one (algebraMap (repRing ℂ o.1.out) _),
    algebraMap_euler_eq_iff hg, map_zsmul, map_one, Pi.smul_apply, Pi.one_apply] at h2
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub r
  rw [map_sub, Pi.sub_apply, repRingCharacter_of, repRingCharacter_of, FDRep.char_one,
    FDRep.char_one, zsmul_eq_mul] at h2
  have h3 : (Nat.card G : ℤ) * (Module.finrank ℂ V - Module.finrank ℂ W) = 1 := by
    exact_mod_cast h2
  have h4 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h3)
  have h5 := Finite.one_lt_card (α := G)
  omega

end Surjective

end TopComb.ExteriorCharacters
