module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TopComb.KTheory.EquivariantPairs.NearIdempotents
public import TopComb.KTheory.EquivariantPairs.ZeroSets

/-!
# The localization theorem for the equivariant K-theory of cyclic groups

Let `G` be a finite cyclic group, `X` a compact Hausdorff `G`-space with fixed point set `X^G`, and
let `E_G ⊂ R(G)` be the set of Euler classes of representations without trivial direct summand. The
restriction `K_G(X) → K_G(X^G)` becomes an isomorphism after inversion of `E_G`:

* `TopComb.BurnsideRing.exists_euler_smul_eq_zero`: if `x ∈ K_G(X)` restricts to zero on `X^G`, then
  `e x = 0` for some `e ∈ E_G`;
* `TopComb.BurnsideRing.exists_euler_smul_eq_pull`: for `y ∈ K_G(X^G)` there is `e ∈ E_G` such that
  `e y` is the restriction of an element of `K_G(X)`.

Each point of `X` which is not fixed has a neighbourhood on which a `G`-map to a nontrivial
one-dimensional representation has no zeros. For a neighbourhood `U` of `X^G` there are therefore
finitely many such maps whose common zero set `Z` is contained in `U`. The statements for `Z ⊂ X`
follow from those for the zero set of one map, and elements of `K_G(X^G)` and relations between them
extend to a neighbourhood of `X^G`. No exact sequence is used.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.8) and IV.(10.22), and
G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology TopComb.ExteriorCharacters
open scoped Classical

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Maps to one-dimensional representations -/

/-- A nontrivial character is trivial on a given proper subgroup of a finite cyclic group. -/
theorem exists_character_of_ne_top [Finite G] [IsCyclic G] {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ χ : G →* ℂˣ, χ ≠ 1 ∧ ∀ h ∈ H, χ h = 1 := by
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, -, hg⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hH)
  have h1 : (g : G ⧸ H) ≠ 1 := fun h ↦ hg ((QuotientGroup.eq_one_iff g).1 h)
  have : NeZero (Monoid.exponent (G ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ h1
  refine ⟨φ.comp (QuotientGroup.mk' H), fun h ↦ hφ (DFunLike.congr_fun h g), fun h hh ↦ ?_⟩
  change φ (h : G ⧸ H) = 1
  rw [(QuotientGroup.eq_one_iff h).2 hh, map_one]

variable (G X) in
/-- A `G`-map from `X` to a nontrivial one-dimensional representation. -/
structure LineMap where
  /-- The character of the representation. -/
  character : G →* ℂˣ
  /-- The function. -/
  toFun : X → ℂ
  character_ne_one : character ≠ 1
  continuous_toFun : Continuous toFun
  map_smul : ∀ g x, toFun (g • x) = character g * toFun x

namespace LineMap

/-- The Euler class of the representation. -/
def euler (f : LineMap G X) : repRing ℂ G := 1 - lineClass f.character

theorem apply_eq_zero (f : LineMap G X) {x : X} (hx : ∀ g : G, g • x = x) : f.toFun x = 0 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 f.character_ne_one
  have h := f.map_smul g x
  rw [hx g] at h
  by_contra h0
  exact hg (Units.ext (mul_right_cancel₀ h0 (h.symm.trans (one_mul _).symm)))

/-- For each point which is not fixed there is a map which does not vanish at this point. -/
theorem exists_apply_ne_zero [Finite G] [IsCyclic G] [ContinuousConstSMul G X] [NormalSpace X]
    [T1Space X] (x : X) (hx : ¬ ∀ g : G, g • x = x) : ∃ f : LineMap G X, f.toFun x ≠ 0 := by
  have := Fintype.ofFinite G
  have hS : MulAction.stabilizer G x ≠ ⊤ := fun h ↦ hx fun g ↦
    MulAction.mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g)
  obtain ⟨χ, h1, h2⟩ := exists_character_of_ne_top hS
  -- a function which is `1` at `x` and `0` at the other points of the orbit
  obtain ⟨h, h0, h3, -⟩ := exists_continuous_zero_one_of_isClosed
    (((Set.finite_range fun g : G ↦ g • x).sdiff (t := {x})).isClosed)
    (isClosed_singleton (x := x)) (Set.disjoint_sdiff_left)
  let F : X → ℂ := fun y ↦ ∑ g : G, (χ g : ℂ)⁻¹ * (h (g • y) : ℂ)
  refine ⟨⟨χ, F, h1, ?_, fun g y ↦ ?_⟩, ?_⟩
  · refine continuous_finsetSum _ fun g _ ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (h.continuous.comp (continuous_const_smul g)))
  · rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a ↦ ?_
    rw [Equiv.coe_mulRight, mul_smul, map_mul, Units.val_mul, mul_inv, mul_comm (_)⁻¹ (_)⁻¹,
      ← mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero _)]
  · have h4 (g : G) : (χ g : ℂ)⁻¹ * (h (g • x) : ℂ) = if g • x = x then 1 else 0 := by
      split_ifs with hg
      · rw [h2 g hg, Units.val_one, inv_one, one_mul, hg, h3 rfl, Pi.one_apply, Complex.ofReal_one]
      · rw [h0 ⟨⟨g, rfl⟩, hg⟩, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
    change F x ≠ 0
    rw [show F x = _ from Finset.sum_congr rfl fun g _ ↦ h4 g, Finset.sum_boole]
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨1, by simp⟩).ne'

variable (l : List (LineMap G X))

/-- The common zero set of finitely many maps. -/
def zeroSet : SubMulAction G X where
  carrier := {x | ∀ f ∈ l, f.toFun x = 0}
  smul_mem' g x hx f hf := by rw [f.map_smul, hx f hf, mul_zero]

theorem isClosed_zeroSet : IsClosed (zeroSet l : Set X) := by
  have h : (zeroSet l : Set X) = ⋂ f ∈ l, {x | f.toFun x = 0} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_eq f.continuous_toFun continuous_const

/-- The inclusion of the zero set. -/
def zeroIncl : zeroSet l →[G] X := (zeroSet l).subtype

theorem isClosedEmbedding_zeroIncl : IsClosedEmbedding (zeroIncl l) :=
  (isClosed_zeroSet l).isClosedEmbedding_subtypeVal

/-- The product of the Euler classes of the representations. -/
def eulerProd : repRing ℂ G := (l.map euler).prod

theorem eulerProd_mem [Finite G] : eulerProd l ∈ eulerSubmonoid ℂ G :=
  Submonoid.list_prod_mem _ fun e he ↦ by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 he
    exact one_sub_lineClass_mem f.character_ne_one

/-- The restrictions of `K_G` to a common zero set of maps to nontrivial one-dimensional
representations. -/
theorem zeroSet_localization [Finite G] [ContinuousConstSMul G X] [NormalSpace X] :
    (∀ x : ContinuousK G X,
      pullContinuousK (zeroIncl l) (isClosedEmbedding_zeroIncl l).continuous x = 0 →
        eulerProd l • x = 0) ∧
    ∀ y : ContinuousK G (zeroSet l), ∃ x : ContinuousK G X,
      pullContinuousK (zeroIncl l) (isClosedEmbedding_zeroIncl l).continuous x =
        eulerProd l • y := by
  induction l with
  | nil =>
    let j : X →[G] zeroSet ([] : List (LineMap G X)) :=
      ⟨fun x ↦ ⟨x, fun f hf ↦ absurd hf List.not_mem_nil⟩, fun _ _ ↦ rfl⟩
    have hj : Continuous j := continuous_id.subtype_mk _
    have hi := (isClosedEmbedding_zeroIncl ([] : List (LineMap G X))).continuous
    refine ⟨fun x hx ↦ ?_, fun y ↦ ⟨pullContinuousK j hj y, ?_⟩⟩
    · have h := congrArg (pullContinuousK j hj) hx
      rw [← pullContinuousK_comp, map_zero] at h
      rw [← pullContinuousK_id x]
      exact (congrArg _ h).trans (smul_zero _)
    · rw [← pullContinuousK_comp]
      exact (pullContinuousK_id y).trans (one_smul _ y).symm
  | cons f l ih =>
    have hl := (isClosedEmbedding_zeroIncl l).continuous
    have : NormalSpace (zeroSet l) := (isClosedEmbedding_zeroIncl l).normalSpace
    let j : zeroSet (f :: l) →[G] zeroSet l :=
      ⟨fun x ↦ ⟨x, fun f' hf' ↦ x.2 f' (List.mem_cons_of_mem _ hf')⟩, fun _ _ ↦ rfl⟩
    have hj : IsClosedEmbedding j := 
      (isClosedEmbedding_zeroIncl l).of_comp_iff.1 (isClosedEmbedding_zeroIncl (f :: l))
    have hc : Continuous fun x : zeroSet l ↦ f.toFun x :=
      f.continuous_toFun.comp continuous_subtype_val
    have hχ (g : G) (x : zeroSet l) : f.toFun (g • x : zeroSet l) = f.character g * f.toFun x :=
      f.map_smul g x
    have h0 (x : zeroSet l) (hx : f.toFun x = 0) : x ∈ Set.range j :=
      ⟨⟨x, fun f' hf' ↦ (List.mem_cons.1 hf').elim (fun h ↦ h ▸ hx) (x.2 f')⟩, rfl⟩
    have h1 : eulerProd (f :: l) = euler f * eulerProd l := by simp [eulerProd]
    refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have h2 := lineClass_smul_of_pull_eq_zero hj hc hχ h0
        ((pullContinuousK_comp j hj.continuous (zeroIncl l) hl x).symm.trans hx)
      rw [h1, mul_comm, mul_smul]
      refine ih.1 _ ((_root_.map_smul (pullContinuousKAlg (zeroIncl l) hl) _ _).trans ?_)
      rw [euler, sub_smul, one_smul]
      exact sub_eq_zero.2 h2.symm
    · obtain ⟨z, hz⟩ := exists_pull_eq_sub_lineClass_smul hj hc hχ h0
        (fun a ↦ a.2 f List.mem_cons_self) y
      obtain ⟨x, hx⟩ := ih.2 z
      refine ⟨x, (pullContinuousK_comp j hj.continuous (zeroIncl l) hl x).trans ?_⟩
      rw [hx, h1, mul_comm, mul_smul, euler, sub_smul, one_smul, ← hz]
      exact _root_.map_smul (pullContinuousKAlg j hj.continuous) _ _

/-- An open neighbourhood of the fixed points contains the common zero set of finitely many maps. -/
theorem exists_zeroSet_subset [Finite G] [IsCyclic G] [ContinuousConstSMul G X] [CompactSpace X]
    [T2Space X] {U : Set X} (hU : IsOpen U) (h : MulAction.fixedPoints G X ⊆ U) :
    ∃ l : List (LineMap G X), (zeroSet l : Set X) ⊆ U := by
  suffices H : ∃ l : List (LineMap G X), ∀ x ∈ Uᶜ, ∃ f ∈ l, f.toFun x ≠ 0 by
    obtain ⟨l, hl⟩ := H
    refine ⟨l, fun x hx ↦ by_contra fun hx' ↦ ?_⟩
    obtain ⟨f, hf, h0⟩ := hl x hx'
    exact h0 (hx f hf)
  refine hU.isClosed_compl.isCompact.induction_on
    (p := fun s ↦ ∃ l : List (LineMap G X), ∀ x ∈ s, ∃ f ∈ l, f.toFun x ≠ 0)
    ⟨[], fun _ h ↦ h.elim⟩ (fun s t hst ⟨l, hl⟩ ↦ ⟨l, fun x hx ↦ hl x (hst hx)⟩)
    (fun s t ⟨l, hl⟩ ⟨l', hl'⟩ ↦ ⟨l ++ l', ?_⟩) fun x hx ↦ ?_
  · rintro x (hx | hx)
    · obtain ⟨f, hf, h⟩ := hl x hx
      exact ⟨f, List.mem_append_left _ hf, h⟩
    · obtain ⟨f, hf, h⟩ := hl' x hx
      exact ⟨f, List.mem_append_right _ hf, h⟩
  · obtain ⟨f, hf⟩ := exists_apply_ne_zero (G := G) x fun h' ↦ hx (h h')
    exact ⟨{y | f.toFun y ≠ 0}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne_fun f.continuous_toFun continuous_const).mem_nhds hf),
      [f], fun y hy ↦ ⟨f, List.mem_singleton_self f, hy⟩⟩

end LineMap

/-! ### The localization theorem -/

section Localization

open ContinuousBundle LineMap

variable [Finite G] [IsCyclic G] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]
  {A : Type w} [TopologicalSpace A] [MulAction G A] {i : A →[G] X} (hi : IsClosedEmbedding i)
  (hA : Set.range i = MulAction.fixedPoints G X)

include hA in
omit [Finite G] [IsCyclic G] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] in
/-- The fixed points are contained in each common zero set. -/
theorem exists_lift_zeroSet (hi : Continuous i) (l : List (LineMap G X)) :
    ∃ j : A →[G] zeroSet l, Continuous j ∧ (zeroIncl l).comp j = i := by
  have h (a : A) : i a ∈ zeroSet l := fun f _ ↦ f.apply_eq_zero
    (show i a ∈ MulAction.fixedPoints G X from hA ▸ Set.mem_range_self a)
  exact ⟨⟨fun a ↦ ⟨i a, h a⟩, fun g a ↦ Subtype.ext (map_smul i g a)⟩, hi.subtype_mk _, rfl⟩

include hi hA in
/-- **The localization theorem for cyclic groups**, injectivity. If an element of `K_G(X)` restricts
to zero on `X^G`, then it is annihilated by the Euler class of a representation without trivial
direct summand. -/
theorem exists_euler_smul_eq_zero {x : ContinuousK G X}
    (hx : pullContinuousK i hi.continuous x = 0) : ∃ e ∈ eulerSubmonoid ℂ G, e • x = 0 := by
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, sub_eq_zero] at hx
  obtain ⟨W, ⟨u⟩⟩ := exists_iso_pull_add i hi.continuous E F hx
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull i hi.continuous)
  let T := (trivial G X).obj W
  let b (E : ContinuousBundle G X) : (pull i hi.continuous).obj (E ⊞ T) ≅
      (pull i hi.continuous).obj E ⊞ (trivial G A).obj W := (pull i hi.continuous).mapBiprod E T
  let e := b E ≪≫ u ≪≫ (b F).symm
  obtain ⟨φ, hφ⟩ := exists_pull_map_eq hi e.hom
  obtain ⟨ψ, hψ⟩ := exists_pull_map_eq hi e.inv
  have key {E F : ContinuousBundle G X} (φ : E ⟶ F) (ψ : F ⟶ E) (h : (pull i hi.continuous).map φ ≫
      (pull i hi.continuous).map ψ = 𝟙 _) (a : A) : endDet (φ ≫ ψ) (i a) ≠ 0 := by
    rw [← endDet_pull i hi.continuous, Functor.map_comp, h, endDet_id]
    exact one_ne_zero
  let U : Set X := {x | endDet (φ ≫ ψ) x ≠ 0} ∩ {x | endDet (ψ ≫ φ) x ≠ 0}
  have hU : IsOpen U := (isOpen_ne_fun (continuous_endDet _) continuous_const).inter
    (isOpen_ne_fun (continuous_endDet _) continuous_const)
  obtain ⟨l, hl⟩ := exists_zeroSet_subset hU fun x hx ↦ by
    obtain ⟨a, rfl⟩ := hA.symm ▸ hx
    exact ⟨key φ ψ (by rw [hφ, hψ, e.hom_inv_id]) a, key ψ φ (by rw [hφ, hψ, e.inv_hom_id]) a⟩
  refine ⟨eulerProd l, eulerProd_mem l, (zeroSet_localization l).1 _ ?_⟩
  let P := pull (zeroIncl l) (isClosedEmbedding_zeroIncl l).continuous
  have : IsIso (P.map φ) := isIso_of_endDet_comp (P.map φ) (P.map ψ)
    (fun x ↦ by rw [← P.map_comp]; exact (hl x.2).1) fun x ↦ by
      rw [← P.map_comp]; exact (hl x.2).2
  have h := SplitK0.of_congr (asIso (P.map φ))
  rw [← pullContinuousK_of, ← pullContinuousK_of, SplitK0.of_biprod, SplitK0.of_biprod, map_add,
    map_add] at h
  rw [map_sub, sub_eq_zero]
  exact add_right_cancel h

include hi hA in
/-- **The localization theorem for cyclic groups**, surjectivity. Each element of `K_G(X^G)` has a
multiple by the Euler class of a representation without trivial direct summand which is the
restriction of an element of `K_G(X)`. -/
theorem exists_euler_smul_eq_pull (y : ContinuousK G A) :
    ∃ e ∈ eulerSubmonoid ℂ G, ∃ x : ContinuousK G X, pullContinuousK i hi.continuous x = e • y := by
  obtain ⟨E, V, rfl⟩ := continuousK_exists_bundle_sub_product y
  let W := (trivial G X).obj E.ambient
  let q : (pull i hi.continuous).obj W ⟶ (pull i hi.continuous).obj W := E.projection ≫ E.inclusion
  have hq : q ≫ q = q := by
    change (E.projection ≫ E.inclusion) ≫ E.projection ≫ E.inclusion = _
    rw [Category.assoc, reassoc_of% E.inclusion_projection]
    rfl
  obtain ⟨t, ht⟩ := exists_pull_map_eq hi q
  have ht' (a : A) : fibreMap t.val (i a) = fibreMap (E.proj ≫ E.incl) a :=
    congrArg (fun m ↦ NatTrans.app (Subtype.val m) (ActionCategory.objEquiv G A a)) ht
  have hE (a : A) : fibreMap (E.proj ≫ E.incl) a ≫ fibreMap (E.proj ≫ E.incl) a =
      fibreMap (E.proj ≫ E.incl) a :=
    congrArg (fun m ↦ NatTrans.app m (ActionCategory.objEquiv G A a)) E.idempotent
  have htr : Regular t.val := by
    have h : 𝟙 _ ≫ t.val ≫ 𝟙 _ = t.val := (Category.id_comp _).trans (Category.comp_id _)
    exact h ▸ t.property
  obtain ⟨l, hl⟩ := exists_zeroSet_subset (G := G)
    (isOpen_lt (continuous_defect (matrixContinuous_fibreMap htr)) continuous_const :
      IsOpen {x | defect (fibreMap t.val x) < 1 / 6}) fun x hx ↦ by
    obtain ⟨a, rfl⟩ := hA.symm ▸ hx
    change defect _ < 1 / 6
    rw [ht', (defect_eq_zero_iff _).2 (hE a)]
    norm_num
  obtain ⟨p, hp, hpp, h1⟩ := exists_idempotent_of_near htr (zeroIncl l)
    (isClosedEmbedding_zeroIncl l).continuous fun x ↦ hl x.2
  let p' : (trivial G (zeroSet l)).obj E.ambient ⟶ (trivial G (zeroSet l)).obj E.ambient :=
    ⟨p, by
      change Regular (𝟙 _ ≫ p ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]
      exact hp⟩
  obtain ⟨B, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split _ p' (Subtype.ext hpp)
  obtain ⟨j, hj, hij⟩ := exists_lift_zeroSet hA hi.continuous l
  have h2 : pullContinuousK j hj (SplitK0.of B) = SplitK0.of E := by
    obtain ⟨h3, h4⟩ := map_splitting (pull j hj) hab hba
    rw [pullContinuousK_of]
    refine SplitK0.of_congr (splittingIso h3 h4 E.inclusion_projection ?_)
    refine Subtype.ext (fibreMap_ext fun x ↦ ?_)
    have h5 : fibreMap p (j x) = fibreMap t.val (i x) := by
      subst hij
      exact h1 (j x) (by
        change fibreMap t.val (((zeroIncl l).comp j) x) ≫
          fibreMap t.val (((zeroIncl l).comp j) x) = _
        rw [ht', hE]
        exact (ht' x).symm)
    exact ((h5.trans (ht' x))).symm
  obtain ⟨x, hx⟩ := (zeroSet_localization l).2 (SplitK0.of B - productBundleK G _ (SplitK0.of V))
  refine ⟨eulerProd l, eulerProd_mem l, x, ?_⟩
  subst hij
  rw [pullContinuousK_comp j hj (zeroIncl l) (isClosedEmbedding_zeroIncl l).continuous, hx]
  refine (map_smul (pullContinuousKAlg j hj) _ _).trans (congrArg _ ?_)
  rw [pullContinuousKAlg_apply, map_sub, h2, pullContinuousK_productBundleK]

end Localization

end TopComb.BurnsideRing
