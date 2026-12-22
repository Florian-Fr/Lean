module

public import TopComb.BurnsideRing.Over
public import TopComb.BurnsideRing.Induction
public import TopComb.BurnsideRing.Functoriality

/-!
# `A(G; G/H) ≅ A(H)` and `A(G; pt) ≅ A(G)`

For a finite group `G`, the Burnside group `A(G; X)` of finite `G`-sets over `X` (`Over.lean`)
is, for `X` a point and for `X = G/H`, the Burnside ring of `G` and of `H`. This is the
isomorphism `U(G/H) = U(G; G/H) ≅ U(H)` of T. tom Dieck, *Transformation Groups*, de Gruyter
1987, IV (8.10) for finite `G` (and `U(G/G) = A(G)`, IV (2.4)).

* `BurnsideOver.pointEquiv P : A(G; P) ≃+* A(G)` for a one-point `G`-set `P`, `[Y → P] ↦ [Y]`
  (`pointEquiv_classOver`); its marks are those of `A(G; P)` at the point (`mark_pointEquiv`).
* `BurnsideOver.quotientEquiv H : A(G; G/H) ≃+* A(H)`, `[f : Y → G/H] ↦ [f⁻¹(eH)]`, the fibre over
  the base point as an `H`-set (`quotientEquiv_classOver`); its inverse sends `[X]` to
  `[G ×_H X → G/H]` (`quotientEquiv_symm_classOf`), and its marks are
  `φ_K(quotientEquiv a) = φ_(K, eH)(a)` (`mark_quotientEquiv`).
* Compatibility with induction and restriction (`π : G/H → P` the unique map):
  `pointEquiv (π_* a) = e^G_H (quotientEquiv a)` (`pointEquiv_push`) and
  `quotientEquiv (π^* b) = r^G_H (pointEquiv b)` (`quotientEquiv_pull`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

namespace BurnsideOver

variable {G : Type*} [Group G]

/-! ### Translating the base point -/

section Translate

variable {Y X : Type*} [MulAction G Y] [MulAction G X]

/-- `K`-fixed points over `g x` correspond to `g⁻¹Kg`-fixed points over `x`. -/
theorem count_smul (K : Subgroup G) (f : Y →[G] X) (g : G) (x : X) :
    count K f (g • x) = count (MulAut.conj g⁻¹ • K) f x := by
  refine Nat.card_congr
    { toFun := fun y => ⟨g⁻¹ • y.1, fun k hk => ?_, ?_⟩
      invFun := fun y => ⟨g • y.1, fun k hk => ?_, ?_⟩
      left_inv := fun y => Subtype.ext (smul_inv_smul g y.1)
      right_inv := fun y => Subtype.ext (inv_smul_smul g y.1) }
  · have hk' : g * k * g⁻¹ ∈ K := by
      rw [mem_conj_smul_iff, inv_inv] at hk
      exact hk
    have := y.2.1 _ hk'
    calc k • g⁻¹ • y.1 = g⁻¹ • (g * k * g⁻¹) • y.1 := by
          simp only [smul_smul, mul_assoc, inv_mul_cancel_left]
      _ = g⁻¹ • y.1 := by rw [this]
  · rw [map_smul, y.2.2, inv_smul_smul]
  · have hk' : g⁻¹ * k * g ∈ MulAut.conj g⁻¹ • K := by
      rw [mem_conj_smul_iff]
      simpa [mul_assoc] using hk
    have := y.2.1 _ hk'
    calc k • g • y.1 = g • (g⁻¹ * k * g) • y.1 := by
          simp only [smul_smul, mul_assoc, mul_inv_cancel_left]
      _ = g • y.1 := by rw [this]
  · rw [map_smul, y.2.2]

/-- The marks at translated points: `φ_(K, g x) = φ_(g⁻¹Kg, x)`. -/
theorem markOver_smul (K : Subgroup G) (g : G) (x : X) (a : BurnsideOver G X) :
    markOver K (g • x) a = markOver (MulAut.conj g⁻¹ • K) x a := by
  induction a using induction_on with
  | h0 => simp
  | hb o => rw [markOver_basisElt, markOver_basisElt]; exact congrArg Nat.cast (count_smul _ _ g x)
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hneg a ha => rw [map_neg, map_neg, ha]

end Translate

/-! ### A one-point `G`-set -/

section Point

variable [Finite G] (P : Type*) [MulAction G P] [Unique P]

omit [Finite G] in
lemma mem_fixedPointsSet_unique (K : Subgroup G) (x : P) : x ∈ fixedPointsSet K P :=
  fun _ _ => Subsingleton.elim _ _

omit [Finite G] [MulAction G P] in
lemma count_unique (K : Subgroup G) {Y : Type*} [MulAction G Y] (f : Y → P) (x : P) :
    count K f x = Nat.card (fixedPointsSet K Y) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_left (Subsingleton.elim _ _))

/-- The constant `G`-map to a one-point `G`-set. -/
def toPoint (Y : Type*) [MulAction G Y] : Y →[G] P :=
  ⟨fun _ => default, fun _ _ => Subsingleton.elim _ _⟩

/-- The additive map `A(G; P) → A(G)`, `[G/L → P] ↦ [G/L]`. -/
def pointHom : BurnsideOver G P →+ BurnsideRing G :=
  lift fun o => BurnsideRing.classOf (G ⧸ o.out.sub)

variable {P}

theorem mark_pointHom (K : Subgroup G) (x : P) (a : BurnsideOver G P) :
    BurnsideRing.mark K (pointHom P a) = markOver K x a := by
  have h : (BurnsideRing.mark K).toAddMonoidHom.comp (pointHom P) = markOver K x :=
    addHom_ext fun o => by
      rw [AddMonoidHom.comp_apply, pointHom, lift_basisElt, markOver_basisElt]
      change BurnsideRing.mark K (BurnsideRing.classOf _) = _
      rw [BurnsideRing.mark_classOf, OverPoint.mark, count_unique]
  exact DFunLike.congr_fun h a

theorem pointHom_classOver (Y : Type*) [MulAction G Y] [Finite Y] (f : Y →[G] P) :
    pointHom P (classOver Y f) = BurnsideRing.classOf Y :=
  BurnsideRing.ext_mark fun K => by
    rw [mark_pointHom K default, markOver_classOver, count_unique, BurnsideRing.mark_classOf]

variable (P)

/-- `A(G; P) → A(G)` as a ring homomorphism. -/
def pointRingHom : BurnsideOver G P →+* BurnsideRing G where
  toFun := pointHom P
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := BurnsideRing.ext_mark fun K => by
    rw [mark_pointHom K default, markOver_one K (mem_fixedPointsSet_unique P K _), map_one]
  map_mul' := fun a b => BurnsideRing.ext_mark fun K => by
    rw [mark_pointHom K default, markOver_mul, map_mul, mark_pointHom K default,
      mark_pointHom K default]

/-- **`A(G; pt) ≅ A(G)`**: for a one-point `G`-set `P`, `[Y → P] ↦ [Y]` is a ring isomorphism
(tom Dieck's `U(G/G) = A(G)` for finite `G`). -/
def pointEquiv : BurnsideOver G P ≃+* BurnsideRing G :=
  RingEquiv.ofBijective (pointRingHom (G := G) P)
    ⟨(injective_iff_map_eq_zero (pointRingHom (G := G) P)).mpr fun a ha => by
        change pointHom P a = 0 at ha
        exact ext_markOver fun K x => by rw [← mark_pointHom K x, ha, map_zero, map_zero],
      fun y => by
        rw [BurnsideRing.eq_classOf_sub_classOf y]
        refine ⟨classOver (BurnsideRing.realization fun o => (BurnsideRing.coeff y o).toNat)
            (toPoint P _) -
          classOver (BurnsideRing.realization fun o => (-BurnsideRing.coeff y o).toNat)
            (toPoint P _), ?_⟩
        change pointHom P _ = _
        rw [map_sub, pointHom_classOver, pointHom_classOver]⟩

variable {P}

@[simp] theorem pointEquiv_apply (a : BurnsideOver G P) : pointEquiv P a = pointHom P a := rfl

/-- The marks of `A(G; P) ≅ A(G)`: `φ_K(pointEquiv a) = φ_(K, pt)(a)`. -/
theorem mark_pointEquiv (K : Subgroup G) (x : P) (a : BurnsideOver G P) :
    BurnsideRing.mark K (pointEquiv P a) = markOver K x a :=
  mark_pointHom K x a

/-- `[Y → P] ↦ [Y]`. -/
theorem pointEquiv_classOver (Y : Type*) [MulAction G Y] [Finite Y] (f : Y →[G] P) :
    pointEquiv P (classOver Y f) = BurnsideRing.classOf Y :=
  pointHom_classOver Y f

end Point

/-! ### The fibre over the base point of `G/H` -/

section Fibre

variable (H : Subgroup G)

/-- The fibre `f⁻¹(eH)` of a `G`-set over `G/H`, an `H`-set. -/
abbrev Fibre {Y : Type*} [MulAction G Y] (f : Y →[G] G ⧸ H) : Type _ :=
  {y : Y // f y = ((1 : G) : G ⧸ H)}

variable {H}

lemma smul_one_quotient (h : H) : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [mul_one]
  exact QuotientGroup.eq.mpr (by simp)

lemma one_mem_fixedPointsSet (K : Subgroup H) :
    ((1 : G) : G ⧸ H) ∈ fixedPointsSet (K.map H.subtype) (G ⧸ H) := by
  rintro _ ⟨k, -, rfl⟩
  exact smul_one_quotient k

namespace Fibre

variable {Y : Type*} [MulAction G Y] (f : Y →[G] G ⧸ H)

instance : MulAction H (Fibre H f) where
  smul h y := ⟨(h : G) • y.1, by rw [map_smul, y.2, smul_one_quotient]⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul a b y := Subtype.ext (mul_smul (a : G) (b : G) y.1)

lemma coe_smul (h : H) (y : Fibre H f) : ((h • y : Fibre H f) : Y) = (h : G) • (y : Y) := rfl

instance [Finite Y] : Finite (Fibre H f) := Subtype.finite

/-- The `K`-fixed points of the fibre are the `K`-fixed points of `Y` over `eH`. -/
theorem card_fixedPointsSet (K : Subgroup H) :
    Nat.card (fixedPointsSet K (Fibre H f)) = count (K.map H.subtype) f ((1 : G) : G ⧸ H) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨y.1.1, ?_, y.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, fun k hk => Subtype.ext (y.2.1 _ ⟨k, hk, rfl⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rintro _ ⟨k, hk, rfl⟩
  exact congrArg Subtype.val (y.2 k hk)

end Fibre

/-- The projection `G ×_H X → G/H` as a `G`-map. -/
def projHom (X : Type*) [MulAction H X] : IndGSet H X →[G] G ⧸ H :=
  ⟨IndGSet.proj, IndGSet.proj_smul⟩

/-- The fibre of `G ×_H X → G/H` over `eH` is `X`. -/
def fibreProjEquiv (X : Type*) [MulAction H X] : GSetEquiv H X (Fibre H (projHom X)) where
  toEquiv := Equiv.ofBijective (fun x => ⟨IndGSet.mk 1 x, rfl⟩) ⟨fun x x' h =>
      IndGSet.eq_of_mk_eq (congrArg Subtype.val h), fun y => by
    obtain ⟨y, hy⟩ := y
    obtain ⟨g, x, rfl⟩ := IndGSet.mk_surjective y
    have hg : g ∈ H := by
      have h1 : ((g : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := hy
      simpa using H.inv_mem (QuotientGroup.eq.mp h1)
    refine ⟨(⟨g, hg⟩ : H) • x, Subtype.ext ?_⟩
    change IndGSet.mk 1 ((⟨g, hg⟩ : H) • x) = IndGSet.mk g x
    rw [← IndGSet.mk_mul, one_mul]⟩
  map_smul' h x := Subtype.ext <| by
    change IndGSet.mk 1 (h • x) = IndGSet.mk ((h : G) * 1) x
    rw [← IndGSet.mk_mul, one_mul, mul_one]

end Fibre

/-! ### `A(G; G/H) ≅ A(H)` -/

section Quotient

variable [Finite G] (H : Subgroup G)

/-- The additive map `A(G; G/H) → A(H)`, `[f : Y → G/H] ↦ [f⁻¹(eH)]`. -/
def quotientHom : BurnsideOver G (G ⧸ H) →+ BurnsideRing H :=
  lift fun o => BurnsideRing.classOf (Fibre H o.out.quotMap)

variable {H}

theorem mark_quotientHom (K : Subgroup H) (a : BurnsideOver G (G ⧸ H)) :
    BurnsideRing.mark K (quotientHom H a) = markOver (K.map H.subtype) ((1 : G) : G ⧸ H) a := by
  have h : (BurnsideRing.mark K).toAddMonoidHom.comp (quotientHom H) =
      markOver (K.map H.subtype) ((1 : G) : G ⧸ H) :=
    addHom_ext fun o => by
      rw [AddMonoidHom.comp_apply, quotientHom, lift_basisElt, markOver_basisElt]
      change BurnsideRing.mark K (BurnsideRing.classOf _) = _
      rw [BurnsideRing.mark_classOf, Fibre.card_fixedPointsSet]
      rfl
  exact DFunLike.congr_fun h a

theorem quotientHom_classOver (Y : Type*) [MulAction G Y] [Finite Y] (f : Y →[G] G ⧸ H) :
    quotientHom H (classOver Y f) = BurnsideRing.classOf (Fibre H f) :=
  BurnsideRing.ext_mark fun K => by
    rw [mark_quotientHom, markOver_classOver, BurnsideRing.mark_classOf,
      Fibre.card_fixedPointsSet]

omit [Finite G] in
/-- A mark of `A(G; G/H)` at a point of `(G/H)^K` is a mark at the base point. -/
lemma markOver_eq_markOver_one {K : Subgroup G} {c : G ⧸ H} (hc : c ∈ fixedPointsSet K (G ⧸ H))
    (a : BurnsideOver G (G ⧸ H)) :
    markOver K c a = markOver (((MulAut.conj c.out⁻¹ • K).subgroupOf H).map H.subtype)
      ((1 : G) : G ⧸ H) a := by
  have hle : MulAut.conj c.out⁻¹ • K ≤ H := fun k hk => by
    rw [mem_conj_smul_iff, inv_inv] at hk
    simpa [mul_assoc] using out_inv_mul_mem H hc hk
  have hc' : c.out • ((1 : G) : G ⧸ H) = c := by
    change ((c.out * 1 : G) : G ⧸ H) = c
    rw [mul_one, QuotientGroup.out_eq']
  rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hle, ← markOver_smul, hc']

variable (H)

/-- `A(G; G/H) → A(H)` as a ring homomorphism. -/
def quotientRingHom : BurnsideOver G (G ⧸ H) →+* BurnsideRing H where
  toFun := quotientHom H
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := BurnsideRing.ext_mark fun K => by
    rw [mark_quotientHom, markOver_one _ (one_mem_fixedPointsSet K), map_one]
  map_mul' := fun a b => BurnsideRing.ext_mark fun K => by
    rw [mark_quotientHom, markOver_mul, map_mul, mark_quotientHom, mark_quotientHom]

/-- **`A(G; G/H) ≅ A(H)`** (tom Dieck IV (8.10), `U(G/H) = U(G; G/H) ≅ U(H)`, for finite `G`):
`[f : Y → G/H] ↦ [f⁻¹(eH)]` is a ring isomorphism. -/
def quotientEquiv : BurnsideOver G (G ⧸ H) ≃+* BurnsideRing H :=
  RingEquiv.ofBijective (quotientRingHom H)
    ⟨(injective_iff_map_eq_zero (quotientRingHom H)).mpr fun a ha => by
        change quotientHom H a = 0 at ha
        refine ext_markOver fun K c => ?_
        by_cases hc : c ∈ fixedPointsSet K (G ⧸ H)
        · rw [markOver_eq_markOver_one hc, ← mark_quotientHom, ha, map_zero, map_zero]
        · rw [markOver_eq_zero K hc, markOver_eq_zero K hc],
      fun y => by
        rw [BurnsideRing.eq_classOf_sub_classOf y]
        refine ⟨classOver (IndGSet H (BurnsideRing.realization fun o =>
            (BurnsideRing.coeff y o).toNat)) (projHom _) -
          classOver (IndGSet H (BurnsideRing.realization fun o =>
            (-BurnsideRing.coeff y o).toNat)) (projHom _), ?_⟩
        change quotientHom H _ = _
        rw [map_sub, quotientHom_classOver, quotientHom_classOver,
          BurnsideRing.classOf_congr (fibreProjEquiv _).symm,
          BurnsideRing.classOf_congr (fibreProjEquiv _).symm]⟩

variable {H}

@[simp] theorem quotientEquiv_apply (a : BurnsideOver G (G ⧸ H)) :
    quotientEquiv H a = quotientHom H a := rfl

/-- The marks of `A(G; G/H) ≅ A(H)`: `φ_K(quotientEquiv a) = φ_(K, eH)(a)` for `K ≤ H`. -/
theorem mark_quotientEquiv (K : Subgroup H) (a : BurnsideOver G (G ⧸ H)) :
    BurnsideRing.mark K (quotientEquiv H a) =
      markOver (K.map H.subtype) ((1 : G) : G ⧸ H) a :=
  mark_quotientHom K a

/-- `[f : Y → G/H] ↦ [f⁻¹(eH)]`. -/
theorem quotientEquiv_classOver (Y : Type*) [MulAction G Y] [Finite Y] (f : Y →[G] G ⧸ H) :
    quotientEquiv H (classOver Y f) = BurnsideRing.classOf (Fibre H f) :=
  quotientHom_classOver Y f

/-- The inverse of `A(G; G/H) ≅ A(H)`: `[X] ↦ [G ×_H X → G/H]`. -/
theorem quotientEquiv_symm_classOf (X : Type*) [MulAction H X] [Finite X] :
    (quotientEquiv H).symm (BurnsideRing.classOf X) = classOver (IndGSet H X) (projHom X) := by
  rw [RingEquiv.symm_apply_eq, quotientEquiv_classOver,
    BurnsideRing.classOf_congr (fibreProjEquiv X)]

/-! ### Compatibility with induction and restriction -/

variable {P : Type*} [MulAction G P] [Unique P]

/-- **Induction is push-forward to the point**: for `π : G/H → P`,
`pointEquiv (π_* a) = e^G_H (quotientEquiv a)`. -/
theorem pointEquiv_push (a : BurnsideOver G (G ⧸ H)) :
    pointEquiv P (push (toPoint P (G ⧸ H)) a) = BurnsideRing.ind H (quotientEquiv H a) := by
  obtain ⟨y, rfl⟩ := (quotientEquiv H).symm.surjective a
  rw [RingEquiv.apply_symm_apply]
  have h : AddMonoidHom.mk' (fun y => pointEquiv P (push (toPoint P (G ⧸ H))
      ((quotientEquiv H).symm y))) (fun y y' => by simp only [map_add]) = BurnsideRing.ind H :=
    BurnsideRing.addHom_ext fun o => by
      rw [← OrbitType.mk_out o, ← BurnsideRing.classOf_quotient, AddMonoidHom.mk'_apply,
        quotientEquiv_symm_classOf, push_classOver, pointEquiv_classOver,
        BurnsideRing.ind_classOf]
  exact DFunLike.congr_fun h y

/-- **Restriction is pullback from the point**: for `π : G/H → P`,
`quotientEquiv (π^* b) = r^G_H (pointEquiv b)`. -/
theorem quotientEquiv_pull (b : BurnsideOver G P) :
    quotientEquiv H (pull (toPoint P (G ⧸ H)) b) =
      BurnsideRing.res H.subtype (pointEquiv P b) :=
  BurnsideRing.ext_mark fun K => by
    rw [mark_quotientEquiv, markOver_pull _ _ (one_mem_fixedPointsSet K), BurnsideRing.mark_res,
      mark_pointEquiv _ (toPoint (G := G) P (G ⧸ H) ((1 : G) : G ⧸ H))]

end Quotient

end BurnsideOver

end TopComb
