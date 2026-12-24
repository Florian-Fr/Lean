module

public import TopComb.BurnsideRing.MultiplicativeInduction
public import TopComb.BurnsideRing.PowerOperations.PolynomialMaps
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Powers of `G`-sets as sets over the wreath product

Let `D` be a finite group, `ι` a finite set and `D ≀ Sym(ι) = (ι → D) ⋊ Sym(ι)` the wreath product
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §2, p. 246). For a `D`-set `Y` the
power `Y^ι` is a `(D ≀ Sym(ι))`-set, `(a, σ) z = (i ↦ a_i z(σ⁻¹ i))`.

* `wreathFixedEquiv`: for a subgroup `H` of the wreath product, `(Y^ι)^H` is the set of `D`-maps
  `(D × ι)/H → Y`; hence `|(Y^ι)^H|` is a product of numbers `|Y^L|`, `L ≤ D`
  (`card_fixedPointsSet_wreath`).
* `BurnsideRing.wreathPower ι : A(D) → A(D ≀ Sym(ι))`, the extension of `Y ↦ Y^ι` to the Burnside
  ring: `wreathPower ι [Y] = [Y^ι]` (`wreathPower_classOf`). It is multiplicative, it is not
  additive, and it is a polynomial map (`isPolynomialMap_wreathPower`), so that it is determined by
  its values on `D`-sets.
-/

@[expose] public section

noncomputable section

open MulAction TauCeti

namespace TopComb

section Fixed

variable {D : Type*} [Group D] {ι : Type*} (H : Subgroup (WreathProduct D ι))

/-- The relation `(d, i) ~ (d a_i, σ⁻¹ i)`, `(a, σ) ∈ H`, on `D × ι`. -/
def wreathSetoid : Setoid (D × ι) where
  r p q := ∃ w ∈ H, q = (p.1 * w.left p.2, w.right⁻¹ p.2)
  iseqv :=
    { refl := fun p => ⟨1, H.one_mem, by simp⟩
      symm := by
        rintro p _ ⟨w, hw, rfl⟩
        exact ⟨w⁻¹, H.inv_mem hw, by simp⟩
      trans := by
        rintro p _ _ ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨w * v, H.mul_mem hw hv, by simp [mul_assoc]⟩ }

/-- The `D`-set `(D × ι)/H`. -/
def WreathOrbits : Type _ := Quotient (wreathSetoid H)

namespace WreathOrbits

variable {H}

/-- The class of `(d, i)`. -/
def mk (d : D) (i : ι) : WreathOrbits H := Quotient.mk (wreathSetoid H) (d, i)

/-- Every element of `WreathOrbits H` is the orbit of a pair `(d, i)`. -/
lemma mk_surjective (q : WreathOrbits H) : ∃ d i, mk d i = q := by
  induction q using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

/-- The relation of the orbits given by an element `w` of `H`. -/
lemma mk_mul_left (d : D) (i : ι) {w : WreathProduct D ι} (hw : w ∈ H) :
    (mk (d * w.left i) (w.right⁻¹ i) : WreathOrbits H) = mk d i :=
  (Quotient.sound (s := wreathSetoid H) (a := (d, i)) ⟨w, hw, rfl⟩).symm

instance : MulAction D (WreathOrbits H) where
  smul c := Quotient.map (fun p => (c * p.1, p.2)) fun p q ⟨w, hw, h⟩ =>
    ⟨w, hw, by rw [h, mul_assoc]⟩
  one_smul q := by
    obtain ⟨d, i, rfl⟩ := mk_surjective q
    exact congrArg (fun d => mk d i) (one_mul d)
  mul_smul a b q := by
    obtain ⟨d, i, rfl⟩ := mk_surjective q
    exact congrArg (fun d => mk d i) (mul_assoc a b d)

/-- `D` acts on the orbits by left translation of the first component. -/
lemma smul_mk (c d : D) (i : ι) : c • (mk d i : WreathOrbits H) = mk (c * d) i := rfl

instance [Finite D] [Finite ι] : Finite (WreathOrbits H) :=
  inferInstanceAs (Finite (Quotient (wreathSetoid H)))

end WreathOrbits

variable (Y : Type*) [MulAction D Y]

/-- The `H`-fixed points of the power `Y^ι` are the `D`-maps `(D × ι)/H → Y`. -/
def wreathFixedEquiv : fixedPointsSet H (ι → Y) ≃ (WreathOrbits H →[D] Y) where
  toFun z := ⟨Quotient.lift (fun p => p.1 • z.1 p.2) (by
      rintro p _ ⟨w, hw, rfl⟩
      have h := congrFun (z.2 w hw) p.2
      rw [WreathProduct.product_smul] at h
      dsimp only
      rw [mul_smul, h]),
    fun c q => by
      obtain ⟨d, i, rfl⟩ := WreathOrbits.mk_surjective q
      exact mul_smul c d (z.1 i)⟩
  invFun φ := ⟨fun i => φ (WreathOrbits.mk 1 i), fun w hw => funext fun i => by
    rw [WreathProduct.product_smul, ← map_smul, WreathOrbits.smul_mk, mul_one,
      ← WreathOrbits.mk_mul_left 1 i hw, one_mul]⟩
  left_inv z := Subtype.ext (funext fun i => one_smul D (z.1 i))
  right_inv φ := MulActionHom.ext fun q => by
    obtain ⟨d, i, rfl⟩ := WreathOrbits.mk_surjective q
    change d • φ (WreathOrbits.mk 1 i) = φ (WreathOrbits.mk d i)
    rw [← map_smul, WreathOrbits.smul_mk, mul_one]

/-- `|(Y^ι)^H|` is the product, over the `D`-orbits of `(D × ι)/H`, of the numbers `|Y^L|`, `L` the
stabilizer of a point of the orbit. -/
theorem card_fixedPointsSet_wreath [Fintype (orbitRel.Quotient D (WreathOrbits H))] :
    Nat.card (fixedPointsSet H (ι → Y)) = ∏ ω : orbitRel.Quotient D (WreathOrbits H),
      Nat.card (fixedPointsSet (stabilizer D ω.out) Y) := by
  rw [Nat.card_congr (wreathFixedEquiv H Y), card_mulActionHom]

end Fixed

instance {D ι : Type*} [Group D] [Finite D] [Finite ι] : Finite (WreathProduct D ι) :=
  Finite.of_injective (fun w : WreathProduct D ι => (w.left, w.right)) fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace BurnsideRing

variable {D : Type*} [Group D] [Finite D] (ι : Type*) [Finite ι]

variable {ι} in
/-- The mark of `x^ι` at `H`: the product of the marks `φ_L(x)`, `L` the stabilizers of points of
the `D`-orbits of `(D × ι)/H`. -/
def wreathMark (H : Subgroup (WreathProduct D ι)) (x : BurnsideRing D) : ℤ :=
  haveI := Fintype.ofFinite (orbitRel.Quotient D (WreathOrbits H))
  ∏ ω : orbitRel.Quotient D (WreathOrbits H), mark (stabilizer D ω.out) x

variable {ι} in
/-- The function `wreathMark H` at the class of a `D`-set `Y` is the number of the `H`-fixed points
of `Y^ι`. -/
lemma wreathMark_classOf (H : Subgroup (WreathProduct D ι)) (Y : Type*) [MulAction D Y]
    [Finite Y] : wreathMark H (classOf Y) = Nat.card (fixedPointsSet H (ι → Y)) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient D (WreathOrbits H))
  rw [card_fixedPointsSet_wreath, Nat.cast_prod, wreathMark]
  exact Finset.prod_congr rfl fun ω _ => mark_classOf _ Y

variable {ι} in
/-- The functions `wreathMark H` are integral polynomial functions. -/
lemma wreathMark_mem (H : Subgroup (WreathProduct D ι)) :
    wreathMark H ∈ integralPolynomialFunctions (BurnsideRing D) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient D (WreathOrbits H))
  have : wreathMark H = ∏ ω : orbitRel.Quotient D (WreathOrbits H),
      fun x => mark (stabilizer D ω.out) x := by
    funext x
    rw [Finset.prod_apply]
    rfl
  rw [this]
  exact Subring.prod_mem _ fun ω _ => mark_mem_integralPolynomialFunctions _

/-- For every `x ∈ A(D)` there is an element of `A(D ≀ Sym ι)` with the marks `wreathMark H x`. -/
lemma exists_mark_eq_wreathMark (x : BurnsideRing D) :
    ∃ y : BurnsideRing (WreathProduct D ι), ∀ H, mark H y = wreathMark H x :=
  exists_mark_eq wreathMark wreathMark_mem (fun a => ⟨classOf (ι → realization a), fun H => by
    rw [mark_classOf, wreathMark_classOf]⟩) x

/-- **The power operation** `A(D) → A(D ≀ Sym(ι))`, the extension of `Y ↦ Y^ι` to the Burnside
ring. -/
def wreathPower (x : BurnsideRing D) : BurnsideRing (WreathProduct D ι) :=
  (exists_mark_eq_wreathMark ι x).choose

/-- The marks of the wreath power of `x`. -/
@[simp]
theorem mark_wreathPower (H : Subgroup (WreathProduct D ι)) (x : BurnsideRing D) :
    mark H (wreathPower ι x) = wreathMark H x :=
  (exists_mark_eq_wreathMark ι x).choose_spec H

/-- `wreathPower ι [Y] = [Y^ι]`. -/
theorem wreathPower_classOf (Y : Type*) [MulAction D Y] [Finite Y] :
    wreathPower ι (classOf Y) = (classOf (ι → Y) : BurnsideRing (WreathProduct D ι)) :=
  ext_mark fun H => by rw [mark_wreathPower, wreathMark_classOf, mark_classOf]

/-- The power operation is a polynomial map. -/
theorem isPolynomialMap_wreathPower :
    IsPolynomialMap (wreathPower ι : BurnsideRing D → BurnsideRing (WreathProduct D ι)) :=
  fun H => by
    simpa only [mark_wreathPower] using cast_mem_groupPolynomialFunctions (wreathMark_mem H)

/-- The wreath power is multiplicative. -/
theorem wreathPower_mul (x y : BurnsideRing D) :
    wreathPower ι (x * y) = wreathPower ι x * wreathPower ι y :=
  ext_mark fun H => by
    simp only [map_mul, mark_wreathPower, wreathMark, Finset.prod_mul_distrib]

/-- The wreath power of `1` is `1`. -/
theorem wreathPower_one : wreathPower ι (1 : BurnsideRing D) = 1 :=
  ext_mark fun H => by
    simp only [map_one, mark_wreathPower, wreathMark, Finset.prod_const_one]

end BurnsideRing

end TopComb
