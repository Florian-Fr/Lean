module

public import TopComb.BurnsideRing.GSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The Burnside group of finite `G`-sets over a `G`-set

For a finite group `G` and a finite `G`-set `X`, `A(G; X)` is the Grothendieck group of finite
`G`-sets over `X` (finite `G`-sets `Y` with a `G`-map `Y → X`) under disjoint union. This is the
group `U(G; X)` of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §1, for
finite `G`, where Euler characteristics of fixed point sets become numbers of fixed points; it is
the morphism group of the Burnside category `Ω(G)` of IV §8 (for `X = S × T`) and the value of the
universal Green functor (8.10) (for `X = G/H`).

**Model.** A transitive `G`-set over `X` is `G/L → X`, `gL ↦ g x`, for a pair `(L, x)` with
`x ∈ X^L` (`OverPoint`); two pairs give isomorphic `G`-sets over `X` exactly when they are
conjugate, `(L', x') = (gLg⁻¹, g x)`. `OverType G X` is the set of conjugacy classes of pairs, and
`BurnsideOver G X` is the free abelian group `OverType G X →₀ ℤ` on it (IV (8.4) for
`X = G/H × G/K`). A finite `G`-set `f : Y → X` over `X` has the class
`classOver Y f = Σ_ω [G/G_y → X]`, the sum over the orbits `ω` of `Y` with `y` the chosen point
of `ω`.

**Marks.** For a subgroup `K` and `x ∈ X`, `markOver K x : A(G; X) → ℤ` sends `[f : Y → X]` to
the number of `K`-fixed points of `Y` over `x` (`markOver_classOver`). For finite `G` the marks
detect elements (`ext_markOver`, triangularity as in I(2.18)), and isomorphic finite `G`-sets
over `X` have the same class (`classOver_congr`).

**Operations.** For a `G`-map `f : X → X'`: the push-forward `push f : A(G; X) → A(G; X')`
(composition with `f`) and the pullback `pull f : A(G; X') → A(G; X)` (fibre product along `f`),
with `markOver_push`, `markOver_pull`; the product `A(G; X) × A(G; X) → A(G; X)` by fibre
products over `X`, a commutative ring for finite `G` and `X` with unit `[id : X → X]`
(`markOver_mul`, `markOver_one`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

namespace BurnsideOver

/-! ### Counting fixed points over a point -/

section Count

variable {G : Type*} [Group G] {Y Y' X : Type*} [MulAction G Y] [MulAction G Y']

/-- The number of `K`-fixed points of `Y` over `x` for a map `f : Y → X`. -/
def count (K : Subgroup G) (f : Y → X) (x : X) : ℕ :=
  Nat.card {y : Y // y ∈ fixedPointsSet K Y ∧ f y = x}

lemma mem_fixedPointsSet_iff' {K : Subgroup G} {y : Y} :
    y ∈ fixedPointsSet K Y ↔ ∀ k ∈ K, k • y = y :=
  mem_fixedPointsSet_iff

/-- The count is invariant under `G`-bijections over `X`. -/
theorem count_congr (K : Subgroup G) (e : GSetEquiv G Y Y') {f : Y → X} {f' : Y' → X}
    (h : ∀ y, f' (e y) = f y) (x : X) : count K f' x = count K f x := by
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun y => ?_)).symm
  have he : ∀ y, e.toEquiv y = e y := fun _ => rfl
  rw [he, h, mem_fixedPointsSet_iff', mem_fixedPointsSet_iff']
  refine and_congr_left' ⟨fun hy k hk => ?_, fun hy k hk => ?_⟩
  · rw [← e.map_smul, hy k hk]
  · apply e.toEquiv.injective
    rw [he, he, e.map_smul, hy k hk]

/-- The count on a disjoint union over a finite index set. -/
theorem count_sigma (K : Subgroup G) {ι : Type*} [Fintype ι] (Z : ι → Type*)
    [∀ i, MulAction G (Z i)] [∀ i, Finite (Z i)] (f : (Σ i, Z i) → X) (x : X) :
    count K f x = ∑ i, count K (fun z : Z i => f ⟨i, z⟩) x := by
  simp only [count]
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun z => ⟨z.1.1, z.1.2, fun g hg => by
          have h := z.2.1 g hg
          exact eq_of_heq (Sigma.ext_iff.mp h).2, z.2.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩,
        fun g hg => Sigma.ext rfl (heq_of_eq (z.2.2.1 g hg)), z.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The count on a disjoint union of two `G`-sets. -/
theorem count_sum (K : Subgroup G) [Finite Y] [Finite Y'] (f : Y ⊕ Y' → X) (x : X) :
    count K f x = count K (f ∘ Sum.inl) x + count K (f ∘ Sum.inr) x := by
  rw [count, count, count, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun z => match z with
        | ⟨Sum.inl s, hs⟩ => Sum.inl ⟨s, fun g hg => Sum.inl_injective (hs.1 g hg), hs.2⟩
        | ⟨Sum.inr t, ht⟩ => Sum.inr ⟨t, fun g hg => Sum.inr_injective (ht.1 g hg), ht.2⟩
      invFun := fun z => match z with
        | Sum.inl s => ⟨Sum.inl s.1, fun g hg => congrArg Sum.inl (s.2.1 g hg), s.2.2⟩
        | Sum.inr t => ⟨Sum.inr t.1, fun g hg => congrArg Sum.inr (t.2.1 g hg), t.2.2⟩
      left_inv := fun z => by rcases z with ⟨s | t, _⟩ <;> rfl
      right_inv := fun z => by rcases z with s | t <;> rfl }

/-- Counting over the fibres of a map `f : X → X'`. -/
theorem count_comp [Finite Y] [Fintype X] {X' : Type*} [DecidableEq X'] (K : Subgroup G)
    (m : Y → X) (f : X → X') (x' : X') :
    count K (f ∘ m) x' = ∑ x ∈ Finset.univ.filter (fun x => f x = x'), count K m x := by
  rw [Finset.sum_subtype (p := fun x => f x = x') _ (fun x => by simp)]
  simp only [count]
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun y => ⟨⟨m y.1, y.2.2⟩, y.1, y.2.1, rfl⟩
      invFun := fun z => ⟨z.2.1, z.2.2.1, by
        change f (m z.2.1) = x'
        rw [z.2.2.2]
        exact z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Sigma.subtype_ext (Subtype.ext z.2.2.2) rfl }

/-- The image of a `K`-fixed point is `K`-fixed: no fixed points lie over a point that is not
fixed. -/
theorem count_eq_zero_of_not_mem {X : Type*} [MulAction G X] (K : Subgroup G) {f : Y → X}
    (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) {x : X} (hx : x ∉ fixedPointsSet K X) :
    count K f x = 0 := by
  rw [count, Nat.card_eq_zero]
  left
  refine ⟨fun y => hx ?_⟩
  rw [← y.2.2]
  intro k hk
  rw [← hf, y.2.1 k hk]

end Count

/-! ### Pairs `(L, x)` with `x ∈ X^L` -/

variable (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- Pairs `(L, x)` of a subgroup `L` and a point `x ∈ X^L`: the transitive `G`-set
`G/L → X`, `gL ↦ g x`, over `X`. -/
@[ext]
structure OverPoint where
  /-- The subgroup `L`. -/
  sub : Subgroup G
  /-- The point `x ∈ X^L`. -/
  pt : X
  smul_pt : ∀ h ∈ sub, h • pt = pt

variable {G X}

namespace OverPoint

/-- `G` acts on pairs by conjugation: `g (L, x) = (gLg⁻¹, g x)`. -/
instance : SMul G (OverPoint G X) where
  smul g p := ⟨MulAut.conj g • p.sub, g • p.pt, fun h hh => by
    have h' : g⁻¹ * h * g ∈ p.sub := mem_conj_smul_iff.mp hh
    calc h • g • p.pt = g • (g⁻¹ * h * g) • p.pt := by
          simp only [smul_smul, mul_assoc, mul_inv_cancel_left]
      _ = g • p.pt := by rw [p.smul_pt _ h']⟩

@[simp] lemma sub_smul (g : G) (p : OverPoint G X) : (g • p).sub = MulAut.conj g • p.sub := rfl
@[simp] lemma pt_smul (g : G) (p : OverPoint G X) : (g • p).pt = g • p.pt := rfl

instance : MulAction G (OverPoint G X) where
  one_smul p := OverPoint.ext (by rw [sub_smul, map_one, one_smul]) (by rw [pt_smul, one_smul])
  mul_smul g h p := OverPoint.ext (by rw [sub_smul, sub_smul, sub_smul, map_mul, mul_smul])
    (by rw [pt_smul, pt_smul, pt_smul, mul_smul])

lemma ext' {p q : OverPoint G X} (h1 : p.sub = q.sub) (h2 : p.pt = q.pt) : p = q :=
  OverPoint.ext h1 h2

/-- The `G`-map `G/L → X`, `gL ↦ g x`. -/
def quotMap (p : OverPoint G X) : G ⧸ p.sub →[G] X where
  toFun := Quotient.lift (fun g : G => g • p.pt) fun a b hab => by
    have h : a⁻¹ * b ∈ p.sub := QuotientGroup.leftRel_apply.mp hab
    calc a • p.pt = a • ((a⁻¹ * b) • p.pt) := by rw [p.smul_pt _ h]
      _ = b • p.pt := by rw [smul_smul, mul_inv_cancel_left]
  map_smul' g q := by
    induction q using QuotientGroup.induction_on with | H a => ?_
    change (g * a) • p.pt = g • a • p.pt
    rw [mul_smul]

@[simp] lemma quotMap_mk (p : OverPoint G X) (g : G) : p.quotMap (g : G ⧸ p.sub) = g • p.pt := rfl

/-- The pair `(G_y, f y)` of a point `y` of a `G`-set over `X`. -/
def ofPoint {Y : Type*} [MulAction G Y] (f : Y →[G] X) (y : Y) : OverPoint G X :=
  ⟨stabilizer G y, f y, fun h hh => by rw [← map_smul, mem_stabilizer_iff.mp hh]⟩

lemma ofPoint_smul {Y : Type*} [MulAction G Y] (f : Y →[G] X) (g : G) (y : Y) :
    ofPoint f (g • y) = g • ofPoint f y := by
  refine ext' ?_ (map_smul f g y)
  change stabilizer G (g • y) = MulAut.conj g • stabilizer G y
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  ext h
  rw [mem_conj_smul_iff, Subgroup.mem_map, mem_stabilizer_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hk
  · intro hh
    refine ⟨g⁻¹ * h * g, mem_stabilizer_iff.mpr hh, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- The number of `K`-fixed points of `G/L` over `x'`, for `p = (L, x)`. -/
def mark (K : Subgroup G) (x' : X) (p : OverPoint G X) : ℕ :=
  count K p.quotMap x'

/-- The mark depends only on the conjugacy class of the pair. -/
theorem mark_smul (K : Subgroup G) (x' : X) (g : G) (p : OverPoint G X) :
    mark K x' (g • p) = mark K x' p := by
  refine count_congr K (quotientConjEquiv p.sub g) (fun q => ?_) x'
  induction q using QuotientGroup.induction_on with | H a => ?_
  change (a * g⁻¹) • (g • p.pt) = a • p.pt
  rw [smul_smul, inv_mul_cancel_right]

theorem mark_pos [Finite G] (p : OverPoint G X) : 0 < mark p.sub p.pt p := by
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(1 : G), fun h hh => ?_, by simp⟩⟩, inferInstance⟩
  change ((h * 1 : G) : G ⧸ p.sub) = ((1 : G) : G ⧸ p.sub)
  rw [QuotientGroup.eq]
  simpa using hh

end OverPoint

variable (G X)

/-- The conjugacy classes of pairs `(L, x)`, `x ∈ X^L`: the isomorphism classes of transitive
`G`-sets over `X`. -/
abbrev OverType : Type _ :=
  orbitRel.Quotient G (OverPoint G X)

/-- The Burnside group `A(G; X)` of finite `G`-sets over `X` (tom Dieck's `U(G; X)` for finite
`G`), modelled on the free abelian group on the transitive `G`-sets over `X`. -/
def _root_.TopComb.BurnsideOver : Type _ :=
  OverType G X →₀ ℤ

variable {G X}

instance : AddCommGroup (BurnsideOver G X) := inferInstanceAs (AddCommGroup (OverType G X →₀ ℤ))
instance : Module ℤ (BurnsideOver G X) := inferInstanceAs (Module ℤ (OverType G X →₀ ℤ))

/-- The coordinates of an element in the basis of transitive `G`-sets over `X`. -/
def coeff (a : BurnsideOver G X) : OverType G X →₀ ℤ := a

/-- The element with the given coordinates. -/
def ofCoeff (f : OverType G X →₀ ℤ) : BurnsideOver G X := f

@[simp] lemma coeff_ofCoeff (f : OverType G X →₀ ℤ) : coeff (ofCoeff f : BurnsideOver G X) = f :=
  rfl
@[simp] lemma ofCoeff_coeff (a : BurnsideOver G X) : ofCoeff (coeff a) = a := rfl
@[simp] lemma coeff_add (a b : BurnsideOver G X) : coeff (a + b) = coeff a + coeff b := rfl
@[simp] lemma coeff_sub (a b : BurnsideOver G X) : coeff (a - b) = coeff a - coeff b := rfl
@[simp] lemma coeff_zero : coeff (0 : BurnsideOver G X) = 0 := rfl
@[simp] lemma ofCoeff_add (f g : OverType G X →₀ ℤ) :
    (ofCoeff (f + g) : BurnsideOver G X) = ofCoeff f + ofCoeff g := rfl

/-- The basis element `[G/L → X]` of the conjugacy class `o` of `(L, x)`. -/
def basisElt (o : OverType G X) : BurnsideOver G X :=
  ofCoeff (Finsupp.single o 1)

/-- Additive maps out of `A(G; X)` agree if they agree on the basis. -/
theorem addHom_ext {M : Type*} [AddCommGroup M] {f g : BurnsideOver G X →+ M}
    (h : ∀ o, f (basisElt o) = g (basisElt o)) : f = g :=
  Finsupp.addHom_ext fun o n => by
    have : (Finsupp.single o n : OverType G X →₀ ℤ) = n • Finsupp.single o 1 := by simp
    change f (ofCoeff (Finsupp.single o n)) = g (ofCoeff (Finsupp.single o n))
    rw [this]
    exact (map_zsmul f n _).trans ((congrArg (n • ·) (h o)).trans (map_zsmul g n _).symm)

/-- The additive map out of `A(G; X)` with given values on the basis. -/
def lift {M : Type*} [AddCommGroup M] (v : OverType G X → M) : BurnsideOver G X →+ M :=
  Finsupp.liftAddHom fun o => zmultiplesHom M (v o)

@[simp] lemma lift_basisElt {M : Type*} [AddCommGroup M] (v : OverType G X → M)
    (o : OverType G X) : lift v (basisElt o) = v o := by
  change (Finsupp.liftAddHom fun o => zmultiplesHom M (v o) : (OverType G X →₀ ℤ) →+ M)
    (Finsupp.single o 1) = v o
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

/-- The basis of `A(G; X)` given by the transitive `G`-sets over `X` (IV (8.4)). -/
def basis : Module.Basis (OverType G X) ℤ (BurnsideOver G X) :=
  Module.Basis.ofRepr (LinearEquiv.refl ℤ (OverType G X →₀ ℤ))

@[simp] lemma basis_apply (o : OverType G X) : basis o = basisElt o := rfl

/-! ### Marks -/

/-- The **mark** `φ_(K, x) : A(G; X) → ℤ`: the number of `K`-fixed points over `x`. -/
def markOver (K : Subgroup G) (x : X) : BurnsideOver G X →+ ℤ :=
  lift fun o => (o.out.mark K x : ℤ)

@[simp] lemma markOver_basisElt (K : Subgroup G) (x : X) (o : OverType G X) :
    markOver K x (basisElt o) = o.out.mark K x := lift_basisElt _ o

lemma mark_out (K : Subgroup G) (x : X) (p : OverPoint G X) :
    (Quotient.mk (orbitRel G (OverPoint G X)) p).out.mark K x = p.mark K x := by
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G (OverPoint G X)) p)
  rw [← hg, OverPoint.mark_smul]

/-- The mark vanishes over a point `x` that is not `K`-fixed. -/
theorem markOver_eq_zero (K : Subgroup G) {x : X} (hx : x ∉ fixedPointsSet K X)
    (a : BurnsideOver G X) : markOver K x a = 0 := by
  have h : markOver K x = 0 := addHom_ext fun o => by
    rw [markOver_basisElt, AddMonoidHom.zero_apply, Nat.cast_eq_zero]
    exact count_eq_zero_of_not_mem K (fun g q => map_smul o.out.quotMap g q) hx
  rw [h, AddMonoidHom.zero_apply]

/-! ### Classes of finite `G`-sets over `X` -/

/-- The class `[f : Y → X]` of a finite `G`-set over `X`: the sum over the orbits of `Y` of the
transitive `G`-sets `G/G_y → X` (`y` the chosen point of the orbit). -/
def classOver (Y : Type*) [MulAction G Y] [Finite Y] (f : Y →[G] X) : BurnsideOver G X :=
  haveI := Fintype.ofFinite (orbitRel.Quotient G Y)
  ∑ ω : orbitRel.Quotient G Y, basisElt (Quotient.mk _ (OverPoint.ofPoint f ω.out))

/-- **The mark of a class**: `φ_(K, x)[f : Y → X]` is the number of `K`-fixed points of `Y`
over `x`. -/
theorem markOver_classOver (K : Subgroup G) (x : X) (Y : Type*) [MulAction G Y] [Finite Y]
    (f : Y →[G] X) : markOver K x (classOver Y f) = count K f x := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G Y)
  have hsum : classOver Y f =
      ∑ ω : orbitRel.Quotient G Y, basisElt (Quotient.mk _ (OverPoint.ofPoint f ω.out)) := by
    rw [classOver]
  have : ∀ ω : orbitRel.Quotient G Y, Finite (G ⧸ stabilizer G ω.out) := fun ω =>
    Finite.of_equiv _ (orbitEquivQuotientStabilizer G ω.out)
  rw [hsum, map_sum, count_congr K (orbitDecomposition G Y)
    (f := ⇑f ∘ ⇑(orbitDecomposition G Y)) (f' := ⇑f) (fun _ => rfl), count_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [markOver_basisElt, mark_out]
  refine congrArg Nat.cast (count_congr K (GSetEquiv.refl G _) (fun q => ?_) x).symm
  induction q using QuotientGroup.induction_on with | H a => ?_
  change f (a • ω.out) = a • f ω.out
  exact map_smul f a ω.out

/-- The mark as a finite sum over the support. -/
theorem markOver_apply (K : Subgroup G) (x : X) (a : BurnsideOver G X) :
    markOver K x a = ∑ o ∈ (coeff a).support, coeff a o * (o.out.mark K x : ℤ) := by
  change (Finsupp.liftAddHom fun o => zmultiplesHom ℤ (o.out.mark K x : ℤ)) (coeff a) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp

/-! ### The marks detect elements -/

section Injective

variable [Finite G]

/-- **The marks detect elements of `A(G; X)`** (finite `G`): triangularity of the marks of the
transitive `G`-sets over `X`, as for I(2.18), Prop. 2. -/
theorem ext_markOver {a b : BurnsideOver G X}
    (h : ∀ (K : Subgroup G) (x : X), markOver K x a = markOver K x b) : a = b := by
  classical
  have hz : ∀ K x, markOver K x (a - b) = 0 := fun K x => by rw [map_sub, h, sub_self]
  suffices hc : coeff (a - b) = 0 by
    rw [coeff_sub, sub_eq_zero] at hc
    exact hc
  by_contra hne
  obtain ⟨o, ho, hmax⟩ := Finset.exists_max_image (coeff (a - b)).support
    (fun o : OverType G X => Nat.card o.out.sub) (Finsupp.support_nonempty_iff.mpr hne)
  have hoff : ∀ o' ∈ (coeff (a - b)).support, o' ≠ o →
      coeff (a - b) o' * (o'.out.mark o.out.sub o.out.pt : ℤ) = 0 := by
    intro o' ho' hne'
    by_contra hnz
    have hpos : o'.out.mark o.out.sub o.out.pt ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, mul_zero] at hnz
      exact hnz rfl
    obtain ⟨⟨q, hq, hqx⟩⟩ := (Nat.card_ne_zero.mp hpos).1
    induction q using QuotientGroup.induction_on with | H c => ?_
    rw [mk_mem_fixedPointsSet_quotient_iff] at hq
    have hcard : Nat.card o'.out.sub ≤ Nat.card ↥(MulAut.conj c⁻¹ • o.out.sub) := by
      rw [← Subgroup.IsConjugate.card_eq (H₁ := o.out.sub) ⟨c⁻¹, rfl⟩]
      exact hmax o' ho'
    have heq := Subgroup.eq_of_le_of_card_ge hq hcard
    have hpt : o'.out = c⁻¹ • o.out := by
      refine OverPoint.ext' heq.symm ?_
      rw [OverPoint.pt_smul, ← hqx, OverPoint.quotMap_mk, inv_smul_smul]
    apply hne'
    rw [← Quotient.out_eq o', ← Quotient.out_eq o, hpt]
    exact Quotient.sound (orbitRel_apply.mpr ⟨c⁻¹, rfl⟩)
  have key := hz o.out.sub o.out.pt
  rw [markOver_apply, Finset.sum_eq_single o hoff (fun h => absurd ho h)] at key
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ho)
    (Nat.cast_ne_zero.mpr (OverPoint.mark_pos o.out).ne') key

/-- The class of `G/L → X`, `gL ↦ g x`, is the basis element of `(L, x)`. -/
theorem classOver_quotMap (p : OverPoint G X) :
    classOver (G ⧸ p.sub) p.quotMap = basisElt (Quotient.mk _ p) :=
  ext_markOver fun K x => by
    rw [markOver_classOver, markOver_basisElt, mark_out]
    rfl

/-- `G`-bijections over `X` preserve classes. -/
theorem classOver_congr {Y Y' : Type*} [MulAction G Y] [MulAction G Y'] [Finite Y] [Finite Y']
    (e : GSetEquiv G Y Y') {f : Y →[G] X} {f' : Y' →[G] X} (h : ∀ y, f' (e y) = f y) :
    classOver Y' f' = classOver Y f :=
  ext_markOver fun K x => by
    rw [markOver_classOver, markOver_classOver, count_congr K e h]

/-- The class of a disjoint union is the sum of the classes. -/
theorem classOver_sum {Y Y' : Type*} [MulAction G Y] [MulAction G Y'] [Finite Y] [Finite Y']
    (f : Y ⊕ Y' →[G] X) :
    classOver (Y ⊕ Y') f = classOver Y (f.comp ⟨Sum.inl, fun _ _ => rfl⟩) +
      classOver Y' (f.comp ⟨Sum.inr, fun _ _ => rfl⟩) :=
  ext_markOver fun K x => by
    rw [map_add, markOver_classOver, markOver_classOver, markOver_classOver, count_sum,
      Nat.cast_add]
    rfl

/-- The class of `Y = A ⊔ B` (two injective `G`-maps with complementary images) is the sum. -/
theorem classOver_of_isCompl {Y A B : Type*} [MulAction G Y] [MulAction G A] [MulAction G B]
    [Finite Y] [Finite A] [Finite B] (i : A →[G] Y) (j : B →[G] Y) (hi : Function.Injective i)
    (hj : Function.Injective j) (hc : IsCompl (Set.range i) (Set.range j)) (f : Y →[G] X) :
    classOver Y f = classOver A (f.comp i) + classOver B (f.comp j) := by
  have hbij : Function.Bijective (Sum.elim i j) := by
    refine ⟨hi.sumElim hj fun a b h => Set.disjoint_left.1 hc.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩,
      fun y => ?_⟩
    rcases (Set.mem_union _ _ _).1 (hc.sup_eq_top ▸ Set.mem_univ y :
      y ∈ Set.range i ⊔ Set.range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  let e : GSetEquiv G (A ⊕ B) Y :=
    { Equiv.ofBijective _ hbij with
      map_smul' := fun g z => by
        rcases z with a | b
        · exact map_smul i g a
        · exact map_smul j g b }
  refine ext_markOver fun K x => ?_
  rw [map_add, markOver_classOver, markOver_classOver, markOver_classOver,
    count_congr K e (f := ⇑f ∘ Sum.elim i j) (f' := ⇑f) (fun _ => rfl), count_sum, Nat.cast_add]
  rfl

/-- The class of the empty `G`-set is zero. -/
theorem classOver_empty {Y : Type*} [MulAction G Y] [IsEmpty Y] (f : Y →[G] X) :
    classOver Y f = 0 :=
  ext_markOver fun K x => by
    rw [markOver_classOver, map_zero, count, Nat.card_of_isEmpty, Nat.cast_zero]

omit [Finite G] in
/-- An induction principle: a property of `A(G; X)` closed under sums and negatives holds for
all elements if it holds for the basis. -/
theorem induction_on {P : BurnsideOver G X → Prop} (a : BurnsideOver G X) (h0 : P 0)
    (hb : ∀ o, P (basisElt o)) (hadd : ∀ a b, P a → P b → P (a + b)) (hneg : ∀ a, P a → P (-a)) :
    P a := by
  have hs : ∀ o (n : ℕ), P ((n : ℤ) • basisElt o) := fun o n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul]; exact h0
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact hadd _ _ ih (hb o)
  refine Finsupp.induction_linear (motive := fun f => P (ofCoeff f)) (coeff a) h0
    (fun f g hf hg => hadd _ _ hf hg) fun o n => ?_
  have hsingle : (ofCoeff (Finsupp.single o n) : BurnsideOver G X) = n • basisElt o :=
    (Finsupp.smul_single_one o n).symm
  rw [hsingle]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hs o m
  · rw [neg_smul]
    exact hneg _ (hs o m)

end Injective

/-! ### Fibre products -/

section FibProd

variable {A B C : Type*} [MulAction G A] [MulAction G B] [MulAction G C]

/-- The fibre product `A ×_C B = {(a, b) | f a = g b}` of two `G`-maps, a `G`-set. -/
@[ext]
structure FibProd (f : A →[G] C) (g : B →[G] C) where
  /-- The first coordinate. -/
  fst : A
  /-- The second coordinate. -/
  snd : B
  eq : f fst = g snd

namespace FibProd

variable {f : A →[G] C} {g : B →[G] C}

instance : SMul G (FibProd f g) where
  smul h z := ⟨h • z.fst, h • z.snd, by rw [map_smul, map_smul, z.eq]⟩

@[simp] lemma fst_smul (h : G) (z : FibProd f g) : (h • z).fst = h • z.fst := rfl
@[simp] lemma snd_smul (h : G) (z : FibProd f g) : (h • z).snd = h • z.snd := rfl

instance : MulAction G (FibProd f g) where
  one_smul z := FibProd.ext (one_smul G z.fst) (one_smul G z.snd)
  mul_smul h k z := FibProd.ext (mul_smul h k z.fst) (mul_smul h k z.snd)

instance [Finite A] [Finite B] : Finite (FibProd f g) :=
  Finite.of_injective (fun z : FibProd f g => (z.fst, z.snd)) fun _ _ h =>
    FibProd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The first projection `A ×_C B → A`. -/
def fstHom (f : A →[G] C) (g : B →[G] C) : FibProd f g →[G] A where
  toFun := FibProd.fst
  map_smul' _ _ := rfl

/-- The second projection `A ×_C B → B`. -/
def sndHom (f : A →[G] C) (g : B →[G] C) : FibProd f g →[G] B where
  toFun := FibProd.snd
  map_smul' _ _ := rfl

@[simp] lemma fstHom_apply (z : FibProd f g) : fstHom f g z = z.fst := rfl
@[simp] lemma sndHom_apply (z : FibProd f g) : sndHom f g z = z.snd := rfl

lemma mem_fixedPointsSet_iff {K : Subgroup G} {z : FibProd f g} :
    z ∈ fixedPointsSet K (FibProd f g) ↔
      z.fst ∈ fixedPointsSet K A ∧ z.snd ∈ fixedPointsSet K B := by
  simp only [mem_fixedPointsSet_iff']
  refine ⟨fun h => ⟨fun k hk => congrArg FibProd.fst (h k hk),
    fun k hk => congrArg FibProd.snd (h k hk)⟩, fun h k hk => FibProd.ext (h.1 k hk) (h.2 k hk)⟩

/-- Fixed points of a fibre product over a fixed point `a` of `A`. -/
theorem count_fstHom (K : Subgroup G) {a : A} (ha : a ∈ fixedPointsSet K A) :
    count K (fstHom f g) a = count K g (f a) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨z.1.snd, (mem_fixedPointsSet_iff.mp z.2.1).2, by
        rw [← z.1.eq]
        exact congrArg f z.2.2⟩
      invFun := fun b => ⟨⟨a, b.1, b.2.2.symm⟩, mem_fixedPointsSet_iff.mpr ⟨ha, b.2.1⟩, rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a', b', e⟩, hz, rfl⟩ := z
        rfl
      right_inv := fun _ => rfl }

/-- Fixed points of a fibre product over a point of `C`. -/
theorem count_comp_fstHom (K : Subgroup G) (c : C) :
    count K (f.comp (fstHom f g)) c = count K f c * count K g c := by
  rw [count, count, count, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun z => (⟨z.1.fst, (mem_fixedPointsSet_iff.mp z.2.1).1, z.2.2⟩,
        ⟨z.1.snd, (mem_fixedPointsSet_iff.mp z.2.1).2, z.1.eq.symm.trans z.2.2⟩)
      invFun := fun w => ⟨⟨w.1.1, w.2.1, w.1.2.2.trans w.2.2.2.symm⟩,
        mem_fixedPointsSet_iff.mpr ⟨w.1.2.1, w.2.2.1⟩, w.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end FibProd

end FibProd

/-! ### Push-forward, pullback and products -/

section Operations

variable {X' : Type*} [MulAction G X']

/-- The pair `(L, f x)` for a `G`-map `f` and a pair `(L, x)`. -/
def OverPoint.push (f : X →[G] X') (p : OverPoint G X) : OverPoint G X' :=
  ⟨p.sub, f p.pt, fun h hh => by rw [← map_smul, p.smul_pt h hh]⟩

lemma OverPoint.quotMap_push (f : X →[G] X') (p : OverPoint G X) :
    ⇑(p.push f).quotMap = f ∘ p.quotMap := by
  funext q
  induction q using QuotientGroup.induction_on with | H a => ?_
  exact (map_smul f a p.pt).symm

lemma OverPoint.mark_push (f : X →[G] X') (p : OverPoint G X) (K : Subgroup G) (x' : X') :
    (p.push f).mark K x' = count K (⇑f ∘ ⇑p.quotMap) x' :=
  count_congr K (GSetEquiv.refl G (G ⧸ p.sub)) (fun q => congrFun (quotMap_push f p) q) x'

/-- **Push-forward** `f_* : A(G; X) → A(G; X')`, `[φ : Y → X] ↦ [f φ : Y → X']`. -/
def push (f : X →[G] X') : BurnsideOver G X →+ BurnsideOver G X' :=
  lift fun o => basisElt (Quotient.mk _ (o.out.push f))

variable [Finite G]

/-- The marks of a push-forward: `φ_(K, x')(f_* a) = Σ_{f x = x'} φ_(K, x)(a)`. -/
theorem markOver_push [Fintype X] [DecidableEq X'] (f : X →[G] X') (K : Subgroup G) (x' : X')
    (a : BurnsideOver G X) :
    markOver K x' (push f a) =
      ∑ x ∈ Finset.univ.filter (fun x => f x = x'), markOver K x a := by
  induction a using induction_on with
  | h0 => simp
  | hb o =>
    rw [push, lift_basisElt, markOver_basisElt, mark_out, OverPoint.mark_push, count_comp,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => (markOver_basisElt K x o).symm
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, ← Finset.sum_add_distrib]; simp
  | hneg a ha => rw [map_neg, map_neg, ha, ← Finset.sum_neg_distrib]; simp

/-- The push-forward of a class is the class of the composite. -/
theorem push_classOver [Finite X] {Y : Type*} [MulAction G Y] [Finite Y] (f : X →[G] X')
    (φ : Y →[G] X) : push f (classOver Y φ) = classOver Y (f.comp φ) := by
  classical
  let _ := Fintype.ofFinite X
  refine ext_markOver fun K x' => ?_
  rw [markOver_push, markOver_classOver, show ⇑(f.comp φ) = ⇑f ∘ ⇑φ from rfl, count_comp,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => markOver_classOver K x Y φ

/-- The product of basis elements: the fibre product over `X`. -/
def mulBasis (o o' : OverType G X) : BurnsideOver G X :=
  classOver (FibProd o.out.quotMap o'.out.quotMap)
    (o.out.quotMap.comp (FibProd.fstHom o.out.quotMap o'.out.quotMap))

/-- The product `A(G; X) × A(G; X) → A(G; X)` by fibre products over `X`. -/
def mulHom : BurnsideOver G X →+ BurnsideOver G X →+ BurnsideOver G X :=
  lift fun o => lift fun o' => mulBasis o o'

instance : Mul (BurnsideOver G X) := ⟨fun a b => mulHom a b⟩

lemma mul_def (a b : BurnsideOver G X) : a * b = mulHom a b := rfl

/-- The marks are multiplicative. -/
theorem markOver_mul (K : Subgroup G) (x : X) (a b : BurnsideOver G X) :
    markOver K x (a * b) = markOver K x a * markOver K x b := by
  have hb : ∀ o o', markOver K x (basisElt o * basisElt o') =
      markOver K x (basisElt o) * markOver K x (basisElt o') := fun o o' => by
    rw [mul_def, mulHom, lift_basisElt, lift_basisElt, mulBasis, markOver_classOver,
      FibProd.count_comp_fstHom, Nat.cast_mul, markOver_basisElt, markOver_basisElt]
    rfl
  have h1 : ∀ o', markOver K x (a * basisElt o') = markOver K x a * markOver K x (basisElt o') :=
    fun o' => by
      induction a using induction_on with
      | h0 => simp [mul_def]
      | hb o => exact hb o o'
      | hadd a a' ha ha' => simp only [mul_def, map_add, AddMonoidHom.add_apply] at ha ha' ⊢
                            rw [ha, ha', add_mul]
      | hneg a ha => simp only [mul_def, map_neg, AddMonoidHom.neg_apply] at ha ⊢
                     rw [ha, neg_mul]
  induction b using induction_on with
  | h0 => simp [mul_def]
  | hb o' => exact h1 o'
  | hadd b b' hb' hb'' => simp only [mul_def, map_add] at hb' hb'' ⊢
                          rw [hb', hb'', mul_add]
  | hneg b hb' => simp only [mul_def, map_neg] at hb' ⊢
                  rw [hb', mul_neg]

/-- The product of two classes is the class of the fibre product over `X`. -/
theorem classOver_mul {Y Y' : Type*} [MulAction G Y] [MulAction G Y'] [Finite Y] [Finite Y']
    (φ : Y →[G] X) (ψ : Y' →[G] X) :
    classOver Y φ * classOver Y' ψ = classOver (FibProd φ ψ) (φ.comp (FibProd.fstHom φ ψ)) :=
  ext_markOver fun K x => by
    rw [markOver_mul, markOver_classOver, markOver_classOver, markOver_classOver,
      FibProd.count_comp_fstHom, Nat.cast_mul]

variable [Finite X]

/-- **Pullback** `f^* : A(G; X') → A(G; X)`, `[φ : Y → X'] ↦ [X ×_{X'} Y → X]`. -/
def pull (f : X →[G] X') : BurnsideOver G X' →+ BurnsideOver G X :=
  lift fun o => classOver (FibProd f o.out.quotMap) (FibProd.fstHom f o.out.quotMap)

/-- The marks of a pullback: `φ_(K, x)(f^* b) = φ_(K, f x)(b)` for `x ∈ X^K` (and `0` otherwise,
`markOver_eq_zero`). -/
theorem markOver_pull (f : X →[G] X') (K : Subgroup G) {x : X} (hx : x ∈ fixedPointsSet K X)
    (b : BurnsideOver G X') : markOver K x (pull f b) = markOver K (f x) b := by
  induction b using induction_on with
  | h0 => simp
  | hb o =>
    rw [pull, lift_basisElt, markOver_classOver, FibProd.count_fstHom K hx, markOver_basisElt]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | hneg a ha => rw [map_neg, map_neg, ha, map_neg]

/-- The pullback of a class is the class of the fibre product. -/
theorem pull_classOver (f : X →[G] X') {Y : Type*} [MulAction G Y] [Finite Y] (φ : Y →[G] X') :
    pull f (classOver Y φ) = classOver (FibProd f φ) (FibProd.fstHom f φ) := by
  refine ext_markOver fun K x => ?_
  by_cases hx : x ∈ fixedPointsSet K X
  · rw [markOver_pull f K hx, markOver_classOver, markOver_classOver, FibProd.count_fstHom K hx]
  · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

instance : One (BurnsideOver G X) := ⟨classOver X (MulActionHom.id G)⟩

omit [Finite G] in
lemma one_def : (1 : BurnsideOver G X) = classOver X (MulActionHom.id G) := rfl

omit [Finite G] in
/-- The mark of the unit `[id : X → X]`: `1` at the `K`-fixed points, `0` elsewhere. -/
theorem markOver_one (K : Subgroup G) {x : X} (hx : x ∈ fixedPointsSet K X) :
    markOver K x (1 : BurnsideOver G X) = 1 := by
  rw [one_def, markOver_classOver, count, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun y y' => Subtype.ext (y.2.2.trans y'.2.2.symm)⟩, ⟨⟨x, hx, rfl⟩⟩⟩

instance : Pow (BurnsideOver G X) ℕ := ⟨fun a n => npowRec n a⟩
instance : NatCast (BurnsideOver G X) := ⟨fun n => n • (1 : BurnsideOver G X)⟩
instance : IntCast (BurnsideOver G X) := ⟨fun n => n • (1 : BurnsideOver G X)⟩

/-- All marks at once, at the pairs `(K, x)` with `x ∈ X^K`. -/
def ghost (a : BurnsideOver G X) : {p : Subgroup G × X // p.2 ∈ fixedPointsSet p.1 X} → ℤ :=
  fun p => markOver p.1.1 p.1.2 a

omit [Finite X] in
lemma ghost_injective : Function.Injective (ghost : BurnsideOver G X → _) := fun a b h =>
  ext_markOver fun K x => by
    by_cases hx : x ∈ fixedPointsSet K X
    · exact congrFun h ⟨(K, x), hx⟩
    · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

/-- `A(G; X)` is a commutative ring under fibre products over `X` (finite `G` and `X`), with unit
`[id : X → X]`. -/
instance : CommRing (BurnsideOver G X) := by
  have h1 : ghost (1 : BurnsideOver G X) = 1 := funext fun p => markOver_one p.1.1 p.2
  have hpow : ∀ (a : BurnsideOver G X) (n : ℕ), ghost (a ^ n) = ghost a ^ n := by
    intro a n
    induction n with
    | zero =>
      change ghost 1 = ghost a ^ 0
      rw [pow_zero]
      exact h1
    | succ n ih =>
      funext p
      change markOver p.1.1 p.1.2 (npowRec n a * a) = _
      rw [markOver_mul, pow_succ]
      exact congrArg (· * markOver p.1.1 p.1.2 a) (congrFun ih p)
  exact Function.Injective.commRing ghost ghost_injective
    (funext fun p => map_zero (markOver p.1.1 p.1.2)) h1
    (fun a b => funext fun p => map_add (markOver p.1.1 p.1.2) a b)
    (fun a b => funext fun p => markOver_mul p.1.1 p.1.2 a b)
    (fun a => funext fun p => map_neg (markOver p.1.1 p.1.2) a)
    (fun a b => funext fun p => map_sub (markOver p.1.1 p.1.2) a b)
    (fun n a => funext fun p => map_nsmul (markOver p.1.1 p.1.2) n a)
    (fun n a => funext fun p => map_zsmul (markOver p.1.1 p.1.2) n a)
    hpow
    (fun n => funext fun p => by
      change markOver p.1.1 p.1.2 (n • (1 : BurnsideOver G X)) = (n : ℤ)
      rw [map_nsmul, markOver_one p.1.1 p.2, nsmul_one])
    (fun n => funext fun p => by
      change markOver p.1.1 p.1.2 (n • (1 : BurnsideOver G X)) = (n : ℤ)
      rw [map_zsmul, markOver_one p.1.1 p.2, zsmul_one]
      simp)

end Operations

end BurnsideOver

end TopComb
