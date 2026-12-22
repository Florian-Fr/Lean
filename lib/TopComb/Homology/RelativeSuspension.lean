module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# The suspension of pairs in singular homology

For a space `Y` and a subset `Q ⊆ Y`, the product of the pair `(I, ∂I)` with `(Y, Q)` is the pair
`(I × Y, ∂I × Y ∪ I × Q)` (`TopComb.RelativeSuspension.pair`). The product with the canonical
class `z ∈ H₁(I, ∂I)` is a map

`σ_z : Hₚ(Y, Q) ⟶ Hₚ₊₁((I, ∂I) × (Y, Q))`

(`TopComb.RelativeSuspension.suspension`). It is built without a cross product of pairs: the
homotopy `(t, y) ↦ (t, y)` from the bottom end `y ↦ (0, y)` to the top end `y ↦ (1, y)` gives a
chain homotopy `h` on singular chains, `i₀ - i₁ = ∂h + h∂` (the prism operator), and `σ = -h`
descends to a map `C(Y, Q) ⟶ C(I × Y, ∂I × Y ∪ I × Q)` of degree `+1` which anticommutes with the
boundary, since both ends lie in the subspace. On chains this is the boundary formula

`∂(z × c) = i₁ c - i₀ c - z × ∂c`

of T. tom Dieck, *Transformation Groups*, II(3.6) for the first factor `(I, ∂I)`.

## Main results

* `TopComb.RelativeSuspension.liftCycles_suspension_δ`, `chain_formula`: the boundary formula on
  chains (tom Dieck II(3.6) for the factor `(I, ∂I)`).
* `TopComb.RelativeSuspension.singularHomologyπ_suspension_δ`: on absolute classes, the connecting
  morphism of the product pair after `σ_z` is `i₁ - i₀`.
* `TopComb.RelativeSuspension.suspension_comp_outerTriple_δ`: for `S ⊆ Q ⊆ Y`, the connecting
  morphism of the triple `(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)` after `σ_z` is minus `σ_z` of
  `(Q, S)` after the connecting morphism of `(Y, Q, S)` (tom Dieck II(3.7), (3.8)).
* `TopComb.RelativeSuspension.suspension_naturality`: naturality in maps of pairs.
* `TopComb.RelativeSuspension.suspension_triple_δ`, `isIso_suspension`: `σ_z` followed by the
  connecting morphism of the triple `(I × Y, ∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)` is the map induced by
  the top end, and `σ_z` is an isomorphism for every pair, with no hypothesis on `Q` (the top end
  is an isomorphism by excision of `[0, 1/2) × Y` and a deformation of the slab).

The chain-level arguments use generalized elements: a class of `Hₚ(Y, Q)` is represented by a
chain `c` of `Y` and its boundary `c'` in `Q` (`TopComb.singularHomology_hom_ext`), and connecting
morphisms are computed by `ShortComplex.ShortExact.δ_eq`.

Coefficients are an object of an abelian category with coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology unitInterval MonoidalCategory

universe w v u

namespace TopComb

/-! ### Maps of degree one which anticommute with the differentials -/

namespace ChainComplexShift

variable {C : Type u} [Category.{v} C] [Abelian C] {K L : ChainComplex C ℕ}
  (s : ∀ p, K.X p ⟶ L.X (p + 1))
  (hs : ∀ p, s (p + 1) ≫ L.d (p + 2) (p + 1) = -(K.d (p + 1) p ≫ s p))
  (hs₀ : s 0 ≫ L.d 1 0 = 0)

include hs hs₀ in
theorem iCycles_comp_comp_d (p : ℕ) : K.iCycles p ≫ s p ≫ L.d (p + 1) p = 0 := by
  cases p with
  | zero => rw [hs₀, comp_zero]
  | succ q => rw [hs q, Preadditive.comp_neg, ← Category.assoc, K.iCycles_d, zero_comp, neg_zero]

/-- The map of cycles `Zₚ(K) ⟶ Zₚ₊₁(L)` induced by `s`. -/
def cyclesMap (p : ℕ) : K.cycles p ⟶ L.cycles (p + 1) :=
  L.liftCycles (K.iCycles p ≫ s p) p (ChainComplex.next_nat_succ p) (by
    rw [Category.assoc]; exact iCycles_comp_comp_d s hs hs₀ p)

@[reassoc (attr := simp)]
theorem cyclesMap_i (p : ℕ) : cyclesMap s hs hs₀ p ≫ L.iCycles (p + 1) = K.iCycles p ≫ s p :=
  L.liftCycles_i _ _ _ _

include hs in
theorem d_comp_comp_d (p : ℕ) : K.d (p + 1) p ≫ s p ≫ L.d (p + 1) p = 0 := by
  have h : K.d (p + 1) p ≫ s p = -(s (p + 1) ≫ L.d (p + 2) (p + 1)) := by rw [hs p, neg_neg]
  rw [← Category.assoc, h, Preadditive.neg_comp, Category.assoc, L.d_comp_d, comp_zero, neg_zero]

theorem toCycles_cyclesMap_homologyπ (p : ℕ) :
    K.toCycles (p + 1) p ≫ cyclesMap s hs hs₀ p ≫ L.homologyπ (p + 1) = 0 := by
  have h : K.toCycles (p + 1) p ≫ cyclesMap s hs hs₀ p =
      L.liftCycles (K.d (p + 1) p ≫ s p) p (ChainComplex.next_nat_succ p) (by
        rw [Category.assoc]; exact d_comp_comp_d s hs p) := by
    rw [← cancel_mono (L.iCycles (p + 1)), Category.assoc, cyclesMap_i, L.liftCycles_i,
      K.toCycles_i_assoc]
  rw [← Category.assoc, h]
  exact L.liftCycles_homologyπ_eq_zero_of_boundary _ _ _ (-s (p + 1))
    (by rw [Preadditive.neg_comp, hs p, neg_neg])

/-- The map `Hₚ(K) ⟶ Hₚ₊₁(L)` induced by a map of degree one which anticommutes with the
differentials. -/
def homologyMap (p : ℕ) : K.homology p ⟶ L.homology (p + 1) :=
  (K.homologyIsCokernel (p + 1) p (ChainComplex.prev ℕ p)).desc
    (CokernelCofork.ofπ (cyclesMap s hs hs₀ p ≫ L.homologyπ (p + 1))
      (toCycles_cyclesMap_homologyπ s hs hs₀ p))

@[reassoc (attr := simp)]
theorem homologyπ_homologyMap (p : ℕ) :
    K.homologyπ p ≫ homologyMap s hs hs₀ p = cyclesMap s hs hs₀ p ≫ L.homologyπ (p + 1) :=
  (K.homologyIsCokernel (p + 1) p (ChainComplex.prev ℕ p)).fac _ WalkingParallelPair.one

/-- On the class of a cycle `x`, the map is the class of `s x`. -/
@[reassoc]
theorem liftCycles_homologyπ_homologyMap {B : C} (p : ℕ) (x : B ⟶ K.X p) (j : ℕ)
    (hj : (ComplexShape.down ℕ).next p = j) (hx : x ≫ K.d p j = 0) :
    K.liftCycles x j hj hx ≫ K.homologyπ p ≫ homologyMap s hs hs₀ p =
      L.liftCycles (x ≫ s p) p (ChainComplex.next_nat_succ p) (by
        rw [← K.liftCycles_i x j hj hx]
        simp only [Category.assoc]
        rw [iCycles_comp_comp_d s hs hs₀, comp_zero]) ≫ L.homologyπ (p + 1) := by
  rw [homologyπ_homologyMap, ← Category.assoc]
  congr 1
  rw [← cancel_mono (L.iCycles (p + 1)), Category.assoc, cyclesMap_i, L.liftCycles_i,
    K.liftCycles_i_assoc]

variable {K' L' : ChainComplex C ℕ} (s' : ∀ p, K'.X p ⟶ L'.X (p + 1))
  (hs' : ∀ p, s' (p + 1) ≫ L'.d (p + 2) (p + 1) = -(K'.d (p + 1) p ≫ s' p))
  (hs'₀ : s' 0 ≫ L'.d 1 0 = 0)

/-- Naturality of `homologyMap` for chain maps commuting with the maps of degree one. -/
@[reassoc]
theorem homologyMap_naturality (f : K ⟶ K') (g : L ⟶ L')
    (hfg : ∀ p, f.f p ≫ s' p = s p ≫ g.f (p + 1)) (p : ℕ) :
    HomologicalComplex.homologyMap f p ≫ homologyMap s' hs' hs'₀ p =
      homologyMap s hs hs₀ p ≫ HomologicalComplex.homologyMap g (p + 1) := by
  rw [← cancel_epi (K.homologyπ p), HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_homologyMap, homologyπ_homologyMap_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (L'.iCycles (p + 1)), Category.assoc, cyclesMap_i, Category.assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc, cyclesMap_i_assoc,
    hfg]

end ChainComplexShift

/-! ### The product pair `(I, ∂I) × (Y, Q)` and the chain-level product with `z` -/

namespace RelativeSuspension

variable {Y : TopCat.{w}} (Q : Set Y)

/-- The subspace `∂I × Y ∪ I × Q` of `I × Y`. -/
def base : Set (I × Y) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Q}

theorem mem_base {p : I × Y} : p ∈ base Q ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Q := Iff.rfl

/-- The product pair `(I, ∂I) × (Y, Q) = (I × Y, ∂I × Y ∪ I × Q)`. -/
abbrev pair : TopPair.{w} := TopPair.ofSubset (X := TopCat.of (I × Y)) (base Q)

variable (Y) in
/-- The end `y ↦ (t, y)` of the cylinder `I × Y` at the time `t`. -/
def endMap (t : I) : Y ⟶ TopCat.of (I × Y) := TopCat.ofHom ⟨fun y ↦ (t, y), by fun_prop⟩

@[simp]
theorem endMap_apply (t : I) (y : Y) : endMap Y t y = (t, y) := rfl

/-- The bottom end `y ↦ (0, y)`, as a map of pairs `(Y, Q) ⟶ (I, ∂I) × (Y, Q)`. -/
def bot : TopPair.ofSubset Q ⟶ pair Q :=
  TopPair.ofHom (endMap Y 0)
    (TopCat.ofHom ⟨fun q ↦ ⟨(0, q.1), (mem_base Q).2 (Or.inl rfl)⟩, by fun_prop⟩) rfl

/-- The top end `y ↦ (1, y)`, as a map of pairs `(Y, Q) ⟶ (I, ∂I) × (Y, Q)`. -/
def top : TopPair.ofSubset Q ⟶ pair Q :=
  TopPair.ofHom (endMap Y 1)
    (TopCat.ofHom ⟨fun q ↦ ⟨(1, q.1), (mem_base Q).2 (Or.inr (Or.inl rfl))⟩, by fun_prop⟩) rfl

/-- The homotopy of pairs `(t, y) ↦ (t, y)` from the bottom end to the top end. -/
def pairHomotopy : TopPair.Homotopy (bot Q) (top Q) where
  fst :=
    { toFun p := p
      continuous_toFun := continuous_id
      map_zero_left _ := rfl
      map_one_left _ := rfl }
  snd :=
    { toFun p := ⟨(p.1, p.2.1), (mem_base Q).2 (Or.inr (Or.inr p.2.2))⟩
      continuous_toFun := by fun_prop
      map_zero_left _ := rfl
      map_one_left _ := rfl }
  w := rfl

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

theorem singularChainComplexMap_bot : TopPair.singularChainComplexMap (bot Q) R = 0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac (bot Q) R
    (TopCat.ofHom ⟨fun y ↦ ⟨(0, y), (mem_base Q).2 (Or.inl rfl)⟩, by fun_prop⟩) (by
      rfl)

theorem singularChainComplexMap_top : TopPair.singularChainComplexMap (top Q) R = 0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac (top Q) R
    (TopCat.ofHom ⟨fun y ↦ ⟨(1, y), (mem_base Q).2 (Or.inr (Or.inl rfl))⟩, by fun_prop⟩) (by
      rfl)

/-- **The product with `z ∈ H₁(I, ∂I)` on relative chains**, `c ↦ z × c`, of degree `+1`: minus
the chain homotopy of the homotopy from the bottom end to the top end. -/
def chain (p : ℕ) : ((TopPair.ofSubset Q).singularChainComplex R).X p ⟶
    ((pair Q).singularChainComplex R).X (p + 1) :=
  -((pairHomotopy Q).singularChainComplexMap R).hom p (p + 1)

theorem bot_f (p : ℕ) : (TopPair.singularChainComplexMap (bot Q) R).f p = 0 := by
  rw [singularChainComplexMap_bot]; rfl

theorem top_f (p : ℕ) : (TopPair.singularChainComplexMap (top Q) R).f p = 0 := by
  rw [singularChainComplexMap_top]; rfl

theorem chain_d (p : ℕ) :
    chain Q R (p + 1) ≫ ((pair Q).singularChainComplex R).d (p + 2) (p + 1) =
      -(((TopPair.ofSubset Q).singularChainComplex R).d (p + 1) p ≫ chain Q R p) := by
  have h := ((pairHomotopy Q).singularChainComplexMap R).comm (p + 1)
  rw [bot_f, top_f, Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, add_zero] at h
  simp only [chain, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
  exact (add_eq_zero_iff_eq_neg.mp h.symm).symm

theorem chain_zero_d :
    chain Q R 0 ≫ ((pair Q).singularChainComplex R).d 1 0 = 0 := by
  have h := ((pairHomotopy Q).singularChainComplexMap R).comm 0
  rw [bot_f, top_f, Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, add_zero,
    zero_add] at h
  simp only [chain, Preadditive.neg_comp, ← h, neg_zero]

/-- **The suspension of pairs** `σ_z : Hₚ(Y, Q) ⟶ Hₚ₊₁((I, ∂I) × (Y, Q))`, the product with the
canonical class `z ∈ H₁(I, ∂I)` (T. tom Dieck, *Transformation Groups*, p. 114). -/
def suspension (p : ℕ) :
    (TopPair.ofSubset Q).singularHomology R p ⟶ (pair Q).singularHomology R (p + 1) :=
  ChainComplexShift.homologyMap (chain Q R) (chain_d Q R) (chain_zero_d Q R) p

end RelativeSuspension

/-! ### The connecting morphism of a pair on chains -/

section PairDelta

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (P : TopPair.{w})

/-- The relative cycle `[c]` of a chain `c` of `X` whose boundary `c'` lies in `A`. -/
theorem pair_cycle {B : A} (p : ℕ)
    (c : B ⟶ ((TopPair.toSSetPair.obj P).right.chainComplex R).X (p + 1))
    (c' : B ⟶ ((TopPair.toSSetPair.obj P).left.chainComplex R).X p)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f p =
      c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d (p + 1) p) :
    (c ≫ (P.singularChainComplexπ R).f (p + 1)) ≫ (P.singularChainComplex R).d (p + 1) p = 0 := by
  rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ← hc,
    Category.assoc, SSetPair.chainComplex_condition_f, comp_zero]

theorem pair_boundary_cycle {B : A} (p : ℕ)
    (c : B ⟶ ((TopPair.toSSetPair.obj P).right.chainComplex R).X (p + 1))
    (c' : B ⟶ ((TopPair.toSSetPair.obj P).left.chainComplex R).X p)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f p =
      c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d (p + 1) p) :
    c' ≫ ((TopPair.toSSetPair.obj P).left.chainComplex R).d p ((ComplexShape.down ℕ).next p) =
      0 := by
  rw [← cancel_mono ((SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f
    ((ComplexShape.down ℕ).next p)), Category.assoc, ← HomologicalComplex.Hom.comm,
    reassoc_of% hc]
  simp only [Functor.id_obj, HomologicalComplex.d_comp_d, comp_zero, zero_comp]

/-- **The connecting morphism of a pair on chains**: if `c` is a chain of `X` whose boundary is a
chain `c'` of `A`, then `∂[c] = [c']`. -/
@[reassoc]
theorem liftCycles_singularHomologyδ {B : A} (p : ℕ)
    (c : B ⟶ ((TopPair.toSSetPair.obj P).right.chainComplex R).X (p + 1))
    (c' : B ⟶ ((TopPair.toSSetPair.obj P).left.chainComplex R).X p)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f p =
      c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d (p + 1) p) :
    (P.singularChainComplex R).liftCycles (c ≫ (P.singularChainComplexπ R).f (p + 1)) p
        (ChainComplex.next_nat_succ p) (pair_cycle R P p c c' hc) ≫
      (P.singularChainComplex R).homologyπ (p + 1) ≫ P.singularHomologyδ R (p + 1) p =
    ((TopPair.toSSetPair.obj P).left.chainComplex R).liftCycles c' _ rfl
        (pair_boundary_cycle R P p c c' hc) ≫
      ((TopPair.toSSetPair.obj P).left.chainComplex R).homologyπ p :=
  (P.shortExact_singularChainComplexShortComplex R).δ_eq (p + 1) p (by simp) _ _ c rfl c' hc _ rfl

/-- The class of a relative cycle `[c]`, `c` a chain of `X` with boundary in `A`, in any degree. -/
theorem pair_cycle' {B : A} (p : ℕ) {j : ℕ}
    (c : B ⟶ ((TopPair.toSSetPair.obj P).right.chainComplex R).X p)
    (c' : B ⟶ ((TopPair.toSSetPair.obj P).left.chainComplex R).X j)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f j =
      c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p j) :
    (c ≫ (P.singularChainComplexπ R).f p) ≫ (P.singularChainComplex R).d p j = 0 := by
  rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ← hc,
    Category.assoc, SSetPair.chainComplex_condition_f, comp_zero]

/-- **Morphisms out of relative homology are determined on lifted relative cycles**: on the
classes `[c]` of the chains `c` of `X` whose boundaries `c'` lie in `A`. -/
theorem singularHomology_hom_ext {Z : A} (p : ℕ) {f g : P.singularHomology R p ⟶ Z} (j : ℕ)
    (hj : (ComplexShape.down ℕ).next p = j)
    (h : ∀ (B : A) (c : B ⟶ ((TopPair.toSSetPair.obj P).right.chainComplex R).X p)
      (c' : B ⟶ ((TopPair.toSSetPair.obj P).left.chainComplex R).X j)
      (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f j =
        c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p j),
      (P.singularChainComplex R).liftCycles (c ≫ (P.singularChainComplexπ R).f p) j hj
          (pair_cycle' R P p c c' hc) ≫ (P.singularChainComplex R).homologyπ p ≫ f =
        (P.singularChainComplex R).liftCycles (c ≫ (P.singularChainComplexπ R).f p) j hj
          (pair_cycle' R P p c c' hc) ≫ (P.singularChainComplex R).homologyπ p ≫ g) :
    f = g := by
  subst hj
  let K := P.singularChainComplex R
  let q := (P.singularChainComplexπ R).f p
  rw [← cancel_epi (K.homologyπ p), ← cancel_epi (pullback.fst (K.iCycles p) q)]
  let c := pullback.snd (K.iCycles p) q
  have hcd : (c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p
      ((ComplexShape.down ℕ).next p)) ≫ (P.singularChainComplexπ R).f _ = 0 := by
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc, ← pullback.condition,
      Category.assoc, K.iCycles_d, comp_zero]
  let hk := Abelian.monoIsKernelOfCokernel _
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX R
      ((ComplexShape.down ℕ).next p))
  let c' := hk.lift (KernelFork.ofι _ hcd)
  have hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f _ =
      c ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p _ :=
    hk.fac (KernelFork.ofι _ hcd) WalkingParallelPair.zero
  have hfst : pullback.fst (K.iCycles p) q =
      K.liftCycles (c ≫ q) _ rfl (pair_cycle' R P p c c' hc) := by
    rw [← cancel_mono (K.iCycles p), K.liftCycles_i, pullback.condition]
  rw [hfst]
  exact h _ c c' hc

/-- Naturality of the quotient map to relative chains, with all objects in the form of the
singular pair of simplicial sets. -/
theorem π_naturality {P' : TopPair.{w}} (f : P ⟶ P') (p : ℕ) :
    (SSet.chainComplexMap (TopPair.toSSetPair.map f).right R).f p ≫
        (P'.singularChainComplexπ R).f p =
      (P.singularChainComplexπ R).f p ≫ (TopPair.singularChainComplexMap f R).f p :=
  HomologicalComplex.congr_hom
    (((SSetPair.chainComplexFunctorπ A).app R).naturality (TopPair.toSSetPair.map f)) p

end PairDelta

theorem liftCycles_congr {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℕ)
    {B : C} {p j : ℕ} {x x' : B ⟶ K.X p} (h : x = x') (hj : (ComplexShape.down ℕ).next p = j)
    (hx : x ≫ K.d p j = 0) :
    K.liftCycles x j hj hx = K.liftCycles x' j hj (h ▸ hx) := by
  subst h; rfl

section Formulas

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

theorem liftCycles_add_homologyπ {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℕ) {B : C} {p j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (x y : B ⟶ K.X p) (hx : x ≫ K.d p j = 0) (hy : y ≫ K.d p j = 0) :
    K.liftCycles (x + y) j hj (by rw [Preadditive.add_comp, hx, hy, add_zero]) ≫ K.homologyπ p =
      K.liftCycles x j hj hx ≫ K.homologyπ p + K.liftCycles y j hj hy ≫ K.homologyπ p := by
  rw [← Preadditive.add_comp]
  congr 1
  rw [← cancel_mono (K.iCycles p), Preadditive.add_comp, K.liftCycles_i, K.liftCycles_i,
    K.liftCycles_i]

theorem liftCycles_neg_homologyπ {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℕ) {B : C} {p j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (x : B ⟶ K.X p) (hx : x ≫ K.d p j = 0) :
    K.liftCycles (-x) j hj (by rw [Preadditive.neg_comp, hx, neg_zero]) ≫ K.homologyπ p =
      -(K.liftCycles x j hj hx ≫ K.homologyπ p) := by
  rw [← Preadditive.neg_comp]
  congr 1
  rw [← cancel_mono (K.iCycles p), Preadditive.neg_comp, K.liftCycles_i, K.liftCycles_i]

theorem liftCycles_iCycles_comp {C : Type u} [Category.{v} C] [Abelian C]
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) {p j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (h : (K.iCycles p ≫ φ.f p) ≫ L.d p j = 0) :
    L.liftCycles (K.iCycles p ≫ φ.f p) j hj h = HomologicalComplex.cyclesMap φ p := by
  rw [← cancel_mono (L.iCycles p), L.liftCycles_i, HomologicalComplex.cyclesMap_i]

/-- The class of a cycle followed by the map induced by a chain map. -/
@[reassoc]
theorem liftCycles_homologyπ_homologyMap {C : Type u} [Category.{v} C] [Abelian C]
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) {B : C} {n j : ℕ}
    (hj : (ComplexShape.down ℕ).next n = j) (x : B ⟶ K.X n) (hx : x ≫ K.d n j = 0) :
    K.liftCycles x j hj hx ≫ K.homologyπ n ≫ HomologicalComplex.homologyMap φ n =
      L.liftCycles (x ≫ φ.f n) j hj (by rw [Category.assoc, φ.comm, reassoc_of% hx, zero_comp]) ≫
        L.homologyπ n := by
  rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]

theorem aux_eq₁ {C : Type u} [Category.{v} C] [Preadditive C] {B X₀ X₁ X₂ X₄ X₅ X₆ Z : C}
    (c : B ⟶ X₀) (t b : X₀ ⟶ X₁) (c' : B ⟶ X₂) (P : X₂ ⟶ X₁) (π : X₁ ⟶ Z) (q : X₂ ⟶ X₄)
    (e : X₄ ⟶ X₅) (ch : X₅ ⟶ X₆) (jj : X₆ ⟶ Z) (ht : t ≫ π = 0) (hb : b ≫ π = 0)
    (H : q ≫ e ≫ ch ≫ jj = -(P ≫ π)) :
    (c ≫ t - c ≫ b + c' ≫ P) ≫ π = -(((c' ≫ q) ≫ e) ≫ ch) ≫ jj := by
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, ht, hb, comp_zero,
    sub_zero, zero_add, H, Preadditive.comp_neg, neg_neg]

theorem aux_eq₂ {C : Type u} [Category.{v} C] [Preadditive C] {X₂ X₄ X₅ X₆ X₇ X₈ X₁ Z : C}
    (q : X₂ ⟶ X₄) (e : X₄ ⟶ X₅) (u : X₂ ⟶ X₇) (πS : X₇ ⟶ X₅) (ch : X₅ ⟶ X₆)
    (pr : X₇ ⟶ X₈) (πP : X₈ ⟶ X₆) (jj : X₆ ⟶ Z) (v' : X₈ ⟶ X₁) (π : X₁ ⟶ Z) (P : X₂ ⟶ X₁)
    (hq : u ≫ πS = q ≫ e) (hc : πS ≫ ch = -(pr ≫ πP)) (hj : v' ≫ π = πP ≫ jj)
    (hP : P = u ≫ pr ≫ v') :
    q ≫ e ≫ ch ≫ jj = -(P ≫ π) := by
  rw [← Category.assoc q e, ← hq, Category.assoc, ← Category.assoc πS, hc, hP]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, hj]

end Formulas

namespace RelativeSuspension

variable {Y : TopCat.{w}} (Q : Set Y)
variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The prism operator: the chain homotopy on singular chains of `Y` of the homotopy from the
bottom end to the top end. -/
abbrev prism :
    _root_.Homotopy (SSet.chainComplexMap (TopPair.toSSetPair.map (bot Q)).right R)
      (SSet.chainComplexMap (TopPair.toSSetPair.map (top Q)).right R) :=
  (pairHomotopy Q).toSSetPair.right.chainComplexMap R

/-- The prism operator on singular chains of `Q`, with values in chains of `∂I × Y ∪ I × Q`. -/
abbrev prismBase :
    _root_.Homotopy (SSet.chainComplexMap (TopPair.toSSetPair.map (bot Q)).left R)
      (SSet.chainComplexMap (TopPair.toSSetPair.map (top Q)).left R) :=
  (pairHomotopy Q).toSSetPair.left.chainComplexMap R

theorem π_chain (p : ℕ) :
    ((TopPair.ofSubset Q).singularChainComplexπ R).f p ≫ chain Q R p =
      -((prism Q R).hom p (p + 1) ≫ ((pair Q).singularChainComplexπ R).f (p + 1)) := by
  rw [chain, Preadditive.comp_neg]
  congr 1
  have h := (pairHomotopy Q).singularChainComplexMap_hom R p (p + 1)
  rw [← TopPair.Homotopy.toSSetPair_right] at h
  exact h

theorem incl_prism (p q : ℕ) :
    (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).hom R).f p ≫
        (prism Q R).hom p q =
      (prismBase Q R).hom p q ≫
        (SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R).f q :=
  SSet.Homotopy.chainComplexMap_hom_comm _ _ (pairHomotopy Q).toSSetPair.w R p q

/-- The bottom end `y ↦ (0, y)` with values in `∂I × Y ∪ I × Q`. -/
def botBase : Y ⟶ (pair Q).snd :=
  TopCat.ofHom ⟨fun y ↦ ⟨(0, y), (mem_base Q).2 (Or.inl rfl)⟩, by fun_prop⟩

/-- The top end `y ↦ (1, y)` with values in `∂I × Y ∪ I × Q`. -/
def topBase : Y ⟶ (pair Q).snd :=
  TopCat.ofHom ⟨fun y ↦ ⟨(1, y), (mem_base Q).2 (Or.inr (Or.inl rfl))⟩, by fun_prop⟩

theorem botBase_map : botBase Q ≫ (pair Q).map = TopPair.Hom.fst (bot Q) := rfl

theorem topBase_map : topBase Q ≫ (pair Q).map = TopPair.Hom.fst (top Q) := rfl

/-- The chain map of the bottom end into the chains of `∂I × Y ∪ I × Q`. -/
abbrev botChain : (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R ⟶
    (TopPair.toSSetPair.obj (pair Q)).left.chainComplex R :=
  SSet.chainComplexMap (TopCat.toSSet.map (botBase Q)) R

/-- The chain map of the top end into the chains of `∂I × Y ∪ I × Q`. -/
abbrev topChain : (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R ⟶
    (TopPair.toSSetPair.obj (pair Q)).left.chainComplex R :=
  SSet.chainComplexMap (TopCat.toSSet.map (topBase Q)) R

theorem botChain_incl :
    botChain Q R ≫ SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R =
      SSet.chainComplexMap (TopPair.toSSetPair.map (bot Q)).right R := by
  show SSet.chainComplexMap (TopCat.toSSet.map (botBase Q)) R ≫
      SSet.chainComplexMap (TopCat.toSSet.map (pair Q).map) R =
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (bot Q))) R
  rw [← Functor.map_comp, ← Functor.map_comp, botBase_map]; rfl

theorem topChain_incl :
    topChain Q R ≫ SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R =
      SSet.chainComplexMap (TopPair.toSSetPair.map (top Q)).right R := by
  show SSet.chainComplexMap (TopCat.toSSet.map (topBase Q)) R ≫
      SSet.chainComplexMap (TopCat.toSSet.map (pair Q).map) R =
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (top Q))) R
  rw [← Functor.map_comp, ← Functor.map_comp, topBase_map]; rfl

/-- **The boundary formula** `∂(z × c) = i₁ c - i₀ c - z × ∂c` on chains (T. tom Dieck,
*Transformation Groups*, II(3.6) for the factor `(I, ∂I)`), for a chain `c` of `Y` whose boundary
is a chain `c'` of `Q`: the boundary of the absolute chain `z × c = -h c` (`h` the prism operator)
is the chain `i₁ c - i₀ c - z × c'` of `∂I × Y ∪ I × Q`. -/
theorem chain_formula {B : A} (p : ℕ) {j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (c : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).X p)
    (c' : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).X j)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).hom R).f j =
      c ≫ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).d p j) :
    (c ≫ (topChain Q R).f p - c ≫ (botChain Q R).f p + c' ≫ (prismBase Q R).hom j p) ≫
        (SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R).f p =
      (-(c ≫ (prism Q R).hom p (p + 1))) ≫
        ((TopPair.toSSetPair.obj (pair Q)).right.chainComplex R).d (p + 1) p := by
  subst hj
  have hcomm := (prism Q R).comm p
  rw [Homotopy.prevD_chainComplex] at hcomm
  have hprev : (prism Q R).hom p (p + 1) ≫
      ((TopPair.toSSetPair.obj (pair Q)).right.chainComplex R).d (p + 1) p =
      (SSet.chainComplexMap (TopPair.toSSetPair.map (bot Q)).right R).f p -
        (dNext p) (prism Q R).hom -
        (SSet.chainComplexMap (TopPair.toSSetPair.map (top Q)).right R).f p := by
    rw [hcomm]; abel
  have hnext : (dNext p) (prism Q R).hom =
      ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).d p _ ≫
        (prism Q R).hom ((ComplexShape.down ℕ).next p) p := rfl
  have htop : (topChain Q R).f p ≫
      (SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R).f p =
      (SSet.chainComplexMap (TopPair.toSSetPair.map (top Q)).right R).f p := by
    rw [← HomologicalComplex.comp_f, topChain_incl]
  have hbot : (botChain Q R).f p ≫
      (SSet.chainComplexMap (TopPair.toSSetPair.obj (pair Q)).hom R).f p =
      (SSet.chainComplexMap (TopPair.toSSetPair.map (bot Q)).right R).f p := by
    rw [← HomologicalComplex.comp_f, botChain_incl]
  rw [Preadditive.neg_comp, Category.assoc, hprev, hnext]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, htop, hbot,
    ← incl_prism, Preadditive.comp_sub, ← reassoc_of% hc]
  abel

/-- **The boundary formula** on homology: if `c` is a chain of `Y` whose boundary is a chain `c'`
of `Q`, the connecting morphism of the pair `(I, ∂I) × (Y, Q)` sends `σ_z [c]` to the class of
`i₁ c - i₀ c - z × c'` in `∂I × Y ∪ I × Q`. -/
@[reassoc]
theorem liftCycles_suspension_δ {B : A} (p : ℕ) {j : ℕ} (hj : (ComplexShape.down ℕ).next p = j)
    (c : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).X p)
    (c' : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).X j)
    (hc : c' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).hom R).f j =
      c ≫ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R).d p j) :
    ((TopPair.ofSubset Q).singularChainComplex R).liftCycles
        (c ≫ ((TopPair.ofSubset Q).singularChainComplexπ R).f p) j hj
        (pair_cycle' R _ p c c' hc) ≫
      ((TopPair.ofSubset Q).singularChainComplex R).homologyπ p ≫ suspension Q R p ≫
        (pair Q).singularHomologyδ R (p + 1) p =
    ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).liftCycles
        (c ≫ (topChain Q R).f p - c ≫ (botChain Q R).f p + c' ≫ (prismBase Q R).hom j p) _ rfl
        (pair_boundary_cycle R (pair Q) p _ _ (chain_formula Q R p hj c c' hc)) ≫
      ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).homologyπ p := by
  subst hj
  rw [suspension, ChainComplexShift.liftCycles_homologyπ_homologyMap_assoc]
  rw [liftCycles_congr _ (x' := (-(c ≫ (prism Q R).hom p (p + 1))) ≫
    ((pair Q).singularChainComplexπ R).f (p + 1)) (by rw [Category.assoc, π_chain,
      Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]) _ _]
  exact liftCycles_singularHomologyδ R (pair Q) p _ _ (chain_formula Q R p rfl c c' hc)

/-- **The boundary formula II(3.6) on absolute classes**: for `a ∈ Hₚ(Y)` with image `[a]` in
`Hₚ(Y, Q)`, the connecting morphism of `(I, ∂I) × (Y, Q)` sends `σ_z [a]` to `i₁ a - i₀ a` in
`Hₚ(∂I × Y ∪ I × Q)`. -/
theorem singularHomologyπ_suspension_δ (p : ℕ) :
    (TopPair.ofSubset Q).singularHomologyπ R p ≫ suspension Q R p ≫
        (pair Q).singularHomologyδ R (p + 1) p =
      HomologicalComplex.homologyMap (topChain Q R) p -
        HomologicalComplex.homologyMap (botChain Q R) p := by
  let K := (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).right.chainComplex R
  rw [← cancel_epi (K.homologyπ p)]
  have hc : (0 : K.cycles p ⟶ _) ≫
      (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).hom R).f
        ((ComplexShape.down ℕ).next p) = K.iCycles p ≫ K.d p _ := by
    rw [zero_comp, K.iCycles_d]
  have h1 : K.homologyπ p ≫ (TopPair.ofSubset Q).singularHomologyπ R p =
      ((TopPair.ofSubset Q).singularChainComplex R).liftCycles
        (K.iCycles p ≫ ((TopPair.ofSubset Q).singularChainComplexπ R).f p) _ rfl
        (pair_cycle' R _ p _ _ hc) ≫ ((TopPair.ofSubset Q).singularChainComplex R).homologyπ p := by
    rw [liftCycles_iCycles_comp]
    exact HomologicalComplex.homologyπ_naturality _ p
  rw [reassoc_of% h1, liftCycles_suspension_δ Q R p rfl _ 0 hc]
  rw [liftCycles_congr _ (x' := K.iCycles p ≫ (topChain Q R).f p +
      -(K.iCycles p ≫ (botChain Q R).f p)) (by rw [zero_comp, add_zero, sub_eq_add_neg]) _ _]
  rw [liftCycles_add_homologyπ _ _ _ _ (by
      rw [Category.assoc, HomologicalComplex.Hom.comm, K.iCycles_d_assoc, zero_comp]) (by
      rw [Preadditive.neg_comp, Category.assoc, HomologicalComplex.Hom.comm, K.iCycles_d_assoc,
        zero_comp, neg_zero]),
    liftCycles_neg_homologyπ _ _ _ (by
      rw [Category.assoc, HomologicalComplex.Hom.comm, K.iCycles_d_assoc, zero_comp]),
    liftCycles_iCycles_comp, liftCycles_iCycles_comp, Preadditive.comp_sub,
    ← HomologicalComplex.homologyπ_naturality, ← HomologicalComplex.homologyπ_naturality,
    sub_eq_add_neg]


/-- A commutative triangle of homotopies in `TopCat` gives one of the homotopies of singular
simplicial sets. -/
theorem _root_.TopCat.Homotopy.toSSet_h_comp {X Y Z : TopCat.{w}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) {f' g' : X ⟶ Z} (H' : TopCat.Homotopy f' g') (v : Y ⟶ Z)
    (h : H.h ≫ v = H'.h) : H.toSSet.h ≫ TopCat.toSSet.map v = H'.toSSet.h := by
  simp only [TopCat.Homotopy.toSSet, Category.assoc, ← Functor.map_comp, h]

/-- The subspace `0 × Y ∪ I × Q` of `I × Y`. -/
def bottomBase : Set (I × Y) := {p | p.1 = 0 ∨ p.2 ∈ Q}

theorem bottomBase_subset : bottomBase Q ⊆ base Q := fun _ hp ↦ by
  rcases hp with h | h
  exacts [Or.inl h, Or.inr (Or.inr h)]

/-- The triple `(I × Y, ∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`. -/
abbrev triple : TauCeti.TopTriple.{w} :=
  TauCeti.TopTriple.ofSubset (X := TopCat.of (I × Y)) (bottomBase_subset Q)

/-- The top end as a map of pairs `(Y, Q) ⟶ (∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`. -/
def topInner : TopPair.ofSubset Q ⟶ TauCeti.TopTriple.innerPair.obj (triple Q) :=
  TopPair.ofHom (topBase Q) (TopCat.ofHom ⟨fun q ↦ ⟨(1, q.1), Or.inr q.2⟩, by fun_prop⟩) rfl

/-- The bottom end with values in `0 × Y ∪ I × Q`. -/
def botBottom : Y ⟶ (TauCeti.TopTriple.innerPair.obj (triple Q)).snd :=
  TopCat.ofHom ⟨fun y ↦ ⟨(0, y), Or.inl rfl⟩, by fun_prop⟩

/-- The homotopy `(t, q) ↦ (t, q)` with values in `0 × Y ∪ I × Q`. -/
def bottomHomotopy : TopCat.Homotopy (X := TopCat.of Q)
    (TopCat.ofHom ⟨fun q ↦ (⟨(0, q.1), Or.inl rfl⟩ : bottomBase Q), by fun_prop⟩)
    (TopCat.ofHom ⟨fun q ↦ (⟨(1, q.1), Or.inr q.2⟩ : bottomBase Q), by fun_prop⟩) where
  toFun p := ⟨(p.1, p.2.1), Or.inr p.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem botChain_π_inner :
    botChain Q R ≫ (TauCeti.TopTriple.innerPair.obj (triple Q)).singularChainComplexπ R = 0 := by
  have h : botChain Q R = SSet.chainComplexMap (TopCat.toSSet.map (botBottom Q)) R ≫
      SSet.chainComplexMap
        (TopCat.toSSet.map (TauCeti.TopTriple.innerPair.obj (triple Q)).map) R := by
    erw [← Functor.map_comp, ← Functor.map_comp]; rfl
  erw [h, Category.assoc, TopPair.chainComplexMap_comp_singularChainComplexπ, comp_zero]

theorem prismBase_π_inner (i j : ℕ) :
    (prismBase Q R).hom i j ≫
      ((TauCeti.TopTriple.innerPair.obj (triple Q)).singularChainComplexπ R).f j = 0 := by
  have h := SSet.Homotopy.chainComplexMap_hom_comm (u := 𝟙 _)
    (v := (TopPair.toSSetPair.obj (TauCeti.TopTriple.innerPair.obj (triple Q))).hom)
    (bottomHomotopy Q).toSSet (pairHomotopy Q).toSSetPair.left (by
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp, TopPair.Homotopy.toSSetPair_left,
        TopPair.toSSetPair_obj_hom]
      exact ((TopCat.Homotopy.toSSet_h_comp _ _ _ rfl)).symm) R i j
  rw [show SSet.chainComplexMap (𝟙 _) R = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
    HomologicalComplex.id_f,
    Category.id_comp] at h
  erw [h, Category.assoc, SSetPair.chainComplex_condition_f, comp_zero]

/-- **The suspension and the triple** `(I × Y, ∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`: the connecting
morphism of the triple after `σ_z` is the map induced by the top end. -/
theorem suspension_triple_δ (p : ℕ) :
    suspension Q R p ≫ (triple Q).singularHomologyδ R (p + 1) p =
      TopPair.singularHomologyMap (topInner Q) R p := by
  refine singularHomology_hom_ext R (TopPair.ofSubset Q) p _ rfl fun B c c' hc ↦ ?_
  rw [TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (triple Q) R (p + 1) p]
  erw [liftCycles_suspension_δ_assoc Q R p rfl c c' hc]
  simp only [TopPair.singularHomologyMap, SSetPair.homologyMap, TopPair.singularHomologyπ,
    SSetPair.homologyπ, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  erw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have hnat := TopPair.singularChainComplexπ_pair_naturality (topInner Q) R
  have hx : (c ≫ (topChain Q R).f p - c ≫ (botChain Q R).f p +
      c' ≫ (prismBase Q R).hom ((ComplexShape.down ℕ).next p) p) ≫
        ((TauCeti.TopTriple.innerPair.obj (triple Q)).singularChainComplexπ R).f p =
      (c ≫ ((TopPair.ofSubset Q).singularChainComplexπ R).f p) ≫
        (SSetPair.chainComplexMap (TopPair.toSSetPair.map (topInner Q)) R).f p := by
    have hb : (botChain Q R).f p ≫
        ((TauCeti.TopTriple.innerPair.obj (triple Q)).singularChainComplexπ R).f p = 0 := by
      erw [← HomologicalComplex.comp_f, botChain_π_inner]; rfl
    have ht : (topChain Q R).f p ≫
        ((TauCeti.TopTriple.innerPair.obj (triple Q)).singularChainComplexπ R).f p =
        ((TopPair.ofSubset Q).singularChainComplexπ R).f p ≫
          (SSetPair.chainComplexMap (TopPair.toSSetPair.map (topInner Q)) R).f p := by
      erw [← HomologicalComplex.comp_f, hnat]; rfl
    erw [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, Category.assoc,
      Category.assoc, hb, prismBase_π_inner, ht, comp_zero, comp_zero, sub_zero, add_zero,
      Category.assoc]
  simp only [hx]


/-! ### The suspension is an isomorphism -/

/-- The relative homology of `(I × Y, 0 × Y ∪ I × Q)` vanishes: `(t, y) ↦ ((1 - s) t, y)` deforms
`I × Y` into `0 × Y` and keeps `0 × Y ∪ I × Q` inside. -/
theorem isZero_singularHomology_bottom (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (I × Y)) (bottomBase Q)).singularHomology R n) := by
  let ρ : TopCat.of (I × Y) ⟶ TopCat.of (I × Y) := TopCat.ofHom ⟨fun p ↦ (0, p.2), by fun_prop⟩
  let F : (TopCat.Hom.hom (𝟙 (TopCat.of (I × Y)))).Homotopy ρ.hom :=
    { toFun := fun q ↦ (σ q.1 * q.2.1, q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ by simp
      map_one_left := fun p ↦ by simp [ρ] }
  refine TopPair.isZero_singularHomology_ofSubset_of_homotopy F (fun τ p hp ↦ ?_)
    (fun _ ↦ Or.inl rfl) R n
  rcases hp with h | h
  · exact Or.inl (show σ τ * p.1 = 0 by rw [h, mul_zero])
  · exact Or.inr h

/-- The pair `(I × Y, 0 × Y ∪ I × Q)` as a subset pair is the total pair of `triple Q`. -/
def bottomToTotal : TopPair.ofSubset (X := TopCat.of (I × Y)) (bottomBase Q) ⟶
    TauCeti.TopTriple.totalPair.obj (triple Q) :=
  TopPair.ofHom (𝟙 _) (𝟙 _) rfl

instance : IsIso (bottomToTotal Q) :=
  have : IsIso (TopPair.Hom.fst (bottomToTotal Q)) :=
    inferInstanceAs (IsIso (𝟙 (TopCat.of (I × Y))))
  TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun x ↦ ⟨x, rfl⟩

theorem isZero_singularHomology_totalPair (n : ℕ) :
    IsZero ((TauCeti.TopTriple.totalPair.obj (triple Q)).singularHomology R n) :=
  (isZero_singularHomology_bottom Q R n).of_iso
    (asIso (TopPair.singularHomologyMap (bottomToTotal Q) R n)).symm

instance isIso_triple_δ (p : ℕ) : IsIso ((triple Q).singularHomologyδ R (p + 1) p) :=
  (triple Q).isIso_singularHomologyδ_of_isZero R (p + 1) p
    (isZero_singularHomology_totalPair Q R (p + 1)) (isZero_singularHomology_totalPair Q R p)

/-- The slab `1 × Y ∪ [1/2, 1] × Q`. -/
def slab : Set (I × Y) := {p | p.1 = 1 ∨ ((1 / 2 : ℝ) ≤ p.1 ∧ p.2 ∈ Q)}

/-- The subspace `[1/2, 1] × Q` of the slab. -/
def slabBase : Set (I × Y) := {p | (1 / 2 : ℝ) ≤ p.1 ∧ p.2 ∈ Q}

theorem slabBase_subset : slabBase Q ⊆ slab Q := fun _ hp ↦ Or.inr hp

theorem slab_subset : slab Q ⊆ base Q := by
  rintro p (h | ⟨-, h⟩)
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- The pair `(1 × Y ∪ [1/2, 1] × Q, [1/2, 1] × Q)`. -/
abbrev slabPair : TopPair.{w} := TopPair.ofInclusion (X := TopCat.of (I × Y)) (slabBase_subset Q)

/-- The top end `(Y, Q) ⟶ (1 × Y ∪ [1/2, 1] × Q, [1/2, 1] × Q)`. -/
def topSlab : TopPair.ofSubset Q ⟶ slabPair Q :=
  TopPair.ofHom (TopCat.ofHom ⟨fun y ↦ ⟨(1, y), Or.inl rfl⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q ↦ ⟨(1, q.1), ⟨by norm_num, q.2⟩⟩, by fun_prop⟩) rfl

/-- The projection `(1 × Y ∪ [1/2, 1] × Q, [1/2, 1] × Q) ⟶ (Y, Q)`. -/
def projSlab : slabPair Q ⟶ TopPair.ofSubset Q :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p ↦ p.1.2, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨p.1.2, p.2.2⟩, by fun_prop⟩) rfl

theorem topSlab_projSlab : topSlab Q ≫ projSlab Q = 𝟙 _ := by
  ext : 2 <;> rfl

/-- `max t (1 - s)`, a homotopy in `I` from the constant `1` to the identity. -/
def raise (s t : I) : I :=
  ⟨max (t : ℝ) (1 - s), le_max_of_le_left t.2.1, max_le t.2.2 (by linarith [s.2.1])⟩

theorem continuous_raise : Continuous fun p : I × I ↦ raise p.1 p.2 :=
  ((continuous_subtype_val.comp continuous_snd).max
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).subtype_mk _

theorem raise_zero (t : I) : raise 0 t = 1 :=
  Subtype.ext (by simp [raise, max_eq_right t.2.2])

theorem raise_one (t : I) : raise 1 t = t :=
  Subtype.ext (by simp [raise, max_eq_left t.2.1])

theorem mem_slab_raise (s : I) {p : I × Y} (hp : p ∈ slab Q) : (raise s p.1, p.2) ∈ slab Q := by
  rcases hp with h | ⟨h1, h2⟩
  · refine Or.inl (Subtype.ext ?_)
    simp only [raise, h, Set.Icc.coe_one]
    exact max_eq_left (by linarith [s.2.1])
  · exact Or.inr ⟨le_max_of_le_left h1, h2⟩

/-- The deformation `(t, y) ↦ (max t (1 - s), y)` of the slab onto its top. -/
def slabHomotopy : TopPair.Homotopy (projSlab Q ≫ topSlab Q) (𝟙 _) where
  fst :=
    { toFun q := ⟨(raise q.1 q.2.1.1, q.2.1.2), mem_slab_raise Q q.1 q.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_raise.comp (continuous_fst.prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      map_zero_left x := Subtype.ext (Prod.ext (raise_zero _) rfl)
      map_one_left x := Subtype.ext (Prod.ext (raise_one _) rfl) }
  snd :=
    { toFun q := ⟨(raise q.1 q.2.1.1, q.2.1.2), le_max_of_le_left q.2.2.1, q.2.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_raise.comp (continuous_fst.prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      map_zero_left x := Subtype.ext (Prod.ext (raise_zero _) rfl)
      map_one_left x := Subtype.ext (Prod.ext (raise_one _) rfl) }
  w := rfl

theorem isIso_topSlab (p : ℕ) : IsIso (TopPair.singularHomologyMap (topSlab Q) R p) :=
  TopPair.isIso_singularHomologyMap _ (projSlab Q)
    (by rw [topSlab_projSlab]; exact TopPair.Homotopy.refl _) (slabHomotopy Q) R p

/-- The inclusion `(1 × Y ∪ [1/2, 1] × Q, [1/2, 1] × Q) ⟶ (∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`. -/
def slabIncl : slabPair Q ⟶ TauCeti.TopTriple.innerPair.obj (triple Q) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p ↦ ⟨p.1, slab_subset Q p.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨p.1, Or.inr p.2.2⟩, by fun_prop⟩) rfl

/-- **Excision of `[0, 1/2) × Y`.** -/
theorem isIso_slabIncl (p : ℕ) : IsIso (TopPair.singularHomologyMap (slabIncl Q) R p) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover R (slabIncl Q) ?_ ?_
    (fun b : Bool ↦ {w : (TauCeti.TopTriple.innerPair.obj (triple Q)).fst |
      bif b then (1 / 2 : ℝ) < (w.1.1 : ℝ) else (w.1.1 : ℝ) < 1}) ?_ ?_ ?_ p
  · exact Topology.IsEmbedding.inclusion (slab_subset Q)
  · rintro x ⟨b, hb⟩
    have hx : (x.1 : I × Y) ∈ bottomBase Q := by
      have := congrArg Subtype.val hb
      exact this ▸ b.2
    refine ⟨⟨x.1, ?_⟩, rfl⟩
    rcases x.2 with h | h
    · rcases hx with h' | h'
      · exact absurd (h.symm.trans h') one_ne_zero
      · exact ⟨by rw [h]; norm_num, h'⟩
    · exact h
  · intro b
    have hc : Continuous fun w : (TauCeti.TopTriple.innerPair.obj (triple Q)).fst ↦
        ((w.1.1 : I) : ℝ) := by fun_prop
    cases b
    · exact isOpen_lt hc continuous_const
    · exact isOpen_lt continuous_const hc
  · refine Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ?_
    by_cases h : ((w.1.1 : I) : ℝ) < 1
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      change (1 / 2 : ℝ) < _
      linarith
  · intro b
    cases b
    · refine Or.inl fun w (hw : ((w.1.1 : I) : ℝ) < 1) ↦ ?_
      have hw' : (w.1 : I × Y) ∈ bottomBase Q := by
        rcases w.2 with h | h | h
        · exact Or.inl h
        · exact absurd (by rw [h]; rfl : ((w.1.1 : I) : ℝ) = 1) hw.ne
        · exact Or.inr h
      exact ⟨⟨w.1, hw'⟩, rfl⟩
    · refine Or.inr fun w (hw : (1 / 2 : ℝ) < ((w.1.1 : I) : ℝ)) ↦ ?_
      have hw' : (w.1 : I × Y) ∈ slab Q := by
        rcases w.2 with h | h | h
        · exact absurd (by rw [h]; rfl : ((w.1.1 : I) : ℝ) = 0) (by linarith)
        · exact Or.inl h
        · exact Or.inr ⟨hw.le, h⟩
      exact ⟨⟨w.1, hw'⟩, rfl⟩

theorem topSlab_slabIncl : topSlab Q ≫ slabIncl Q = topInner Q := rfl

/-- The top end induces isomorphisms `Hₚ(Y, Q) ≅ Hₚ(∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`. -/
instance isIso_topInner (p : ℕ) : IsIso (TopPair.singularHomologyMap (topInner Q) R p) := by
  rw [← topSlab_slabIncl, TopPair.singularHomologyMap_comp]
  have := isIso_topSlab Q R p
  have := isIso_slabIncl Q R p
  infer_instance

/-- **The suspension of pairs is an isomorphism**, for every pair `(Y, Q)`:
`σ_z : Hₚ(Y, Q) ≅ Hₚ₊₁((I, ∂I) × (Y, Q))`. -/
instance isIso_suspension (p : ℕ) : IsIso (suspension Q R p) := by
  have hδ : IsIso ((triple Q).singularHomologyδ R (p + 1) p rfl) := isIso_triple_δ Q R p
  have hi := isIso_topInner Q R p
  have h : suspension Q R p ≫ (triple Q).singularHomologyδ R (p + 1) p rfl =
      TopPair.singularHomologyMap (topInner Q) R p := suspension_triple_δ Q R p
  have : IsIso (suspension Q R p ≫ (triple Q).singularHomologyδ R (p + 1) p rfl) := by
    rw [h]; exact hi
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (suspension Q R p) _ hδ this


/-! ### Naturality -/

open scoped Simplicial in
/-- A commutative square of homotopies in `TopCat` gives one of the homotopies of singular
simplicial sets. -/
theorem _root_.TopCat.Homotopy.toSSet_h_square {X X' Y' Z : TopCat.{w}} {f g : X ⟶ Z}
    (H : TopCat.Homotopy f g) {f' g' : X' ⟶ Y'} (H' : TopCat.Homotopy f' g') (u : X ⟶ X')
    (v : Z ⟶ Y') (h : ∀ (t : I) (x : X), H' (t, u x) = v (H (t, x))) :
    TopCat.toSSet.map u ▷ Δ[1] ≫ H'.toSSet.h = H.toSSet.h ≫ TopCat.toSSet.map v := by
  have h' : u ▷ TopCat.I ≫ H'.h = H.h ≫ v := by
    ext ⟨x, t⟩
    exact h _ x
  simp only [TopCat.Homotopy.toSSet, Category.assoc, ← whisker_exchange_assoc,
    ← Functor.map_comp, ← h']
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp]

variable {Q} {Y' : TopCat.{w}} {Q' : Set Y'}

/-- The map of pairs `(Y, Q) ⟶ (Y', Q')` induced by `g` (as `TopPair.ofSubsetMap`, with its
components given explicitly). -/
def subsetMap (g : Y ⟶ Y') (hg : Set.MapsTo g Q Q') : TopPair.ofSubset Q ⟶ TopPair.ofSubset Q' :=
  TopPair.ofHom g (TopCat.ofHom ⟨fun q ↦ ⟨g q.1, hg q.2⟩, by fun_prop⟩) rfl

/-- The map `id × g : (I, ∂I) × (Y, Q) ⟶ (I, ∂I) × (Y', Q')`. -/
def pairMap (g : Y ⟶ Y') (hg : Set.MapsTo g Q Q') : pair Q ⟶ pair Q' :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p ↦ (p.1, g p.2), by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.1.1, g p.1.2), by
      rcases p.2 with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hg h))]⟩, by fun_prop⟩) rfl

theorem chain_naturality (g : Y ⟶ Y') (hg : Set.MapsTo g Q Q') (p : ℕ) :
    (TopPair.singularChainComplexMap (subsetMap g hg) R).f p ≫ chain Q' R p =
      chain Q R p ≫ (TopPair.singularChainComplexMap (pairMap g hg) R).f (p + 1) := by
  rw [← cancel_epi (((TopPair.ofSubset Q).singularChainComplexπ R).f p)]
  have hsq := SSet.Homotopy.chainComplexMap_hom_comm
    (u := (TopPair.toSSetPair.map (subsetMap g hg)).right)
    (v := (TopPair.toSSetPair.map (pairMap g hg)).right)
    (pairHomotopy Q).toSSetPair.right (pairHomotopy Q').toSSetPair.right (by
      have e1 : (pairHomotopy Q).toSSetPair.right.h = (pairHomotopy Q).fst.toSSet.h := by
        have := TopPair.Homotopy.toSSetPair_right (pairHomotopy Q)
        exact congrArg (fun H ↦ H.h) this
      have e2 : (pairHomotopy Q').toSSetPair.right.h = (pairHomotopy Q').fst.toSSet.h := by
        have := TopPair.Homotopy.toSSetPair_right (pairHomotopy Q')
        exact congrArg (fun H ↦ H.h) this
      rw [e1, e2]
      exact TopCat.Homotopy.toSSet_h_square _ _ _ _ fun _ _ ↦ rfl) R p (p + 1)
  rw [← Category.assoc, ← π_naturality, Category.assoc, π_chain, ← Category.assoc, π_chain]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
  rw [← π_naturality, reassoc_of% hsq]

/-- **Naturality of the suspension** in maps of pairs `g : (Y, Q) ⟶ (Y', Q')`. -/
theorem suspension_naturality (g : Y ⟶ Y') (hg : Set.MapsTo g Q Q') (p : ℕ) :
    TopPair.singularHomologyMap (subsetMap g hg) R p ≫ suspension Q' R p =
      suspension Q R p ≫ TopPair.singularHomologyMap (pairMap g hg) R (p + 1) :=
  ChainComplexShift.homologyMap_naturality _ _ _ _ _ _ _ _ (chain_naturality R g hg) p


/-! ### The suspension and the connecting morphism of a triple -/

section Triple

variable {S : Set Y} (hSQ : S ⊆ Q)

include hSQ in
theorem base_mono : base S ⊆ base Q := by
  rintro p (h | h | h)
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hSQ h))]

/-- The triple `(Y, Q, S)`. -/
abbrev innerTriple : TauCeti.TopTriple.{w} := TauCeti.TopTriple.ofSubset (X := Y) hSQ

/-- The triple `(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)`. -/
abbrev outerTriple : TauCeti.TopTriple.{w} :=
  TauCeti.TopTriple.ofSubset (X := TopCat.of (I × Y)) (base_mono hSQ)

/-- `S` as a subset of `Q`. -/
def subQ (Q S : Set Y) : Set (TopCat.of Q) := Subtype.val ⁻¹' S

/-- The pair `(Q, S)` of the triple `(Y, Q, S)` as a pair of a subset of `Q`. -/
def innerIso : TauCeti.TopTriple.innerPair.obj (innerTriple hSQ) ⟶ TopPair.ofSubset (subQ Q S) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun s ↦ ⟨⟨s.1, hSQ s.2⟩, s.2⟩, by fun_prop⟩) rfl

/-- The inclusion `(I, ∂I) × (Q, S) ⟶ (∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)`. -/
def innerIncl : pair (subQ Q S) ⟶ TauCeti.TopTriple.innerPair.obj (outerTriple hSQ) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p ↦ ⟨(p.1, p.2.1), Or.inr (Or.inr p.2.2)⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.1.1, p.1.2.1), by
      rcases p.2 with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]⟩, by fun_prop⟩) rfl

theorem topChain_π_outer :
    topChain Q R ≫ (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplexπ R =
      0 := by
  let t : Y ⟶ (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).snd :=
    TopCat.ofHom ⟨fun y ↦ ⟨(1, y), Or.inr (Or.inl rfl)⟩, by fun_prop⟩
  have h : topChain Q R = SSet.chainComplexMap (TopCat.toSSet.map t) R ≫
      SSet.chainComplexMap
        (TopCat.toSSet.map (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).map) R := by
    erw [← Functor.map_comp, ← Functor.map_comp]; rfl
  erw [h, Category.assoc, TopPair.chainComplexMap_comp_singularChainComplexπ, comp_zero]

theorem botChain_π_outer :
    botChain Q R ≫ (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplexπ R =
      0 := by
  let t : Y ⟶ (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).snd :=
    TopCat.ofHom ⟨fun y ↦ ⟨(0, y), Or.inl rfl⟩, by fun_prop⟩
  have h : botChain Q R = SSet.chainComplexMap (TopCat.toSSet.map t) R ≫
      SSet.chainComplexMap
        (TopCat.toSSet.map (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).map) R := by
    erw [← Functor.map_comp, ← Functor.map_comp]; rfl
  erw [h, Category.assoc, TopPair.chainComplexMap_comp_singularChainComplexπ, comp_zero]

/-- The prism operator of `Q` with values in `∂I × Y ∪ I × Q` is that of the pair `(Q, S)`
followed by the inclusion. -/
theorem prismBase_eq (i j : ℕ) :
    (prismBase Q R).hom i j =
      (SSet.chainComplexMap (TopPair.toSSetPair.map (innerIso hSQ)).right R).f i ≫
        (prism (subQ Q S) R).hom i j ≫
          (SSet.chainComplexMap (TopPair.toSSetPair.map (innerIncl hSQ)).right R).f j := by
  have h := SSet.Homotopy.chainComplexMap_hom_comm
    (u := TopCat.toSSet.map (𝟙 (TopCat.of Q)))
    (v := (TopPair.toSSetPair.map (innerIncl hSQ)).right)
    (pairHomotopy (subQ Q S)).toSSetPair.right (pairHomotopy Q).toSSetPair.left (by
      have e1 : (pairHomotopy Q).toSSetPair.left.h = (pairHomotopy Q).snd.toSSet.h := by
        have := TopPair.Homotopy.toSSetPair_left (pairHomotopy Q)
        exact congrArg (fun H ↦ H.h) this
      have e2 : (pairHomotopy (subQ Q S)).toSSetPair.right.h =
          (pairHomotopy (subQ Q S)).fst.toSSet.h := by
        have := TopPair.Homotopy.toSSetPair_right (pairHomotopy (subQ Q S))
        exact congrArg (fun H ↦ H.h) this
      rw [e1, e2]
      exact TopCat.Homotopy.toSSet_h_square _ _ _ _ fun _ _ ↦ rfl) R i j
  rw [CategoryTheory.Functor.map_id,
    show SSet.chainComplexMap (𝟙 _) R = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
    HomologicalComplex.id_f, Category.id_comp] at h
  have hu : SSet.chainComplexMap (TopPair.toSSetPair.map (innerIso hSQ)).right R = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hu, HomologicalComplex.id_f]
  erw [Category.id_comp]
  exact h


@[reassoc]
theorem liftCycles_π_outerInner {B : A} {n j : ℕ} (hj : (ComplexShape.down ℕ).next n = j)
    (x : B ⟶ ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).X n)
    (hx : x ≫ ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).d n j = 0) :
    ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).liftCycles x j hj hx ≫
      ((TopPair.toSSetPair.obj (pair Q)).left.chainComplex R).homologyπ n ≫
        (TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularHomologyπ R n =
    ((TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplex R).liftCycles
      (x ≫ ((TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplexπ R).f n) j hj
        (by erw [Category.assoc, HomologicalComplex.Hom.comm, reassoc_of% hx, zero_comp]) ≫
      ((TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplex R).homologyπ n :=
  liftCycles_homologyπ_homologyMap
    ((TauCeti.TopTriple.innerPair.obj (outerTriple hSQ)).singularChainComplexπ R) hj x hx

@[reassoc]
theorem liftCycles_π_innerTriple {B : A} {n j : ℕ} (hj : (ComplexShape.down ℕ).next n = j)
    (x : B ⟶ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).X n)
    (hx : x ≫ ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).d n j = 0) :
    ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).liftCycles x j hj hx ≫
      ((TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R).homologyπ n ≫
        (TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularHomologyπ R n =
    ((TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularChainComplex R).liftCycles
      (x ≫ ((TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularChainComplexπ R).f n) j hj
        (by erw [Category.assoc, HomologicalComplex.Hom.comm, reassoc_of% hx, zero_comp]) ≫
      ((TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularChainComplex R).homologyπ n :=
  liftCycles_homologyπ_homologyMap
    ((TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularChainComplexπ R) hj x hx

/-- **The suspension and the boundary of triples** (T. tom Dieck, *Transformation Groups*, II(3.7),
(3.8)): for `S ⊆ Q ⊆ Y`, the connecting morphism of the triple
`(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)` after `σ_z` is minus `σ_z` of `(Q, S)` after the
connecting morphism of `(Y, Q, S)`. -/
theorem suspension_comp_outerTriple_δ (p : ℕ) :
    suspension Q R (p + 1) ≫ (outerTriple hSQ).singularHomologyδ R (p + 2) (p + 1) rfl =
      -((innerTriple hSQ).singularHomologyδ R (p + 1) p rfl ≫
        TopPair.singularHomologyMap (innerIso hSQ) R p ≫ suspension (subQ Q S) R p ≫
          TopPair.singularHomologyMap (innerIncl hSQ) R (p + 1)) := by
  refine singularHomology_hom_ext R (TopPair.ofSubset Q) (p + 1) p (ChainComplex.next_nat_succ p)
    fun B c c' hc ↦ ?_
  erw [Preadditive.comp_neg, Preadditive.comp_neg,
    TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (outerTriple hSQ) R (p + 2)
      (p + 1),
    TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (innerTriple hSQ) R (p + 1) p]
  erw [liftCycles_suspension_δ_assoc Q R (p + 1) (ChainComplex.next_nat_succ p) c c' hc]
  erw [liftCycles_π_outerInner]
  erw [Category.assoc ((TauCeti.TopTriple.outerPair.obj (innerTriple hSQ)).singularHomologyδ R
    (p + 1) p rfl)]
  erw [liftCycles_singularHomologyδ_assoc R (TopPair.ofSubset Q) p c c' hc]
  erw [liftCycles_homologyπ_homologyMap_assoc
    (K := (TopPair.toSSetPair.obj (TopPair.ofSubset Q)).left.chainComplex R)
    ((TauCeti.TopTriple.innerPair.obj (innerTriple hSQ)).singularChainComplexπ R)]
  erw [liftCycles_homologyπ_homologyMap_assoc]
  rw [suspension]
  erw [ChainComplexShift.liftCycles_homologyπ_homologyMap_assoc]
  erw [liftCycles_homologyπ_homologyMap]
  rw [← liftCycles_neg_homologyπ]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ _), HomologicalComplex.liftCycles_i,
    HomologicalComplex.liftCycles_i]
  exact aux_eq₁ _ _ _ _ _ _ _ _ _ _
    (HomologicalComplex.congr_hom (topChain_π_outer R hSQ) (p + 1))
    (HomologicalComplex.congr_hom (botChain_π_outer R hSQ) (p + 1))
    (aux_eq₂ _ _ _ _ _ _ _ _ _ _ _ (π_naturality R _ (innerIso hSQ) p) (π_chain (subQ Q S) R p)
      (π_naturality R _ (innerIncl hSQ) (p + 1)) (prismBase_eq R hSQ p (p + 1)))
end Triple

end RelativeSuspension

end TopComb
