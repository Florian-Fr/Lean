module

public import TopComb.Mackey.Green
public import TopComb.Mackey.BurnsideGreen
public import TopComb.BurnsideRing.OverQuotient

/-!
# Chapter IV, Section 8: induction categories, pairings and Green functors (finite groups)

T. tom Dieck, *Transformation Groups*, IV (8.9), p. 275, for a finite group `G`. Mackey functors
are those of II (9.2), (9.3) on the category of finite `G`-sets (`TopComb.MackeyFunctor G` on
`Action FintypeCat G`); the book's functors on the induction category `Ω(G)` restrict to these
for finite `G` (pp. 277–278). A pairing is `TopComb.MackeyPairing`, a Green functor
`TopComb.GreenFunctor` and a module over a Green functor `TopComb.GreenModule` (p. 275).

The induction category `Ω(G)` is `TopComb.BurnsideCat G`: its objects are all finite `G`-sets
(the full subcategory on the `G/H` is the book's category) and its morphisms `S → T` are the
elements of `A(G; S × T)` (`TopComb.BurnsideOver`), the Burnside group of finite `G`-sets over
`S × T`, which is the book's `U(G; S × T)` for finite `G`. Mackey functors on finite `G`-sets are
the additive functors on `Ω(G)` (pp. 277–278): `TopComb.MackeyFunctor.toBurnside` and
`TopComb.BurnsideCat.toMackey`.
-/

@[expose] public section

open CategoryTheory TopComb

namespace TomDieck

universe u v w

variable {G : Type u} [Group G]

/-- **IV(8.9)** (p. 275): a pairing `M × N → L` of Mackey functors consists of bilinear maps
`M(S) × N(S) → L(S)`, `(x, y) ↦ x · y`, such that for every `G`-map `f : S → T`:
`f^*(x · y) = f^*x · f^*y`, `x · f_*y = f_*(f^*x · y)` and `(f_*x) · y = f_*(x · f^*y)`. -/
theorem definition_IV_8_9 {M N L : MackeyFunctor.{u, v, w} G} (P : MackeyPairing M N L)
    {S T : Action FintypeCat.{w} G} (f : S ⟶ T) :
    (∀ x y, L.pull f (P.mul T x y) = P.mul S (M.pull f x) (N.pull f y)) ∧
    (∀ x y, P.mul T x (N.push f y) = L.push f (P.mul S (M.pull f x) y)) ∧
    ∀ x y, P.mul T (M.push f x) y = L.push f (P.mul S x (N.pull f y)) :=
  ⟨P.pull_mul f, P.mul_push f, P.push_mul f⟩

section Burnside

open BurnsideOver BurnsideCat MackeyFunctor MulAction
attribute [local instance] FintypeCat.fintype

variable {G : Type u} [Group G] [Finite G]

/-- **IV(8.1)** (p. 271): composition in `Ω(G)` is bilinear. -/
theorem display_IV_8_1 {S T U : BurnsideCat.{u, w} G} (f f' : S ⟶ T) (g g' : T ⟶ U) :
    (f + f') ≫ g = f ≫ g + f' ≫ g ∧ f ≫ (g + g') = f ≫ g + f ≫ g' :=
  ⟨Preadditive.add_comp _ _ _ _ _ _, Preadditive.comp_add _ _ _ _ _ _⟩

/-- **IV(8.2)** (p. 271): the composite of the spans `S ←α A →β T` and `T ←β' B →γ U` is the
span `S ← A ×_T B → U` given by the pullback of `β` and `β'`. -/
theorem display_IV_8_2 {S T U : Action FintypeCat.{w} G} {A B : Type*} [MulAction G A]
    [MulAction G B] [Finite A] [Finite B] (α : A →[G] S.V) (β : A →[G] T.V) (β' : B →[G] T.V)
    (γ : B →[G] U.V) :
    spanComp (classOver A (pairHom α β)) (classOver B (pairHom β' γ)) =
      classOver (FibProd β β') (pairHom (α.comp (FibProd.fstHom β β'))
        (γ.comp (FibProd.sndHom β β'))) :=
  spanComp_classOver α β β' γ

/-- **IV(8.3)** (p. 272): the composition of `Ω(G)` is
`a ∘ b = pr₁₃_*(pr₁₂^* a · pr₂₃^* b)`, built from pullbacks, the product and the push-forward
along the projection. -/
theorem display_IV_8_3 {S T U : BurnsideCat.{u, w} G} (a : S ⟶ T) (b : T ⟶ U) :
    a ≫ b = BurnsideOver.push (pr₁₃ (G := G) (S := S.obj.V) (T := T.obj.V) (U := U.obj.V))
      (BurnsideOver.pull (pr₁₂ (G := G) (S := S.obj.V) (T := T.obj.V) (U := U.obj.V)) a *
        BurnsideOver.pull (pr₂₃ (G := G) (S := S.obj.V) (T := T.obj.V) (U := U.obj.V)) b) :=
  rfl

/-- **IV(8.4) Proposition** (p. 273): `A(G; S × T)` is the free abelian group on the
isomorphism classes of transitive spans `S ← G/L → T`. The basis element of the conjugacy class
`o` of pairs `(L, (s, t))`, `(s, t)` fixed by `L`, is the class of `G/L → S × T`,
`gL ↦ (g s, g t)`; two pairs give the same basis element exactly when they are conjugate; and
isomorphic spans have the same class. -/
theorem proposition_IV_8_4 (S T : Action FintypeCat.{w} G) :
    (∀ o : OverType G (S.V × T.V), (BurnsideOver.basis : Module.Basis (OverType G (S.V × T.V)) ℤ
      (BurnsideOver G (S.V × T.V))) o = classOver (G ⧸ o.out.sub) o.out.quotMap) ∧
    (∀ p p' : OverPoint G (S.V × T.V),
      (Quotient.mk _ p : OverType G (S.V × T.V)) = Quotient.mk _ p' ↔ ∃ g : G, g • p' = p) ∧
    ∀ {Y Y' : Type w} [MulAction G Y] [MulAction G Y'] [Finite Y] [Finite Y']
      (e : GSetEquiv G Y Y') (f : Y →[G] S.V × T.V) (f' : Y' →[G] S.V × T.V),
      (∀ y, f' (e y) = f y) → classOver Y' f' = classOver Y f :=
  ⟨fun o => by
    rw [basis_apply, classOver_quotMap]
    exact congrArg basisElt (Quotient.out_eq o).symm,
   fun _ _ => Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff),
   fun e _ _ h => classOver_congr e h⟩

/-- **IV(8.5)** (p. 273): the transfer morphisms `α^! : S → Y`, the spans `S ←α Y = Y`, form a
contravariant functor from finite `G`-sets to `Ω(G)` (`BurnsideCat.transferFunctor`). -/
theorem display_IV_8_5 {S T U : Action FintypeCat.{u} G} (f : S ⟶ T) (g : T ⟶ U) :
    transfer (f ≫ g) = transfer g ≫ transfer f ∧
      transfer (𝟙 S) = 𝟙 (⟨S⟩ : BurnsideCat.{u, u} G) :=
  ⟨transfer_comp f g, transfer_id⟩

/-- **IV(8.6)** (p. 273): the ordinary morphisms `β : Y → T`, the spans `Y = Y →β T`, form a
covariant functor from finite `G`-sets to `Ω(G)` (`BurnsideCat.ordinaryFunctor`), and every span
`S ←α Y →β T` is the composite `α^! ≫ β`. -/
theorem display_IV_8_6 {S T U Y : Action FintypeCat.{u} G} (f : S ⟶ T) (g : T ⟶ U) (α : Y ⟶ S)
    (β : Y ⟶ T) :
    ordinary (f ≫ g) = ordinary f ≫ ordinary g ∧
      ordinary (𝟙 S) = 𝟙 (⟨S⟩ : BurnsideCat.{u, u} G) ∧
      (classOver Y.V (pairHom (toHom α) (toHom β)) : (⟨S⟩ : BurnsideCat.{u, u} G) ⟶ ⟨T⟩) =
        transfer α ≫ ordinary β :=
  ⟨ordinary_comp f g, ordinary_id, classOver_eq_transfer_comp_ordinary α β⟩

/-- **IV(8.7)** (p. 274): the transfer morphism `α^!` of `α : S → T` is the span of the ordinary
morphism `α` read backwards. -/
theorem display_IV_8_7 {S T : Action FintypeCat.{u} G} (α : S ⟶ T) :
    transfer α = dual (G := G) (ordinary α : BurnsideOver G (S.V × T.V)) :=
  transfer_eq_dual α

/-- **IV(8.8) Remark** (p. 274): the duality of `Ω(G)`: reading spans backwards is a functor
`Ω(G) → Ω(G)ᵒᵖ` (`BurnsideCat.dualFunctor`), the identity on objects and its own inverse. -/
theorem remark_IV_8_8 {S T U : BurnsideCat.{u, w} G} (a : S ⟶ T) (b : T ⟶ U) :
    dual (G := G) (a ≫ b) = spanComp (dual (G := G) b) (dual (G := G) a) ∧
      dual (G := G) (𝟙 S : S ⟶ S) = 𝟙 S ∧ dual (G := G) (dual (G := G) a) = a :=
  ⟨dual_spanComp a b, dual_spanId, dual_dual a⟩

/-- **IV(8.10) Proposition** (pp. 275–276): `S ↦ A(G; S) = U(G; S)` is a Green functor
(`TopComb.burnsideGreen G`): push-forward by composition and pullback satisfy the Mackey axiom,
and the product (the fibre product over `S`) satisfies the relations (8.9). -/
theorem proposition_IV_8_10 :
    (∀ {U S T V : Action FintypeCat.{u} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V},
      IsPullback F H h f → ∀ b : BurnsideOver G T.V,
        BurnsideOver.push (toHom F) (BurnsideOver.pull (toHom H) b) =
          BurnsideOver.pull (toHom h) (BurnsideOver.push (toHom f) b)) ∧
    ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T),
      (∀ x y : BurnsideOver G T.V, BurnsideOver.pull (toHom f) (x * y) =
        BurnsideOver.pull (toHom f) x * BurnsideOver.pull (toHom f) y) ∧
      (∀ (x : BurnsideOver G T.V) (y : BurnsideOver G S.V),
        x * BurnsideOver.push (toHom f) y =
          BurnsideOver.push (toHom f) (BurnsideOver.pull (toHom f) x * y)) ∧
      (∀ (x : BurnsideOver G S.V) (y : BurnsideOver G T.V),
        BurnsideOver.push (toHom f) x * y =
          BurnsideOver.push (toHom f) (x * BurnsideOver.pull (toHom f) y)) ∧
      BurnsideOver.pull (toHom f) 1 = 1 :=
  ⟨fun hpb b => DFunLike.congr_fun ((burnsideMackey G).mackey hpb) b,
   fun f => ⟨BurnsideOver.pull_mul (toHom f), BurnsideOver.mul_push (toHom f),
     BurnsideOver.push_mul (toHom f), BurnsideOver.pull_one (toHom f)⟩⟩

/-- **IV(8.10)**, the identification `U(G/H) = A(G; G/H) ≅ A(H)` (p. 276) for finite `G`:
`[f : Y → G/H] ↦ [f⁻¹(eH)]` (the fibre over the base point, an `H`-set) is a ring isomorphism
with inverse `[X] ↦ [G ×_H X → G/H]`; for a point `P`, `A(G; P) ≅ A(G)`, `[Y → P] ↦ [Y]`, and
under these isomorphisms the push-forward along `G/H → P` is the induction `A(H) → A(G)` and the
pullback is the restriction `A(G) → A(H)`. -/
theorem proposition_IV_8_10_iso (H : Subgroup G) (P : Type u) [MulAction G P] [Unique P] :
    (∀ (Y : Type u) [MulAction G Y] [Finite Y] (f : Y →[G] G ⧸ H),
      quotientEquiv H (classOver Y f) = BurnsideRing.classOf (Fibre H f)) ∧
    (∀ (X : Type u) [MulAction H X] [Finite X],
      (quotientEquiv H).symm (BurnsideRing.classOf X) = classOver (IndGSet H X) (projHom X)) ∧
    (∀ (Y : Type u) [MulAction G Y] [Finite Y] (f : Y →[G] P),
      pointEquiv P (classOver Y f) = BurnsideRing.classOf Y) ∧
    (∀ a : BurnsideOver G (G ⧸ H),
      pointEquiv P (push (toPoint P (G ⧸ H)) a) = BurnsideRing.ind H (quotientEquiv H a)) ∧
    ∀ b : BurnsideOver G P,
      quotientEquiv H (pull (toPoint P (G ⧸ H)) b) = BurnsideRing.res H.subtype (pointEquiv P b) :=
  ⟨fun Y _ _ f => quotientEquiv_classOver Y f, fun X _ _ => quotientEquiv_symm_classOf X,
    fun Y _ _ f => pointEquiv_classOver Y f, pointEquiv_push, quotientEquiv_pull⟩

/-- **IV(8.11) Proposition** (p. 277): `δ : A(G; S) → End_Ω(S)`,
`[f : X → S] ↦ [(f, f) : X → S × S]`, is a ring homomorphism. -/
theorem proposition_IV_8_11 (S : Action FintypeCat.{u} G) :
    (∀ a b : BurnsideOver G S.V, delta S (a * b) = delta S a ≫ delta S b) ∧
      delta S 1 = 𝟙 (⟨S⟩ : BurnsideCat.{u, u} G) ∧
      (∀ {Y : Type u} [MulAction G Y] [Finite Y] (φ : Y →[G] S.V),
        delta S (classOver Y φ) = classOver Y (pairHom φ φ)) :=
  ⟨delta_mul, delta_one, delta_classOver⟩

/-- **IV(8.12) Proposition** (p. 277): every Mackey functor `M` is a module over the universal
Green functor `S ↦ A(G; S)`, through `δ`: `[f : X → S] · m = f_* f^* m`. -/
theorem proposition_IV_8_12 (M : MackeyFunctor.{u, u, u} G) :
    ∃ A : GreenModule (burnsideGreen G) M, ∀ {S Y : Action FintypeCat.{u} G} (φ : Y ⟶ S)
      (m : M.obj S), A.act.mul S (classOver Y.V (toHom φ)) m = M.push φ (M.pull φ m) :=
  ⟨burnsideModule M, fun φ m => DFunLike.congr_fun (M.burnsideAct_classOver φ) m⟩

/-- **IV(8.13) Proposition** (p. 277): for a Green functor `U`, the maps
`h_S : A(G; S) → U(S)`, `[f : X → S] ↦ f_*(1)`, are ring homomorphisms and form a natural
transformation of Green functors (they commute with push-forwards and pullbacks). -/
theorem proposition_IV_8_13 (U : GreenFunctor.{u, u, u} G) :
    (∀ (S : Action FintypeCat.{u} G) (a b : BurnsideOver G S.V),
      U.unitMap S (a * b) = U.pairing.mul S (U.unitMap S a) (U.unitMap S b) ∧
        U.unitMap S 1 = U.one S) ∧
    (∀ {S Y : Action FintypeCat.{u} G} (φ : Y ⟶ S),
      U.unitMap S (classOver Y.V (toHom φ)) = U.push φ (U.one Y)) ∧
    ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T),
      (∀ a, U.push f (U.unitMap S a) = U.unitMap T (BurnsideOver.push (toHom f) a)) ∧
        ∀ a, U.pull f (U.unitMap T a) = U.unitMap S (BurnsideOver.pull (toHom f) a) :=
  ⟨fun S a b => ⟨U.unitMap_mul S a b, U.unitMap_one S⟩, fun φ => U.unitMap_classOver φ,
    fun f => ⟨U.push_unitMap f, U.pull_unitMap f⟩⟩

end Burnside

end TomDieck
