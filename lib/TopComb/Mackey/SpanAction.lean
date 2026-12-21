module

public import TopComb.Mackey.BurnsideCategory
public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Mackey functors on finite `G`-sets and additive functors on `Ω(G)`

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §8, pp. 277–278, for a finite group
`G`: the Mackey functors of II.9 (bifunctors on finite `G`-sets with the axioms (9.2), (9.3),
`TopComb.MackeyFunctor`) are the contravariant additive functors on the Burnside category `Ω(G)`
(`TopComb.BurnsideCat`).

* Finite `G`-sets as objects of `Action FintypeCat G`: `finObj Y` for a finite type with an
  action, `homOf` for `G`-maps, `isColimit_of_isCompl` (two injective `G`-maps with
  complementary images form a coproduct).
* For a Mackey functor `M`: `M(∅) = 0`, and `x = i_* i^* x + j_* j^* x` for a decomposition
  `Y = A ⊔ B` (`MackeyFunctor.eq_push_pull_add_push_pull`).
* `MackeyFunctor.spanAct M : A(G; S × T) → Hom(M(T), M(S))`, the action of `Ω(G)`, sending the
  span `S ←α Y →β T` to `α_* β^*` (`spanAct_classOver`, by induction over the orbits of `Y`), and
  `MackeyFunctor.toBurnside M : Ω(G)ᵒᵖ ⥤ Ab`, an additive functor.
* Conversely `MackeyFunctor.ofBurnside F` for an additive functor `F : Ω(G)ᵒᵖ ⥤ Ab`, with
  `f_* = F(f^!)` and `f^* = F(f)`; `ofBurnside (toBurnside M)` has the push-forwards and
  pullbacks of `M` (`push_ofBurnside_toBurnside`, `pull_ofBurnside_toBurnside`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb

universe u v

variable {G : Type u} [Group G]

/-! ### Finite `G`-sets as objects of `Action FintypeCat G` -/

namespace FinGSet

attribute [local instance] FintypeCat.fintype

variable (G) in
/-- A finite type with a `G`-action as an object of `Action FintypeCat G`. -/
def finObj (Y : Type u) [MulAction G Y] [Finite Y] : Action FintypeCat.{u} G :=
  haveI := Fintype.ofFinite Y
  Action.FintypeCat.ofMulAction G (FintypeCat.of Y)

/-- A `G`-map as a morphism of `Action FintypeCat G`. -/
def homOf {X Y : Action FintypeCat.{u} G} (f : X.V →[G] Y.V) : X ⟶ Y where
  hom := FintypeCat.homMk f
  comm g := by
    ext x
    exact map_smul f g x

@[simp] lemma toHom_homOf {X Y : Action FintypeCat.{u} G} (f : X.V →[G] Y.V) :
    BurnsideCat.toHom (homOf f) = f := rfl

lemma injective_toHom_of_mono {X Y : Action FintypeCat.{u} G} {f : X ⟶ Y}
    (hf : Function.Injective (BurnsideCat.toHom f)) : Mono f := by
  apply Functor.mono_of_mono_map (forget _)
  exact ConcreteCategory.mono_of_injective _ hf

/-- Two injective `G`-maps with complementary images form a coproduct of finite `G`-sets. -/
def isColimit_of_isCompl {A B Y : Action FintypeCat.{u} G} (i : A ⟶ Y) (j : B ⟶ Y)
    (hi : Function.Injective (BurnsideCat.toHom i)) (hj : Function.Injective (BurnsideCat.toHom j))
    (hc : IsCompl (Set.range (BurnsideCat.toHom i)) (Set.range (BurnsideCat.toHom j))) :
    IsColimit (BinaryCofan.mk i j) :=
  isColimitOfReflects (Action.forget _ _ ⋙ FintypeCat.incl) <|
    (isColimitMapCoconeBinaryCofanEquiv (forget _) i j).symm
      (Classical.choice ((Types.binaryCofan_isColimit_iff _).2 ⟨hi, hj, hc⟩))

/-- The concrete description of a pullback square of finite `G`-sets. -/
lemma isPullback_iff_concrete {P A B C : Action FintypeCat.{u} G} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (h : IsPullback fst snd f g) :
    (∀ z, BurnsideCat.toHom f (BurnsideCat.toHom fst z) =
        BurnsideCat.toHom g (BurnsideCat.toHom snd z)) ∧
      (∀ z z', BurnsideCat.toHom fst z = BurnsideCat.toHom fst z' →
        BurnsideCat.toHom snd z = BurnsideCat.toHom snd z' → z = z') ∧
      ∀ a b, BurnsideCat.toHom f a = BurnsideCat.toHom g b →
        ∃ z, BurnsideCat.toHom fst z = a ∧ BurnsideCat.toHom snd z = b := by
  obtain ⟨hw, huniq, hex⟩ :=
    (Types.isPullback_iff _ _ _ _).1 (h.map (forget (Action FintypeCat.{u} G)))
  exact ⟨fun z => ConcreteCategory.congr_hom hw z, fun z z' h1 h2 => huniq z z' ⟨h1, h2⟩,
    fun a b hab => hex a b hab⟩

end FinGSet

namespace MackeyFunctor

open FinGSet BurnsideCat BurnsideOver

attribute [local instance] FintypeCat.fintype

variable (M : MackeyFunctor.{u, v, u} G)

/-- `M(Y) = 0` for an empty finite `G`-set `Y`. -/
lemma subsingleton_of_isEmpty (Y : Action FintypeCat.{u} G) [IsEmpty Y.V] :
    Subsingleton (M.obj Y) := by
  have hc := isColimit_of_isCompl (𝟙 Y) (𝟙 Y) (fun a => isEmptyElim a) (fun a => isEmptyElim a)
    ⟨fun _ _ _ x _ => isEmptyElim x, fun _ _ _ x _ => isEmptyElim x⟩
  refine ⟨fun x y => ?_⟩
  have hb := (M.additive _ hc).2
  have h0 : ∀ w : M.obj Y, w = 0 := fun w => by
    obtain ⟨z, hz⟩ := hb (0, w)
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr, pull_id_apply] at h1 h2
    rw [← h2, h1]
  rw [h0 x, h0 y]

/-- **Decomposition along a coproduct**: for complementary injective `G`-maps `i : A → Y`,
`j : B → Y`, every `x ∈ M(Y)` is `i_* i^* x + j_* j^* x`. -/
theorem eq_push_pull_add_push_pull {A B Y : Action FintypeCat.{u} G} (i : A ⟶ Y) (j : B ⟶ Y)
    (hi : Function.Injective (BurnsideCat.toHom i)) (hj : Function.Injective (BurnsideCat.toHom j))
    (hc : IsCompl (Set.range (BurnsideCat.toHom i)) (Set.range (BurnsideCat.toHom j)))
    (x : M.obj Y) : x = M.push i (M.pull i x) + M.push j (M.pull j x) := by
  have : Mono i := injective_toHom_of_mono hi
  have : Mono j := injective_toHom_of_mono hj
  -- `i^* j_* = 0` and `j^* i_* = 0`: the pullbacks are empty
  have hzero : ∀ {A' B' : Action FintypeCat.{u} G} (i' : A' ⟶ Y) (j' : B' ⟶ Y),
      Disjoint (Set.range (BurnsideCat.toHom i')) (Set.range (BurnsideCat.toHom j')) →
      ∀ w, M.pull i' (M.push j' w) = 0 := by
    intro A' B' i' j' hd w
    have hpb := IsPullback.of_hasPullback i' j'
    have hmk := DFunLike.congr_fun (M.mackey hpb) w
    simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk
    rw [← hmk]
    have : IsEmpty (pullback i' j').V := ⟨fun z => by
      have h := (isPullback_iff_concrete hpb).1 z
      exact Set.disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, h.symm⟩⟩
    have := M.subsingleton_of_isEmpty (pullback i' j')
    rw [Subsingleton.elim (M.pull (pullback.snd i' j') w) 0, map_zero]
  apply (M.additive _ (isColimit_of_isCompl i j hi hj hc)).1
  simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr, map_add, pull_push_of_mono,
    hzero i j hc.disjoint, hzero j i hc.disjoint.symm, add_zero, zero_add]

/-- `f_* f^*` is unchanged by an isomorphism of the source: for `e : X ≅ Y`,
`(e ≫ a)_* (e ≫ b)^* = a_* b^*`. -/
theorem push_comp_pull_iso {X Y S T : Action FintypeCat.{u} G} (e : X ≅ Y) (a : Y ⟶ S)
    (b : Y ⟶ T) :
    (M.push (e.hom ≫ a)).comp (M.pull (e.hom ≫ b)) = (M.push a).comp (M.pull b) := by
  ext x
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, push_comp_apply, pull_comp_apply,
    push_pull_of_isIso]

/-! ### The action of spans -/

variable [Finite G] {S T : Action FintypeCat.{u} G}

/-- The representative object `G/L` of a transitive `G`-set over `S × T`. -/
def repObj (o : OverType G (S.V × T.V)) : Action FintypeCat.{u} G :=
  finObj G (G ⧸ o.out.sub)

/-- The left leg `G/L → S` of the representative span. -/
def repFst (o : OverType G (S.V × T.V)) : repObj o ⟶ S :=
  homOf ⟨fun q => (o.out.quotMap q).1, fun g q => congrArg Prod.fst (map_smul o.out.quotMap g q)⟩

/-- The right leg `G/L → T` of the representative span. -/
def repSnd (o : OverType G (S.V × T.V)) : repObj o ⟶ T :=
  homOf ⟨fun q => (o.out.quotMap q).2, fun g q => congrArg Prod.snd (map_smul o.out.quotMap g q)⟩

/-- **The action of `Ω(G)`** on a Mackey functor: the span `S ←α Y →β T` acts as
`α_* β^* : M(T) → M(S)` (tom Dieck, p. 277). -/
def spanAct : BurnsideOver G (S.V × T.V) →+ (M.obj T →+ M.obj S) :=
  lift fun o => (M.push (repFst o)).comp (M.pull (repSnd o))

/-- **The action of an element in terms of the basis**: for `a = Σ_α n_α [α]`,
`a` acts as `Σ_α n_α α(1)_* α(2)^*` (the maps of IV (9.3), (9.4)). -/
lemma spanAct_eq_sum (a : BurnsideOver G (S.V × T.V)) :
    M.spanAct a = ∑ o ∈ (coeff a).support,
      coeff a o • (M.push (repFst o)).comp (M.pull (repSnd o)) := by
  change (Finsupp.liftAddHom fun o => zmultiplesHom _
    ((M.push (repFst o)).comp (M.pull (repSnd o)))) (coeff a) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun o _ => zmultiplesHom_apply _ _ _

omit [Finite G] in
/-- A finite `G`-set and the same set as an object of `Action FintypeCat G`. -/
def equivFinObj (Y : Type u) [MulAction G Y] [Finite Y] : GSetEquiv G Y (finObj G Y).V :=
  { Equiv.refl Y with map_smul' := fun _ _ => rfl }

lemma basisElt_eq_classOver (o : OverType G (S.V × T.V)) :
    basisElt o = classOver (repObj o).V (pairHom (toHom (repFst o)) (toHom (repSnd o))) :=
  ext_markOver fun K x => by
    rw [markOver_basisElt, markOver_classOver]
    exact congrArg Nat.cast (count_congr K (equivFinObj (G ⧸ o.out.sub)) (fun _ => rfl) x).symm

lemma spanAct_basisElt (o : OverType G (S.V × T.V)) :
    M.spanAct (basisElt o) = (M.push (repFst o)).comp (M.pull (repSnd o)) :=
  lift_basisElt _ o

omit [Finite G] in
/-- The map `G/L → Y`, `a L ↦ (a g) y`, for `L = g G_y g⁻¹`. -/
def orbitFun (Y : Action FintypeCat.{u} G) (y : Y.V) (L : Subgroup G) (g : G)
    (h : L = MulAut.conj g • stabilizer G y) : G ⧸ L → Y.V :=
  Quotient.lift (fun a : G => (a * g) • y) fun a b hab => by
    have h1 : a⁻¹ * b ∈ L := QuotientGroup.leftRel_apply.mp hab
    rw [h, TopComb.mem_conj_smul_iff] at h1
    have h2 := mem_stabilizer_iff.mp h1
    calc (a * g) • y = (a * g) • ((g⁻¹ * (a⁻¹ * b) * g) • y) := by rw [h2]
      _ = (b * g) • y := by
        rw [smul_smul]
        congr 1
        group

omit [Finite G] in
lemma orbitFun_mk (Y : Action FintypeCat.{u} G) (y : Y.V) (L : Subgroup G) (g : G)
    (h : L = MulAut.conj g • stabilizer G y) (a : G) :
    orbitFun Y y L g h (a : G ⧸ L) = (a * g) • y := rfl

/-- The orbit `G/L → Y`, `a L ↦ (a g) y`, of a point `y` with `L = g G_y g⁻¹`. -/
def orbitMap (Y : Action FintypeCat.{u} G) (y : Y.V) (o : OverType G (S.V × T.V)) (g : G)
    (h : o.out.sub = MulAut.conj g • stabilizer G y) : repObj o ⟶ Y :=
  homOf ⟨orbitFun Y y o.out.sub g h, fun c q => by
    induction q using QuotientGroup.induction_on with | H a => ?_
    change orbitFun Y y o.out.sub g h ((c * a : G) : G ⧸ o.out.sub) =
      c • orbitFun Y y o.out.sub g h (a : G ⧸ o.out.sub)
    rw [orbitFun_mk, orbitFun_mk, mul_assoc, mul_smul]⟩

omit [Finite G] in
lemma hom_ext_toHom {X Y : Action FintypeCat.{u} G} {f f' : X ⟶ Y}
    (h : ∀ x, toHom f x = toHom f' x) : f = f' :=
  Action.Hom.ext (FintypeCat.hom_ext _ _ h)

/-- **The action of a span is `α_* β^*`** (tom Dieck, p. 277): for a finite `G`-set `Y` with
`G`-maps `a : Y → S`, `b : Y → T`, the class of the span `S ← Y → T` acts as `a_* b^*`. The proof
splits off the orbits of `Y` one by one, using the additivity (9.3) of `M`. -/
theorem spanAct_classOver (Y : Action FintypeCat.{u} G) (a : Y ⟶ S) (b : Y ⟶ T) :
    M.spanAct (classOver Y.V (pairHom (toHom a) (toHom b))) = (M.push a).comp (M.pull b) := by
  induction hn : Nat.card Y.V using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
  rcases isEmpty_or_nonempty Y.V with hY | ⟨⟨y⟩⟩
  · rw [classOver_empty, map_zero]
    have := M.subsingleton_of_isEmpty Y
    ext x
    simp only [AddMonoidHom.zero_apply, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [Subsingleton.elim (M.pull b x) 0, map_zero]
  · let p : OverPoint G (S.V × T.V) := OverPoint.ofPoint (pairHom (toHom a) (toHom b)) y
    let o : OverType G (S.V × T.V) := Quotient.mk _ p
    obtain ⟨g, hg⟩ : ∃ g : G, g • p = o.out :=
      orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G (OverPoint G (S.V × T.V))) p)
    have hsub : o.out.sub = MulAut.conj g • stabilizer G y := by rw [← hg]; rfl
    have hpt : o.out.pt = g • (toHom a y, toHom b y) := by rw [← hg]; rfl
    let k := orbitMap Y y o g hsub
    have hk : ∀ c : G, toHom k (c : G ⧸ o.out.sub) = (c * g) • y := fun c => rfl
    have hka : k ≫ a = repFst o := hom_ext_toHom fun q => by
      induction q using QuotientGroup.induction_on with | H c => ?_
      change toHom a (toHom k (c : G ⧸ o.out.sub)) = (c • o.out.pt).1
      rw [hk, map_smul]
      rw [hpt, smul_smul]
      rfl
    have hkb : k ≫ b = repSnd o := hom_ext_toHom fun q => by
      induction q using QuotientGroup.induction_on with | H c => ?_
      change toHom b (toHom k (c : G ⧸ o.out.sub)) = (c • o.out.pt).2
      rw [hk, map_smul]
      rw [hpt, smul_smul]
      rfl
    have hki : Function.Injective (toHom k) := fun q q' hqq => by
      induction q using QuotientGroup.induction_on with | H c => ?_
      induction q' using QuotientGroup.induction_on with | H c' => ?_
      rw [hk, hk] at hqq
      change ((c : G) : G ⧸ o.out.sub) = ((c' : G) : G ⧸ o.out.sub)
      rw [QuotientGroup.eq, hsub, TopComb.mem_conj_smul_iff, mem_stabilizer_iff]
      calc (g⁻¹ * (c⁻¹ * c') * g) • y = (c * g)⁻¹ • (c' * g) • y := by
            rw [smul_smul]; congr 1; group
        _ = y := by rw [← hqq, inv_smul_smul]
    let j := FintypeCat.Action.imageComplementIncl G k
    have hj : Function.Injective (toHom j) := Subtype.val_injective
    have hc : IsCompl (Set.range (toHom k)) (Set.range (toHom j)) := by
      rw [show Set.range (toHom j) = (Set.range (toHom k))ᶜ from Subtype.range_coe]
      exact isCompl_compl
    have hcard : Nat.card (FintypeCat.Action.imageComplement G k).V < n := by
      rw [← hn]
      refine Finite.card_subtype_lt (p := fun x => x ∈ (Set.range (toHom k))ᶜ) (x := y)
        fun hy => hy ⟨((g⁻¹ : G) : G ⧸ o.out.sub), by rw [hk, inv_mul_cancel, one_smul]⟩
    have hsplit := classOver_of_isCompl (toHom k) (toHom j) hki hj hc
      (pairHom (toHom a) (toHom b))
    have hB : M.spanAct (classOver (FintypeCat.Action.imageComplement G k).V
        ((pairHom (toHom a) (toHom b)).comp (toHom j))) = (M.push (j ≫ a)).comp (M.pull (j ≫ b)) :=
      ih _ hcard (FintypeCat.Action.imageComplement G k) (j ≫ a) (j ≫ b) rfl
    have hO : M.spanAct (classOver (repObj o).V ((pairHom (toHom a) (toHom b)).comp (toHom k))) =
        (M.push (k ≫ a)).comp (M.pull (k ≫ b)) := by
      rw [hka, hkb, ← spanAct_basisElt, basisElt_eq_classOver, ← hka, ← hkb]
      rfl
    rw [hsplit, map_add, hO, hB]
    ext x
    change M.push (k ≫ a) (M.pull (k ≫ b) x) + M.push (j ≫ a) (M.pull (j ≫ b) x) =
      M.push a (M.pull b x)
    rw [push_comp_apply, pull_comp_apply, push_comp_apply, pull_comp_apply, ← map_add,
      ← M.eq_push_pull_add_push_pull k j hki hj hc]

omit [Finite G] in
lemma toHom_id_eq (S : Action FintypeCat.{u} G) : toHom (𝟙 S) = MulActionHom.id G := rfl

/-- The class of a span `S ← P → U` given by a pullback square `P → A, P → B` over `A → C ← B`
is the class of the fibre product `A ×_C B`. -/
lemma classOver_isPullback {P A B C U' : Action FintypeCat.{u} G} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (hpb : IsPullback fst snd f g) (α : A ⟶ S) (γ : B ⟶ U') :
    classOver (FibProd (toHom f) (toHom g))
        (pairHom ((toHom α).comp (FibProd.fstHom (toHom f) (toHom g)))
          ((toHom γ).comp (FibProd.sndHom (toHom f) (toHom g)))) =
      classOver P.V (pairHom (toHom (fst ≫ α)) (toHom (snd ≫ γ))) := by
  obtain ⟨hw, huniq, hex⟩ := isPullback_iff_concrete hpb
  let e : GSetEquiv G P.V (FibProd (toHom f) (toHom g)) :=
    { Equiv.ofBijective (fun z => (⟨toHom fst z, toHom snd z, hw z⟩ : FibProd _ _))
        ⟨fun z z' h => huniq z z' (congrArg FibProd.fst h) (congrArg FibProd.snd h),
          fun w => by
            obtain ⟨z, h1, h2⟩ := hex w.fst w.snd w.eq
            exact ⟨z, FibProd.ext h1 h2⟩⟩ with
      map_smul' := fun g' z => FibProd.ext (map_smul (toHom fst) g' z)
        (map_smul (toHom snd) g' z) }
  exact classOver_congr e fun _ => rfl

variable {U : Action FintypeCat.{u} G}

/-- **Composition of spans acts by composition** (tom Dieck, p. 278: the axioms (9.2) make
`M` compatible with composition in `Ω(G)`). -/
theorem spanAct_spanComp (a : BurnsideOver G (S.V × T.V)) (b : BurnsideOver G (T.V × U.V)) :
    M.spanAct (spanComp a b) = (M.spanAct a).comp (M.spanAct b) := by
  have hb : ∀ (o : OverType G (S.V × T.V)) (o' : OverType G (T.V × U.V)),
      M.spanAct (spanComp (basisElt o) (basisElt o')) =
      (M.spanAct (basisElt o)).comp (M.spanAct (basisElt o')) := fun o o' => by
    rw [basisElt_eq_classOver o, basisElt_eq_classOver o', spanComp_classOver,
      classOver_isPullback (IsPullback.of_hasPullback (repSnd o) (repFst o')),
      spanAct_classOver, ← basisElt_eq_classOver, ← basisElt_eq_classOver, spanAct_basisElt,
      spanAct_basisElt]
    ext x
    have hmk := DFunLike.congr_fun (M.mackey (IsPullback.of_hasPullback (repSnd o) (repFst o')))
      (M.pull (repSnd o') x)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk ⊢
    rw [push_comp_apply, pull_comp_apply, hmk]
  have h1 : ∀ o' : OverType G (T.V × U.V), M.spanAct (spanComp a (basisElt o')) =
      (M.spanAct a).comp (M.spanAct (basisElt o')) := fun o' => by
    induction a using induction_on with
    | h0 =>
      rw [show spanComp (0 : BurnsideOver G (S.V × T.V)) (basisElt o') = 0 by
        simp only [spanComp, map_zero, zero_mul], map_zero, map_zero, AddMonoidHom.zero_comp]
    | hb o => exact hb o o'
    | hadd a a' ha ha' =>
      rw [spanComp_add_left, map_add, ha, ha', map_add, AddMonoidHom.add_comp]
    | hneg a ha =>
      have : spanComp (-a) (basisElt o') = -spanComp a (basisElt o') := by
        simp only [spanComp, map_neg, neg_mul]
      rw [this, map_neg, ha, map_neg, AddMonoidHom.neg_comp]
  induction b using induction_on with
  | h0 =>
    rw [show spanComp a (0 : BurnsideOver G (T.V × U.V)) = 0 by
      simp only [spanComp, map_zero, mul_zero], map_zero, map_zero, AddMonoidHom.comp_zero]
  | hb o' => exact h1 o'
  | hadd b b' hb' hb'' =>
    rw [spanComp_add_right, map_add, hb', hb'', map_add, AddMonoidHom.comp_add]
  | hneg b hb' =>
    have : spanComp a (-b) = -spanComp a b := by simp only [spanComp, map_neg, mul_neg]
    rw [this, map_neg, hb', map_neg, AddMonoidHom.comp_neg]

theorem spanAct_spanId : M.spanAct (spanId : BurnsideOver G (S.V × S.V)) = AddMonoidHom.id _ := by
  have h := M.spanAct_classOver S (𝟙 S) (𝟙 S)
  rw [M.push_id, M.pull_id, AddMonoidHom.comp_id] at h
  exact h

/-- **A Mackey functor is a contravariant additive functor on `Ω(G)`** (tom Dieck,
pp. 277–278): `S ↦ M(S)`, the span `S ←α Y →β T` acting as `α_* β^*`. -/
def toBurnside : (BurnsideCat.{u, u} G)ᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj S := AddCommGrpCat.of (M.obj S.unop.obj)
  map a := AddCommGrpCat.ofHom (M.spanAct a.unop)
  map_id S := by
    ext x
    exact DFunLike.congr_fun (M.spanAct_spanId (S := S.unop.obj)) x
  map_comp a b := by
    ext x
    exact DFunLike.congr_fun (M.spanAct_spanComp b.unop a.unop) x

instance : M.toBurnside.Additive where
  map_add {_ _ a b} := by
    ext x
    exact DFunLike.congr_fun (map_add M.spanAct a.unop b.unop) x

lemma toBurnside_map_hom {S T : (BurnsideCat.{u, u} G)ᵒᵖ} (a : S ⟶ T) :
    (M.toBurnside.map a).hom = M.spanAct a.unop := rfl

end MackeyFunctor

/-! ### Additive functors on `Ω(G)` are Mackey functors -/

namespace BurnsideCat

open FinGSet BurnsideOver MackeyFunctor

attribute [local instance] FintypeCat.fintype

variable [Finite G] {S T : Action FintypeCat.{u} G}

/-- For a pullback square `F : U → S`, `H : U → T` over `h : S → V ← T : f`, the span
`S ← U → T` is `h ≫ f^!` (the composite `S → V ← T`). -/
theorem transfer_comp_ordinary_of_isPullback {U V : Action FintypeCat.{u} G} {F : U ⟶ S}
    {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V} (hpb : IsPullback F H h f) :
    transfer F ≫ ordinary H = ordinary h ≫ transfer f := by
  rw [← classOver_eq_transfer_comp_ordinary]
  change _ = spanComp (classOver S.V (pairHom (MulActionHom.id G) (toHom h)))
    (classOver T.V (pairHom (toHom f) (MulActionHom.id G)))
  rw [spanComp_classOver]
  exact (classOver_isPullback hpb (𝟙 S) (𝟙 T)).symm

/-- The span identities of a coproduct `Y = A ⊔ B`. -/
theorem ordinary_comp_transfer_self {A Y : Action FintypeCat.{u} G} (i : A ⟶ Y)
    (hi : Function.Injective (toHom i)) :
    ordinary i ≫ transfer i = 𝟙 (⟨A⟩ : BurnsideCat.{u, u} G) := by
  change spanComp (classOver A.V (pairHom (MulActionHom.id G) (toHom i)))
    (classOver A.V (pairHom (toHom i) (MulActionHom.id G))) = spanId
  rw [spanComp_classOver]
  let e : GSetEquiv G A.V (FibProd (toHom i) (toHom i)) :=
    { Equiv.ofBijective (fun a => (⟨a, a, rfl⟩ : FibProd _ _))
        ⟨fun a a' h => congrArg FibProd.fst h, fun w => ⟨w.fst, FibProd.ext rfl (hi w.eq)⟩⟩ with
      map_smul' := fun _ _ => rfl }
  rw [classOver_congr e (f := diag) fun _ => rfl]
  rfl

theorem ordinary_comp_transfer_of_disjoint {A B Y : Action FintypeCat.{u} G} (i : A ⟶ Y)
    (j : B ⟶ Y) (hd : Disjoint (Set.range (toHom i)) (Set.range (toHom j))) :
    ordinary i ≫ transfer j = 0 := by
  change spanComp (classOver A.V (pairHom (MulActionHom.id G) (toHom i)))
    (classOver B.V (pairHom (toHom j) (MulActionHom.id G))) = 0
  rw [spanComp_classOver]
  have : IsEmpty (FibProd (toHom i) (toHom j)) :=
    ⟨fun z => Set.disjoint_left.1 hd ⟨z.fst, rfl⟩ ⟨z.snd, z.eq.symm⟩⟩
  exact classOver_empty _

theorem transfer_comp_ordinary_add {A B Y : Action FintypeCat.{u} G} (i : A ⟶ Y) (j : B ⟶ Y)
    (hi : Function.Injective (toHom i)) (hj : Function.Injective (toHom j))
    (hc : IsCompl (Set.range (toHom i)) (Set.range (toHom j))) :
    transfer i ≫ ordinary i + transfer j ≫ ordinary j = 𝟙 (⟨Y⟩ : BurnsideCat.{u, u} G) := by
  rw [← classOver_eq_transfer_comp_ordinary, ← classOver_eq_transfer_comp_ordinary]
  exact (classOver_of_isCompl (toHom i) (toHom j) hi hj hc diag).symm

variable (F : (BurnsideCat.{u, u} G)ᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive]

omit [F.Additive] in
lemma map_comp_hom {X Y Z : BurnsideCat.{u, u} G} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (F.map (a ≫ b).op).hom = (F.map a.op).hom.comp (F.map b.op).hom := by
  rw [op_comp, F.map_comp]
  rfl

/-- **An additive functor on `Ω(G)` is a Mackey functor** (tom Dieck, p. 278): `f_* = F(f^!)`
and `f^* = F(f)`. -/
def toMackey : MackeyFunctor.{u, v, u} G where
  obj S := F.obj (Opposite.op ⟨S⟩)
  push f := (F.map (transfer f).op).hom
  pull f := (F.map (ordinary f).op).hom
  push_id S := by rw [transfer_id, op_id, F.map_id]; rfl
  push_comp f g := by rw [transfer_comp, map_comp_hom]
  pull_id S := by rw [ordinary_id, op_id, F.map_id]; rfl
  pull_comp f g := by rw [ordinary_comp, map_comp_hom]
  mackey hpb := by rw [← map_comp_hom, ← map_comp_hom, transfer_comp_ordinary_of_isPullback hpb]
  additive {A B} c hc := by
    have : PreservesColimitsOfShape (Discrete WalkingPair)
        (forget (Action FintypeCat.{u} G)) := by
      change PreservesColimitsOfShape _ (Action.forget FintypeCat G ⋙ FintypeCat.incl)
      infer_instance
    have hcc := isColimitMapCoconeBinaryCofanEquiv (forget (Action FintypeCat.{u} G)) c.inl c.inr
      (isColimitOfPreserves (forget (Action FintypeCat.{u} G))
        (hc.ofIsoColimit (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))))
    obtain ⟨hi, hj, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨hcc⟩
    have hsum : ∀ x, (F.map (transfer c.inl).op).hom ((F.map (ordinary c.inl).op).hom x) +
        (F.map (transfer c.inr).op).hom ((F.map (ordinary c.inr).op).hom x) = x := fun x => by
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← map_comp_hom, ← map_comp_hom,
        ← AddMonoidHom.add_apply, ← AddCommGrpCat.hom_add, ← F.map_add, ← op_add,
        transfer_comp_ordinary_add c.inl c.inr hi hj hcompl, op_id, F.map_id]
      rfl
    have hl : ∀ {X : Action FintypeCat.{u} G} (i : X ⟶ c.pt) (y : F.obj (Opposite.op ⟨X⟩)),
        Function.Injective (toHom i) →
        (F.map (ordinary i).op).hom ((F.map (transfer i).op).hom y) = y := fun i y hinj => by
      rw [← AddMonoidHom.comp_apply, ← map_comp_hom, ordinary_comp_transfer_self i hinj, op_id,
        F.map_id]
      rfl
    have h0 : ∀ {X X' : Action FintypeCat.{u} G} (i : X ⟶ c.pt) (j : X' ⟶ c.pt)
        (y : F.obj (Opposite.op ⟨X'⟩)), Disjoint (Set.range (toHom i)) (Set.range (toHom j)) →
        (F.map (ordinary i).op).hom ((F.map (transfer j).op).hom y) = 0 := fun i j y hd => by
      rw [← AddMonoidHom.comp_apply, ← map_comp_hom, ordinary_comp_transfer_of_disjoint i j hd,
        op_zero, F.map_zero]
      rfl
    refine ⟨fun x x' h => ?_, fun ⟨a, b⟩ => ⟨(F.map (transfer c.inl).op).hom a +
      (F.map (transfer c.inr).op).hom b, ?_⟩⟩
    · rw [← hsum x, ← hsum x', (Prod.mk.inj h).1, (Prod.mk.inj h).2]
    · refine Prod.ext ?_ ?_
      · change (F.map (ordinary c.inl).op).hom (_ + _) = a
        rw [map_add, hl c.inl a hi, h0 c.inl c.inr b hcompl.disjoint, add_zero]
      · change (F.map (ordinary c.inr).op).hom (_ + _) = b
        rw [map_add, hl c.inr b hj, h0 c.inr c.inl a hcompl.disjoint.symm, zero_add]

end BurnsideCat

namespace MackeyFunctor

open BurnsideCat

variable [Finite G] (M : MackeyFunctor.{u, v, u} G) {S T : Action FintypeCat.{u} G}

/-- The Mackey functor of the additive functor `Ω(G)ᵒᵖ → Ab` of `M` has the push-forwards of
`M`. -/
theorem push_toMackey_toBurnside (f : S ⟶ T) : (toMackey M.toBurnside).push f = M.push f := by
  have h := M.spanAct_classOver S f (𝟙 S)
  rw [M.pull_id, AddMonoidHom.comp_id] at h
  exact h

/-- The Mackey functor of the additive functor `Ω(G)ᵒᵖ → Ab` of `M` has the pullbacks of `M`. -/
theorem pull_toMackey_toBurnside (f : S ⟶ T) : (toMackey M.toBurnside).pull f = M.pull f := by
  have h := M.spanAct_classOver S (𝟙 S) f
  rw [M.push_id, AddMonoidHom.id_comp] at h
  exact h

end MackeyFunctor

end TopComb
