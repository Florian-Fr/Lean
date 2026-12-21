module

public import TopComb.Mackey.SpanAction
public import TopComb.Mackey.Green

/-!
# The universal Green functor `S ↦ A(G; S)`

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (8.10)–(8.13), pp. 275–277, for a
finite group `G` and Mackey functors on finite `G`-sets.

* `BurnsideOver` identities: `f^*` is a ring homomorphism, Frobenius reciprocity
  `a · f_* b = f_*(f^* a · b)` (`mul_push`), and the Mackey axiom for `A(G; -)`.
* `burnsideGreen G`: the Green functor `S ↦ A(G; S)` (8.10), with `f_*` composition, `f^*`
  pullback and the fibre product over `S` as multiplication.
* `delta`: `δ : A(G; S) → End_Ω(S)`, `[f : X → S] ↦ [(f, f) : X → S × S]`, a ring
  homomorphism (8.11).
* `MackeyFunctor.burnsideModule M`: every Mackey functor is a module over `A(G; -)` through `δ`
  (8.12): `[f : X → S] · m = f_* f^* m`.
* `GreenFunctor.unitMap U`: the maps `h_S : A(G; S) → U(S)`, `[f : X → S] ↦ f_*(1)`, ring
  homomorphisms natural in `S` for push-forwards and pullbacks (8.13).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction

namespace TopComb

universe u v

variable {G : Type u} [Group G] [Finite G]

namespace BurnsideOver

variable {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z] [Finite X] [Finite Y]
  [Finite Z]

theorem push_id' (a : BurnsideOver G X) : push (MulActionHom.id G) a = a := by
  classical
  let _ := Fintype.ofFinite X
  refine ext_markOver fun K x => ?_
  rw [markOver_push]
  exact (Finset.sum_eq_single_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    fun y hy hne => absurd (Finset.mem_filter.mp hy).2 hne)

theorem push_comp' (f : X →[G] Y) (g : Y →[G] Z) (a : BurnsideOver G X) :
    push (g.comp f) a = push g (push f a) := by
  induction a using induction_on with
  | h0 => simp
  | hb o => rw [← Quotient.out_eq o, ← classOver_quotMap, push_classOver, push_classOver,
      push_classOver]; rfl
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hneg a ha => rw [map_neg, map_neg, map_neg, ha]

theorem pull_id' (a : BurnsideOver G X) : pull (MulActionHom.id G) a = a :=
  ext_markOver fun K x => by
    by_cases hx : x ∈ fixedPointsSet K X
    · rw [markOver_pull _ K hx]
      rfl
    · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

omit [Finite Z] in
theorem pull_comp' (f : X →[G] Y) (g : Y →[G] Z) (a : BurnsideOver G Z) :
    pull (g.comp f) a = pull f (pull g a) :=
  ext_markOver fun K x => by
    by_cases hx : x ∈ fixedPointsSet K X
    · have hfx : f x ∈ fixedPointsSet K Y := fun k hk => by rw [← map_smul, hx k hk]
      rw [markOver_pull _ K hx, markOver_pull _ K hx, markOver_pull _ K hfx]
      rfl
    · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

omit [Finite Y] in
/-- `f^*` is multiplicative. -/
theorem pull_mul (f : X →[G] Y) (a b : BurnsideOver G Y) :
    pull f (a * b) = pull f a * pull f b :=
  ext_markOver fun K x => by
    by_cases hx : x ∈ fixedPointsSet K X
    · rw [markOver_mul, markOver_pull _ K hx, markOver_pull _ K hx, markOver_pull _ K hx,
        markOver_mul]
    · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

theorem pull_one (f : X →[G] Y) : pull f (1 : BurnsideOver G Y) = 1 :=
  ext_markOver fun K x => by
    by_cases hx : x ∈ fixedPointsSet K X
    · have hfx : f x ∈ fixedPointsSet K Y := fun k hk => by rw [← map_smul, hx k hk]
      rw [markOver_pull _ K hx, markOver_one K hfx, markOver_one K hx]
    · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

omit [Finite Y] in
/-- **Frobenius reciprocity**: `a · f_* b = f_*(f^* a · b)`. -/
theorem mul_push (f : X →[G] Y) (a : BurnsideOver G Y) (b : BurnsideOver G X) :
    a * push f b = push f (pull f a * b) := by
  classical
  let _ := Fintype.ofFinite X
  refine ext_markOver fun K y => ?_
  rw [markOver_mul, markOver_push, markOver_push, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [markOver_mul]
  by_cases hfx : x ∈ fixedPointsSet K X
  · rw [markOver_pull _ K hfx, (Finset.mem_filter.mp hx).2]
  · rw [markOver_eq_zero K hfx b, mul_zero, mul_zero]

theorem push_mul (f : X →[G] Y) (a : BurnsideOver G X) (b : BurnsideOver G Y) :
    push f a * b = push f (a * pull f b) := by
  rw [mul_comm, mul_push, mul_comm]

section Coproduct

variable {A B : Type*} [MulAction G A] [MulAction G B] [Finite A] [Finite B]

omit [Finite X] [Finite Y] [Finite Z] in
theorem pull_push_of_injective (i : A →[G] Y) (hi : Function.Injective i)
    (a : BurnsideOver G A) : pull i (push i a) = a := by
  classical
  let _ := Fintype.ofFinite A
  refine ext_markOver fun K x => ?_
  by_cases hx : x ∈ fixedPointsSet K A
  · rw [markOver_pull _ K hx, markOver_push]
    exact Finset.sum_eq_single_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      fun y hy hne => absurd (hi (Finset.mem_filter.mp hy).2) hne
  · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

omit [Finite X] [Finite Y] [Finite Z] in
theorem pull_push_of_disjoint (i : A →[G] Y) (j : B →[G] Y)
    (hd : Disjoint (Set.range i) (Set.range j)) (b : BurnsideOver G B) : pull i (push j b) = 0 := by
  classical
  let _ := Fintype.ofFinite B
  refine ext_markOver fun K x => ?_
  by_cases hx : x ∈ fixedPointsSet K A
  · rw [markOver_pull _ K hx, markOver_push, map_zero]
    exact Finset.sum_eq_zero fun y hy =>
      absurd (Finset.mem_filter.mp hy).2 fun h => Set.disjoint_left.1 hd ⟨x, rfl⟩ ⟨y, h⟩
  · rw [markOver_eq_zero K hx, markOver_eq_zero K hx]

omit [Finite X] [Finite Y] [Finite Z] in
theorem eq_of_pull_eq (i : A →[G] Y) (j : B →[G] Y) (hi : Function.Injective i)
    (hj : Function.Injective j) (hc : IsCompl (Set.range i) (Set.range j))
    {x x' : BurnsideOver G Y} (h1 : pull i x = pull i x') (h2 : pull j x = pull j x') :
    x = x' := by
  refine ext_markOver fun K y => ?_
  by_cases hy : y ∈ fixedPointsSet K Y
  · rcases (Set.mem_union _ _ _).1 (hc.sup_eq_top ▸ Set.mem_univ y :
      y ∈ Set.range i ⊔ Set.range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have ha : a ∈ fixedPointsSet K A := fun g hg => hi (by rw [map_smul]; exact hy g hg)
      rw [← markOver_pull i K ha, h1, markOver_pull i K ha]
    · have hb : b ∈ fixedPointsSet K B := fun g hg => hj (by rw [map_smul]; exact hy g hg)
      rw [← markOver_pull j K hb, h2, markOver_pull j K hb]
  · rw [markOver_eq_zero K hy, markOver_eq_zero K hy]

end Coproduct

end BurnsideOver

/-! ### The Green functor `S ↦ A(G; S)` (8.10) -/

open BurnsideOver BurnsideCat FinGSet

attribute [local instance] FintypeCat.fintype

variable (G) in
/-- **The universal Green functor** (IV (8.10)): `S ↦ A(G; S)`, with `f_*` the composition with
`f`, `f^*` the pullback along `f` and the product the fibre product over `S`. -/
def burnsideMackey : MackeyFunctor.{u, u, u} G where
  obj S := BurnsideOver G S.V
  push f := BurnsideOver.push (toHom f)
  pull f := BurnsideOver.pull (toHom f)
  push_id S := AddMonoidHom.ext fun a => push_id' a
  push_comp f g := AddMonoidHom.ext fun a => push_comp' (toHom f) (toHom g) a
  pull_id S := AddMonoidHom.ext fun a => pull_id' a
  pull_comp f g := AddMonoidHom.ext fun a => pull_comp' (toHom f) (toHom g) a
  mackey {U S T V F H h f} hpb := by
    obtain ⟨hw, huniq, hex⟩ := isPullback_iff_concrete hpb
    refine AddMonoidHom.ext fun b => ?_
    induction b using induction_on with
    | h0 => simp
    | hb o =>
      change push (toHom F) (pull (toHom H) (basisElt o)) =
        pull (toHom h) (push (toHom f) (basisElt o))
      rw [← Quotient.out_eq o, ← classOver_quotMap, pull_classOver, push_classOver,
        push_classOver, pull_classOver]
      symm
      let e : GSetEquiv G (FibProd (toHom H) (Quotient.out o).quotMap)
          (FibProd (toHom h) ((toHom f).comp (Quotient.out o).quotMap)) :=
        { Equiv.ofBijective (fun z => (⟨toHom F z.fst, z.snd, by
              rw [hw z.fst, z.eq]; rfl⟩ : FibProd _ _))
            ⟨fun z z' hz => by
                have h1 : toHom F z.fst = toHom F z'.fst :=
                  congrArg (fun w : FibProd (toHom h) ((toHom f).comp (Quotient.out o).quotMap) =>
                    w.fst) hz
                have h2 : z.snd = z'.snd :=
                  congrArg (fun w : FibProd (toHom h) ((toHom f).comp (Quotient.out o).quotMap) =>
                    w.snd) hz
                exact FibProd.ext (huniq _ _ h1 (by rw [z.eq, z'.eq, h2])) h2,
              fun w => by
                obtain ⟨u, hu1, hu2⟩ := hex w.fst ((Quotient.out o).quotMap w.snd) w.eq
                exact ⟨⟨u, w.snd, hu2⟩, FibProd.ext hu1 rfl⟩⟩ with
          map_smul' := fun g z => FibProd.ext (by
            change toHom F (g • z.fst) = g • toHom F z.fst
            exact map_smul (toHom F) g z.fst) rfl }
      exact classOver_congr e fun _ => rfl
    | hadd a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | hneg a ha => simp only [map_neg] at ha ⊢; rw [ha]
  additive {A B} c hc := by
    have : PreservesColimitsOfShape (Discrete WalkingPair)
        (forget (Action FintypeCat.{u} G)) := by
      change PreservesColimitsOfShape _ (Action.forget FintypeCat G ⋙ FintypeCat.incl)
      infer_instance
    have hcc := isColimitMapCoconeBinaryCofanEquiv (forget (Action FintypeCat.{u} G)) c.inl c.inr
      (isColimitOfPreserves (forget (Action FintypeCat.{u} G))
        (hc.ofIsoColimit (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))))
    obtain ⟨hi, hj, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨hcc⟩
    have hi' : Function.Injective (toHom c.inl) := hi
    have hj' : Function.Injective (toHom c.inr) := hj
    have hc' : IsCompl (Set.range (toHom c.inl)) (Set.range (toHom c.inr)) := hcompl
    refine ⟨fun x x' h => eq_of_pull_eq _ _ hi' hj' hc' (Prod.mk.inj h).1 (Prod.mk.inj h).2,
      fun ⟨a, b⟩ => ⟨push (toHom c.inl) a + push (toHom c.inr) b, ?_⟩⟩
    refine Prod.ext ?_ ?_
    · change pull (toHom c.inl) (_ + _) = a
      rw [map_add, pull_push_of_injective _ hi', pull_push_of_disjoint _ _ hc'.disjoint,
        add_zero]
    · change pull (toHom c.inr) (_ + _) = b
      rw [map_add, pull_push_of_injective _ hj', pull_push_of_disjoint _ _ hc'.disjoint.symm,
        zero_add]

namespace BurnsideCat

variable {S T : Action FintypeCat.{u} G}

/-- The equivariant bijection between a pullback of finite `G`-sets and the fibre product. -/
def pullbackEquiv {P A B C : Action FintypeCat.{u} G} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (hpb : IsPullback fst snd f g) :
    GSetEquiv G P.V (FibProd (toHom f) (toHom g)) :=
  have h := isPullback_iff_concrete hpb
  { Equiv.ofBijective (fun z => (⟨toHom fst z, toHom snd z, h.1 z⟩ : FibProd _ _))
      ⟨fun z z' hz => h.2.1 z z' (congrArg FibProd.fst hz) (congrArg FibProd.snd hz),
        fun w => by
          obtain ⟨z, h1, h2⟩ := h.2.2 w.fst w.snd w.eq
          exact ⟨z, FibProd.ext h1 h2⟩⟩ with
    map_smul' := fun g' z => FibProd.ext (map_smul (toHom fst) g' z) (map_smul (toHom snd) g' z) }

/-- The pullback of the class of `φ : Y → T` along `f : S → T`, as a class over a categorical
pullback. -/
lemma pull_classOver_pullback (f : S ⟶ T) {Y : Action FintypeCat.{u} G} (φ : Y ⟶ T) :
    pull (toHom f) (classOver Y.V (toHom φ)) =
      classOver (pullback f φ).V (toHom (pullback.fst f φ)) := by
  rw [pull_classOver]
  exact classOver_congr (pullbackEquiv (IsPullback.of_hasPullback f φ)) fun _ => rfl

/-- The representative object `G/L` of a transitive `G`-set over `S`. -/
def repObj1 (o : OverType G S.V) : Action FintypeCat.{u} G := finObj G (G ⧸ o.out.sub)

/-- The representative `G/L → S`. -/
def repMap1 (o : OverType G S.V) : repObj1 o ⟶ S := homOf o.out.quotMap

lemma basisElt_eq_classOver1 (o : OverType G S.V) :
    basisElt o = classOver (repObj1 o).V (toHom (repMap1 o)) :=
  ext_markOver fun K x => by
    rw [markOver_basisElt, markOver_classOver]
    exact congrArg Nat.cast
      (count_congr K (MackeyFunctor.equivFinObj (G ⧸ o.out.sub)) (fun _ => rfl) x).symm

/-- **`δ : A(G; S) → End_Ω(S)`** (IV, p. 276): `[f : X → S] ↦ [(f, f) : X → S × S]`. -/
def delta (S : Action FintypeCat.{u} G) :
    BurnsideOver G S.V →+ ((⟨S⟩ : BurnsideCat.{u, u} G) ⟶ ⟨S⟩) :=
  push BurnsideOver.diag

lemma delta_classOver {Y : Type u} [MulAction G Y] [Finite Y] (φ : Y →[G] S.V) :
    delta S (classOver Y φ) = classOver Y (pairHom φ φ) := by
  rw [delta, push_classOver]
  congr 1

open scoped Classical in
lemma markOver_delta (K : Subgroup G) (s s' : S.V) (a : BurnsideOver G S.V) :
    markOver K (s, s') (delta S a) = if s = s' then markOver K s a else 0 := by
  rw [delta, markOver_push]
  split_ifs with h
  · subst h
    exact Finset.sum_eq_single_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      fun y hy hne => absurd (congrArg Prod.fst (Finset.mem_filter.mp hy).2) hne
  · exact Finset.sum_eq_zero fun y hy => absurd ((congrArg Prod.fst
      (Finset.mem_filter.mp hy).2).symm.trans (congrArg Prod.snd (Finset.mem_filter.mp hy).2)) h

theorem delta_one : delta S 1 = 𝟙 (⟨S⟩ : BurnsideCat.{u, u} G) := by
  rw [one_def, delta_classOver]
  rfl

theorem delta_mul (a b : BurnsideOver G S.V) : delta S (a * b) = delta S a ≫ delta S b :=
  ext_markOver fun K ⟨s, s'⟩ => by
    classical
    rw [comp_def, markOver_spanComp, markOver_delta]
    simp only [markOver_delta, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) fun t _ ht => by simp [Ne.symm ht],
        markOver_mul]
      simp
    · exact (Finset.sum_eq_zero fun t _ => by
        by_cases hst : s = t
        · subst hst; simp [h]
        · simp [hst]).symm

/-- **`δ` is a ring homomorphism** `A(G; S) → End_Ω(S)` (IV (8.11)). -/
def deltaRingHom (S : Action FintypeCat.{u} G) :
    BurnsideOver G S.V →+* End (⟨S⟩ : BurnsideCat.{u, u} G) where
  toFun a := End.of (delta S a)
  map_one' := End.ext delta_one
  map_mul' a b := End.ext (by
    change delta S (a * b) = delta S b ≫ delta S a
    rw [mul_comm, delta_mul])
  map_zero' := End.ext (map_zero (delta S))
  map_add' a b := End.ext (map_add (delta S) a b)

end BurnsideCat

variable (G) in
/-- **The universal Green functor** `S ↦ A(G; S)` (IV (8.10)), the product being the fibre
product over `S`. -/
def burnsideGreen : GreenFunctor.{u, u, u} G where
  toMackeyFunctor := burnsideMackey G
  pairing :=
    { mul := fun _ => mulHom
      pull_mul := fun f x y => pull_mul (toHom f) x y
      mul_push := fun f x y => mul_push (toHom f) x y
      push_mul := fun f x y => push_mul (toHom f) x y }
  one S := (1 : BurnsideOver G S.V)
  mul_assoc S x y z := mul_assoc (G := BurnsideOver G S.V) x y z
  one_mul S x := one_mul (M := BurnsideOver G S.V) x
  mul_one S x := mul_one (M := BurnsideOver G S.V) x
  pull_one f := pull_one (toHom f)

namespace MackeyFunctor

open BurnsideCat

variable (M : MackeyFunctor.{u, v, u} G)

/-- The action `[f : X → S] · m = f_* f^* m` of `A(G; S)` on `M(S)` through `δ` (IV, p. 277). -/
def burnsideAct (S : Action FintypeCat.{u} G) :
    BurnsideOver G S.V →+ (M.obj S →+ M.obj S) :=
  M.spanAct.comp (delta S)

lemma burnsideAct_classOver {S Y : Action FintypeCat.{u} G} (φ : Y ⟶ S) :
    M.burnsideAct S (classOver Y.V (toHom φ)) = (M.push φ).comp (M.pull φ) := by
  rw [burnsideAct, AddMonoidHom.comp_apply, delta_classOver, spanAct_classOver]

/-- To prove an additive identity in `a ∈ A(G; S)`, it suffices to treat the classes of the
representative `G`-sets `G/L → S`. -/
lemma induction_classOver {S : Action FintypeCat.{u} G} {N : Type*} [AddCommGroup N]
    {F₁ F₂ : BurnsideOver G S.V →+ N}
    (h : ∀ (Y : Action FintypeCat.{u} G) (φ : Y ⟶ S), F₁ (classOver Y.V (toHom φ)) =
      F₂ (classOver Y.V (toHom φ))) : F₁ = F₂ :=
  addHom_ext fun o => by rw [basisElt_eq_classOver1]; exact h _ _

/-- **Every Mackey functor is a module over the universal Green functor** (IV (8.12)), through
`δ`. -/
def burnsideModule (M : MackeyFunctor.{u, u, u} G) : GreenModule (burnsideGreen G) M where
  act :=
    { mul := M.burnsideAct
      pull_mul := fun {S T} f x y => by
        change M.pull f (M.burnsideAct T x y) =
          M.burnsideAct S (BurnsideOver.pull (toHom f) x) (M.pull f y)
        have := induction_classOver (F₁ := (AddMonoidHom.eval y).comp
            ((AddMonoidHom.compHom (M.pull f)).comp (M.burnsideAct T)))
          (F₂ := (AddMonoidHom.eval (M.pull f y)).comp ((M.burnsideAct S).comp
            (BurnsideOver.pull (toHom f)))) fun Y φ => by
          change M.pull f (M.burnsideAct T (classOver Y.V (toHom φ)) y) =
            M.burnsideAct S (BurnsideOver.pull (toHom f) (classOver Y.V (toHom φ))) (M.pull f y)
          rw [pull_classOver_pullback, burnsideAct_classOver, burnsideAct_classOver]
          have hmk := DFunLike.congr_fun (M.mackey (IsPullback.of_hasPullback f φ))
            (M.pull φ y)
          simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk ⊢
          rw [← hmk, ← pull_comp_apply, ← pull_comp_apply, pullback.condition]
        exact DFunLike.congr_fun this x
      mul_push := fun {S T} f x y => by
        change M.burnsideAct T x (M.push f y) =
          M.push f (M.burnsideAct S (BurnsideOver.pull (toHom f) x) y)
        have := induction_classOver (F₁ := (AddMonoidHom.eval (M.push f y)).comp
            (M.burnsideAct T))
          (F₂ := (AddMonoidHom.eval y).comp ((AddMonoidHom.compHom (M.push f)).comp
            ((M.burnsideAct S).comp (BurnsideOver.pull (toHom f))))) fun Y φ => by
          change M.burnsideAct T (classOver Y.V (toHom φ)) (M.push f y) =
            M.push f (M.burnsideAct S (BurnsideOver.pull (toHom f) (classOver Y.V (toHom φ))) y)
          rw [pull_classOver_pullback, burnsideAct_classOver, burnsideAct_classOver]
          have hmk := DFunLike.congr_fun (M.mackey (IsPullback.of_hasPullback f φ).flip) y
          simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk ⊢
          rw [← hmk, ← push_comp_apply, ← push_comp_apply, pullback.condition]
        exact DFunLike.congr_fun this x
      push_mul := fun {S T} f x y => by
        change M.burnsideAct T (BurnsideOver.push (toHom f) x) y =
          M.push f (M.burnsideAct S x (M.pull f y))
        have := induction_classOver (F₁ := (AddMonoidHom.eval y).comp
            ((M.burnsideAct T).comp (BurnsideOver.push (toHom f))))
          (F₂ := (AddMonoidHom.eval (M.pull f y)).comp ((AddMonoidHom.compHom (M.push f)).comp
            (M.burnsideAct S))) fun Y φ => by
          change M.burnsideAct T (BurnsideOver.push (toHom f) (classOver Y.V (toHom φ))) y =
            M.push f (M.burnsideAct S (classOver Y.V (toHom φ)) (M.pull f y))
          rw [push_classOver, show (toHom f).comp (toHom φ) = toHom (φ ≫ f) from rfl,
            burnsideAct_classOver, burnsideAct_classOver]
          simp only [AddMonoidHom.coe_comp, Function.comp_apply, push_comp_apply,
            pull_comp_apply]
        exact DFunLike.congr_fun this x }
  one_act S m := by
    change M.spanAct (delta S 1) m = m
    rw [delta_one]
    exact DFunLike.congr_fun M.spanAct_spanId m
  mul_act S a b m :=
    (congrArg (fun d => M.spanAct d m) (delta_mul (S := S) a b)).trans
      (DFunLike.congr_fun (M.spanAct_spanComp _ _) m)

end MackeyFunctor

namespace GreenFunctor

open BurnsideCat MackeyFunctor

variable (U : GreenFunctor.{u, u, u} G)

/-- **The maps `h_S : A(G; S) → U(S)`** (IV, p. 277): `h_S(a) = U(δ a)(1_S)`, so
`h_S[f : X → S] = f_*(1_X)`. -/
def unitMap (S : Action FintypeCat.{u} G) : BurnsideOver G S.V →+ U.obj S :=
  (AddMonoidHom.eval (U.one S)).comp (U.toMackeyFunctor.burnsideAct S)

lemma unitMap_classOver {S Y : Action FintypeCat.{u} G} (φ : Y ⟶ S) :
    U.unitMap S (classOver Y.V (toHom φ)) = U.push φ (U.one Y) := by
  change U.toMackeyFunctor.burnsideAct S (classOver Y.V (toHom φ)) (U.one S) = _
  rw [burnsideAct_classOver]
  change U.push φ (U.pull φ (U.one S)) = _
  rw [U.pull_one]

/-- The action of `A(G; S)` on `U(S)` through `δ` is multiplication by `h_S`. -/
lemma burnsideAct_eq_mul (S : Action FintypeCat.{u} G) (a : BurnsideOver G S.V) (x : U.obj S) :
    U.toMackeyFunctor.burnsideAct S a x = U.pairing.mul S (U.unitMap S a) x := by
  have := induction_classOver (F₁ := (AddMonoidHom.eval x).comp
      (U.toMackeyFunctor.burnsideAct S))
    (F₂ := (AddMonoidHom.flip (U.pairing.mul S) x).comp (U.unitMap S)) fun Y φ => by
      change U.toMackeyFunctor.burnsideAct S (classOver Y.V (toHom φ)) x =
        U.pairing.mul S (U.unitMap S (classOver Y.V (toHom φ))) x
      rw [unitMap_classOver, burnsideAct_classOver, U.pairing.push_mul, U.one_mul]
      rfl
  exact DFunLike.congr_fun this a

/-- **`h_S` is a ring homomorphism** (IV (8.13)): `h(a b) = h(a) h(b)`. -/
theorem unitMap_mul (S : Action FintypeCat.{u} G) (a b : BurnsideOver G S.V) :
    U.unitMap S (a * b) = U.pairing.mul S (U.unitMap S a) (U.unitMap S b) := by
  change U.toMackeyFunctor.burnsideAct S (a * b) (U.one S) = _
  rw [← burnsideAct_eq_mul]
  exact (burnsideModule U.toMackeyFunctor).mul_act S a b (U.one S)

theorem unitMap_one (S : Action FintypeCat.{u} G) : U.unitMap S 1 = U.one S :=
  (burnsideModule U.toMackeyFunctor).one_act S (U.one S)

/-- **`h` is natural for push-forwards** (IV (8.13)). -/
theorem push_unitMap {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (a : BurnsideOver G S.V) :
    U.push f (U.unitMap S a) = U.unitMap T (BurnsideOver.push (toHom f) a) := by
  have := induction_classOver (F₁ := (U.push f).comp (U.unitMap S))
    (F₂ := (U.unitMap T).comp (BurnsideOver.push (toHom f))) fun Y φ => by
      change U.push f (U.unitMap S (classOver Y.V (toHom φ))) =
        U.unitMap T (BurnsideOver.push (toHom f) (classOver Y.V (toHom φ)))
      rw [push_classOver, show (toHom f).comp (toHom φ) = toHom (φ ≫ f) from rfl,
        unitMap_classOver, unitMap_classOver, push_comp_apply]
  exact DFunLike.congr_fun this a

/-- **`h` is natural for pullbacks** (IV (8.13)). -/
theorem pull_unitMap {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (a : BurnsideOver G T.V) :
    U.pull f (U.unitMap T a) = U.unitMap S (BurnsideOver.pull (toHom f) a) := by
  have := induction_classOver (F₁ := (U.pull f).comp (U.unitMap T))
    (F₂ := (U.unitMap S).comp (BurnsideOver.pull (toHom f))) fun Y φ => by
      change U.pull f (U.unitMap T (classOver Y.V (toHom φ))) =
        U.unitMap S (BurnsideOver.pull (toHom f) (classOver Y.V (toHom φ)))
      rw [pull_classOver_pullback, unitMap_classOver, unitMap_classOver]
      have hmk := DFunLike.congr_fun (U.mackey (IsPullback.of_hasPullback f φ)) (U.one Y)
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hmk
      rw [← hmk, U.pull_one]
  exact DFunLike.congr_fun this a

end GreenFunctor

end TopComb
