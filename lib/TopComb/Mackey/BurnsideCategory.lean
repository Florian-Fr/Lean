module

public import TopComb.BurnsideRing.Over
public import TopComb.Mackey.OrbitFunctions
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# The Burnside category `Ω(G)` of a finite group

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §8, pp. 271–274, for a finite group
`G`. The objects are the finite `G`-sets (the book takes the homogeneous spaces `G/H`; the full
subcategory on them is the book's category), the morphisms `S → T` are the elements of the
Burnside group `A(G; S × T)` of finite `G`-sets over `S × T` (`TopComb.BurnsideOver`), that is,
formal differences of spans `S ← Y → T`.

* `BurnsideOver.spanComp`: the composition (8.1), `a ∘ b = pr₁₃_*(pr₁₂^* a · pr₂₃^* b)`
  (the description (8.3)), with `markOver_spanComp`:
  `φ_(K, (s, u))(a ∘ b) = Σ_t φ_(K, (s, t))(a) φ_(K, (t, u))(b)`; on classes of spans it is the
  pullback (8.2) (`spanComp_classOver`).
* `BurnsideCat G`: the category `Ω(G)` (p. 273), preadditive (`instPreadditive`).
* `ordinary f`, `transfer f` (8.5)–(8.7): the spans `S = S → T` and `T ← S = S`; the functors
  `ordinaryFunctor : Action FintypeCat G ⥤ Ω(G)` and `transferFunctor : (Action FintypeCat G)ᵒᵖ ⥤
  Ω(G)`; the class of a span `S ← Y → T` is `transfer α ≫ ordinary β`
  (`classOver_eq_transfer_comp_ordinary`).
* `dual`, `dualFunctor`: the duality `Ω(G) ≅ Ω(G)ᵒᵖ` (8.8).
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction

namespace TopComb

namespace BurnsideOver

variable {G : Type*} [Group G]

/-! ### Counting with sums -/

section Sum

variable {Y X : Type*} [MulAction G Y] [Fintype Y]

open scoped Classical in
/-- A count as a sum over the points. -/
lemma count_eq_sum (K : Subgroup G) (f : Y → X) (x : X) :
    count K f x = ∑ y, if y ∈ fixedPointsSet K Y ∧ f y = x then 1 else 0 := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

end Sum

/-! ### Composition of spans -/

section Spans

variable {S T U V : Type*} [MulAction G S] [MulAction G T] [MulAction G U] [MulAction G V]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]

/-- The `G`-map `(α, β) : A → S × T`. -/
def pairHom {A : Type*} [MulAction G A] (α : A →[G] S) (β : A →[G] T) : A →[G] S × T :=
  ⟨fun a => (α a, β a), fun g a => Prod.ext (map_smul α g a) (map_smul β g a)⟩

omit [Fintype S] [Fintype T] in
@[simp] lemma pairHom_apply {A : Type*} [MulAction G A] (α : A →[G] S) (β : A →[G] T) (a : A) :
    pairHom α β a = (α a, β a) := rfl

/-- The projection `S × T × U → S × T`. -/
def pr₁₂ : S × T × U →[G] S × T := ⟨fun y => (y.1, y.2.1), fun _ _ => rfl⟩
/-- The projection `S × T × U → T × U`. -/
def pr₂₃ : S × T × U →[G] T × U := ⟨fun y => y.2, fun _ _ => rfl⟩
/-- The projection `S × T × U → S × U`. -/
def pr₁₃ : S × T × U →[G] S × U := ⟨fun y => (y.1, y.2.2), fun _ _ => rfl⟩

/-- **The composition of spans** (IV (8.1), (8.3)): `a ∘ b = pr₁₃_*(pr₁₂^* a · pr₂₃^* b)` for
`a ∈ A(G; S × T)`, `b ∈ A(G; T × U)`. -/
def spanComp [Finite G] (a : BurnsideOver G (S × T)) (b : BurnsideOver G (T × U)) :
    BurnsideOver G (S × U) :=
  push (pr₁₃ (G := G) (S := S) (T := T) (U := U))
    (pull (pr₁₂ (G := G) (S := S) (T := T) (U := U)) a *
      pull (pr₂₃ (G := G) (S := S) (T := T) (U := U)) b)

lemma mem_fixedPointsSet_prod {A B : Type*} [MulAction G A] [MulAction G B] {K : Subgroup G}
    {a : A} {b : B} : (a, b) ∈ fixedPointsSet K (A × B) ↔
      a ∈ fixedPointsSet K A ∧ b ∈ fixedPointsSet K B := by
  simp only [mem_fixedPointsSet_iff', Prod.smul_mk, Prod.mk.injEq]
  exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩,
    fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

variable [Finite G]

/-- **The marks of a composite**: `φ_(K, (s, u))(a ∘ b) = Σ_t φ_(K, (s, t))(a) · φ_(K, (t, u))(b)`,
a product of matrices. -/
theorem markOver_spanComp (K : Subgroup G) (s : S) (u : U) (a : BurnsideOver G (S × T))
    (b : BurnsideOver G (T × U)) :
    markOver K (s, u) (spanComp a b) = ∑ t, markOver K (s, t) a * markOver K (t, u) b := by
  classical
  rw [spanComp, markOver_push]
  refine Finset.sum_bij (fun y _ => y.2.1) (fun _ _ => Finset.mem_univ _)
    (fun y hy y' hy' h => ?_) (fun t _ => ⟨(s, t, u), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun y hy => ?_)
  · have e := (Finset.mem_filter.mp hy).2
    have e' := (Finset.mem_filter.mp hy').2
    obtain ⟨s₁, t₁, u₁⟩ := y
    obtain ⟨s₂, t₂, u₂⟩ := y'
    change (s₁, u₁) = (s, u) at e
    change (s₂, u₂) = (s, u) at e'
    simp only [Prod.mk.injEq] at e e' h ⊢
    exact ⟨e.1.trans e'.1.symm, h, e.2.trans e'.2.symm⟩
  have e := (Finset.mem_filter.mp hy).2
  obtain ⟨s', t, u'⟩ := y
  change (s', u') = (s, u) at e
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  show _ = markOver K (s, t) a * markOver K (t, u) b
  by_cases h : (s, t, u) ∈ fixedPointsSet K (S × T × U)
  · rw [markOver_mul, markOver_pull _ K h, markOver_pull _ K h]
    rfl
  · rw [markOver_eq_zero K h]
    rw [mem_fixedPointsSet_prod, mem_fixedPointsSet_prod, not_and_or, not_and_or] at h
    rcases h with h | h | h
    · rw [markOver_eq_zero K (by rw [mem_fixedPointsSet_prod]; exact fun h' => h h'.1),
        zero_mul]
    · rw [markOver_eq_zero K (by rw [mem_fixedPointsSet_prod]; exact fun h' => h h'.2),
        zero_mul]
    · rw [markOver_eq_zero K (x := (t, u))
        (by rw [mem_fixedPointsSet_prod]; exact fun h' => h h'.2),
        mul_zero]

/-- The composition is additive in the first variable. -/
theorem spanComp_add_left (a a' : BurnsideOver G (S × T)) (b : BurnsideOver G (T × U)) :
    spanComp (a + a') b = spanComp a b + spanComp a' b := by
  simp only [spanComp, map_add, add_mul]

/-- The composition is additive in the second variable. -/
theorem spanComp_add_right (a : BurnsideOver G (S × T)) (b b' : BurnsideOver G (T × U)) :
    spanComp a (b + b') = spanComp a b + spanComp a b' := by
  simp only [spanComp, map_add, mul_add]

/-- The composition is associative. -/
theorem spanComp_assoc (a : BurnsideOver G (S × T)) (b : BurnsideOver G (T × U))
    (c : BurnsideOver G (U × V)) : spanComp (spanComp a b) c = spanComp a (spanComp b c) :=
  ext_markOver fun K ⟨s, v⟩ => by
    simp only [markOver_spanComp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The diagonal `S → S × S`. -/
def diag : S →[G] S × S := ⟨fun s => (s, s), fun _ _ => rfl⟩

/-- The identity morphism of `S`: the class of the diagonal `S → S × S`. -/
def spanId : BurnsideOver G (S × S) := classOver S diag

omit [Finite G] in
open scoped Classical in
theorem markOver_spanId (K : Subgroup G) {s : S} (hs : s ∈ fixedPointsSet K S) (s' : S) :
    markOver K (s, s') (spanId : BurnsideOver G (S × S)) = if s = s' then 1 else 0 := by
  rw [spanId, markOver_classOver, count]
  split_ifs with h
  · subst h
    rw [Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun y y' => Subtype.ext (congrArg Prod.fst (y.2.2.trans y'.2.2.symm))⟩,
      ⟨⟨s, hs, rfl⟩⟩⟩
  · rw [Nat.cast_eq_zero, Nat.card_eq_zero]
    left
    exact ⟨fun y => h ((congrArg Prod.fst y.2.2).symm.trans (congrArg Prod.snd y.2.2))⟩

theorem spanId_spanComp (a : BurnsideOver G (S × T)) : spanComp spanId a = a :=
  ext_markOver fun K ⟨s, t⟩ => by
    classical
    rw [markOver_spanComp]
    by_cases hs : s ∈ fixedPointsSet K S
    · simp only [markOver_spanId K hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · rw [markOver_eq_zero K (x := (s, t)) (by rw [mem_fixedPointsSet_prod]; exact fun h => hs h.1)]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [markOver_eq_zero K (x := (s, s'))
          (by rw [mem_fixedPointsSet_prod]; exact fun h => hs h.1),
        zero_mul]

theorem spanComp_spanId (a : BurnsideOver G (S × T)) : spanComp a spanId = a :=
  ext_markOver fun K ⟨s, t⟩ => by
    classical
    rw [markOver_spanComp]
    by_cases ht : t ∈ fixedPointsSet K T
    · have : ∀ t', markOver K (t', t) (spanId : BurnsideOver G (T × T)) =
          if t' = t then 1 else 0 := fun t' => by
        by_cases ht' : t' ∈ fixedPointsSet K T
        · exact markOver_spanId K ht' t
        · have hne : t' ≠ t := fun h => ht' (h ▸ ht)
          rw [markOver_eq_zero K (by rw [mem_fixedPointsSet_prod]; exact fun h => ht' h.1)]
          simp [hne]
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [markOver_eq_zero K (x := (s, t)) (by rw [mem_fixedPointsSet_prod]; exact fun h => ht h.2)]
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [markOver_eq_zero K (x := (t', t))
          (by rw [mem_fixedPointsSet_prod]; exact fun h => ht h.2),
        mul_zero]

/-- **The composite of two spans is the pullback** (IV (8.2)): for spans `S ← A → T` and
`T ← B → U`, the composite is the span `S ← A ×_T B → U`. -/
theorem spanComp_classOver {A B : Type*} [MulAction G A] [MulAction G B] [Finite A] [Finite B]
    (α : A →[G] S) (β : A →[G] T) (β' : B →[G] T) (γ : B →[G] U) :
    spanComp (classOver A (pairHom α β)) (classOver B (pairHom β' γ)) =
      classOver (FibProd β β') (pairHom (α.comp (FibProd.fstHom β β'))
        (γ.comp (FibProd.sndHom β β'))) :=
  ext_markOver fun K ⟨s, u⟩ => by
    simp only [markOver_spanComp, markOver_classOver, count, ← Nat.cast_mul, ← Nat.cast_sum]
    congr 1
    simp only [← Nat.card_prod]
    rw [← Nat.card_sigma]
    refine Nat.card_congr
      { invFun := fun z => ⟨β z.1.fst,
          ⟨z.1.fst, (FibProd.mem_fixedPointsSet_iff.mp z.2.1).1, by
            have h := Prod.mk.inj z.2.2
            exact Prod.ext h.1 rfl⟩,
          ⟨z.1.snd, (FibProd.mem_fixedPointsSet_iff.mp z.2.1).2, by
            have h := Prod.mk.inj z.2.2
            exact Prod.ext z.1.eq.symm h.2⟩⟩
        toFun := fun w => ⟨⟨w.2.1.1, w.2.2.1, by
            have h1 := Prod.mk.inj w.2.1.2.2
            have h2 := Prod.mk.inj w.2.2.2.2
            exact h1.2.trans h2.1.symm⟩,
          FibProd.mem_fixedPointsSet_iff.mpr ⟨w.2.1.2.1, w.2.2.2.1⟩, by
            have h1 := Prod.mk.inj w.2.1.2.2
            have h2 := Prod.mk.inj w.2.2.2.2
            exact Prod.ext h1.1 h2.2⟩
        right_inv := fun _ => rfl
        left_inv := fun w => by
          obtain ⟨t, ⟨a, ha⟩, ⟨b, hb⟩⟩ := w
          obtain rfl : β a = t := (Prod.mk.inj ha.2).2
          rfl }

/-- The swap `S × T → T × S`. -/
def swap : S × T →[G] T × S := ⟨fun y => (y.2, y.1), fun _ _ => rfl⟩

/-- **The duality** (IV (8.8)): `A(G; S × T) → A(G; T × S)`, reading a span backwards. -/
def dual : BurnsideOver G (S × T) →+ BurnsideOver G (T × S) :=
  push (swap (G := G) (S := S) (T := T))

theorem markOver_dual (K : Subgroup G) (t : T) (s : S) (a : BurnsideOver G (S × T)) :
    markOver K (t, s) (dual a) = markOver K (s, t) a := by
  classical
  rw [dual, markOver_push]
  refine (Finset.sum_eq_single_of_mem (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    fun y hy hne => absurd ?_ hne)
  obtain ⟨s', t'⟩ := y
  have e : (t', s') = (t, s) := (Finset.mem_filter.mp hy).2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rfl

theorem dual_dual (a : BurnsideOver G (S × T)) : dual (dual a) = a :=
  ext_markOver fun K ⟨s, t⟩ => by rw [markOver_dual, markOver_dual]

theorem dual_spanComp (a : BurnsideOver G (S × T)) (b : BurnsideOver G (T × U)) :
    dual (spanComp a b) = spanComp (dual b) (dual a) :=
  ext_markOver fun K ⟨u, s⟩ => by
    simp only [markOver_dual, markOver_spanComp]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Finite G] in
open scoped Classical in
theorem markOver_spanId' (K : Subgroup G) (s s' : S) :
    markOver K (s, s') (spanId : BurnsideOver G (S × S)) =
      if s = s' ∧ s ∈ fixedPointsSet K S then 1 else 0 := by
  by_cases hs : s ∈ fixedPointsSet K S
  · rw [markOver_spanId K hs]
    simp [hs]
  · rw [markOver_eq_zero K (by rw [mem_fixedPointsSet_prod]; exact fun h => hs h.1)]
    simp [hs]

theorem dual_spanId : dual (spanId : BurnsideOver G (S × S)) = spanId :=
  ext_markOver fun K ⟨s, s'⟩ => by
    classical
    rw [markOver_dual, markOver_spanId', markOver_spanId']
    by_cases h : s = s'
    · subst h
      rfl
    · have h1 : ¬ (s' = s ∧ s' ∈ fixedPointsSet K S) := fun h' => h h'.1.symm
      have h2 : ¬ (s = s' ∧ s ∈ fixedPointsSet K S) := fun h' => h h'.1
      simp only [h1, h2, ite_false]

end Spans

/-! ### Spans with one leg the identity -/

section Graph

variable {S T Y : Type*} [MulAction G S] [MulAction G T] [MulAction G Y]

open scoped Classical in
lemma count_pairHom_id (K : Subgroup G) (β : S →[G] T) (s : S) (t : T) :
    count K (pairHom (MulActionHom.id G) β) (s, t) =
      if s ∈ fixedPointsSet K S ∧ β s = t then 1 else 0 := by
  rw [count]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun y y' => Subtype.ext ((Prod.mk.inj y.2.2).1.trans (Prod.mk.inj y'.2.2).1.symm)⟩,
      ⟨⟨s, h.1, Prod.ext rfl h.2⟩⟩⟩
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun y => h ?_⟩
    obtain ⟨y, hy, e⟩ := y
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hy, rfl⟩

open scoped Classical in
lemma count_pairHom_id' (K : Subgroup G) (α : S →[G] T) (t : T) (s : S) :
    count K (pairHom α (MulActionHom.id G)) (t, s) =
      if s ∈ fixedPointsSet K S ∧ α s = t then 1 else 0 := by
  rw [count]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun y y' => Subtype.ext ((Prod.mk.inj y.2.2).2.trans (Prod.mk.inj y'.2.2).2.symm)⟩,
      ⟨⟨s, h.1, Prod.ext h.2 rfl⟩⟩⟩
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun y => h ?_⟩
    obtain ⟨y, hy, e⟩ := y
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hy, rfl⟩

end Graph

end BurnsideOver

/-! ### The category `Ω(G)` -/

universe u w

variable (G : Type u) [Group G]

/-- The **Burnside category** `Ω(G)` of a finite group `G` (tom Dieck, IV §8, p. 273): objects are
the finite `G`-sets, morphisms `S → T` are the elements of `A(G; S × T)` (formal differences of
spans `S ← Y → T`), composition is the pullback of spans (8.1)–(8.3). -/
structure BurnsideCat : Type (max u (w + 1)) where
  /-- The underlying finite `G`-set. -/
  obj : Action FintypeCat.{w} G

namespace BurnsideCat

open BurnsideOver

attribute [local instance] FintypeCat.fintype

variable {G} [Finite G]

instance : Category (BurnsideCat.{u, w} G) where
  Hom S T := BurnsideOver G (S.obj.V × T.obj.V)
  id _ := spanId
  comp a b := spanComp a b
  id_comp a := spanId_spanComp a
  comp_id a := spanComp_spanId a
  assoc a b c := spanComp_assoc a b c

lemma comp_def {S T U : BurnsideCat.{u, w} G} (a : S ⟶ T) (b : T ⟶ U) :
    a ≫ b = spanComp (G := G) a b := rfl

lemma id_def (S : BurnsideCat.{u, w} G) :
    𝟙 S = (spanId : BurnsideOver G (S.obj.V × S.obj.V)) := rfl

/-- `Ω(G)` is preadditive: composition is bilinear (IV (8.1)). -/
instance instPreadditive : Preadditive (BurnsideCat.{u, w} G) where
  homGroup S T := (inferInstance : AddCommGroup (BurnsideOver G (S.obj.V × T.obj.V)))
  add_comp _ _ _ f f' g := spanComp_add_left f f' g
  comp_add _ _ _ f g g' := spanComp_add_right f g g'

/-! ### Ordinary and transfer morphisms (8.5)–(8.7) -/

variable {S T U : Action FintypeCat.{w} G}

/-- The `G`-map underlying a morphism of finite `G`-sets. -/
abbrev toHom (f : S ⟶ T) : S.V →[G] T.V := MackeyFunctor.toMulActionHom G f

omit [Finite G] in
lemma toHom_comp_apply {U : Action FintypeCat.{w} G} (f : S ⟶ T) (g : T ⟶ U) (s : S.V) :
    toHom (f ≫ g) s = toHom g (toHom f s) := rfl

omit [Finite G] in
lemma toHom_id_apply (s : S.V) : toHom (𝟙 S) s = s := rfl

/-- **The ordinary morphism** (IV (8.6)) `⟨S⟩ → ⟨T⟩` of a `G`-map `f : S → T`: the span
`S = S → T`. -/
def ordinary (f : S ⟶ T) : (⟨S⟩ : BurnsideCat.{u, w} G) ⟶ ⟨T⟩ :=
  classOver S.V (pairHom (MulActionHom.id G) (toHom f))

/-- **The transfer morphism** `f^! : ⟨T⟩ → ⟨S⟩` (IV (8.5), (8.7)) of a `G`-map `f : S → T`: the
span `T ← S = S`. -/
def transfer (f : S ⟶ T) : (⟨T⟩ : BurnsideCat.{u, w} G) ⟶ ⟨S⟩ :=
  classOver S.V (pairHom (toHom f) (MulActionHom.id G))

open scoped Classical in
lemma markOver_ordinary (f : S ⟶ T) (K : Subgroup G) (s : S.V) (t : T.V) :
    markOver K (s, t) (ordinary f : BurnsideOver G (S.V × T.V)) =
      if s ∈ fixedPointsSet K S.V ∧ toHom f s = t then 1 else 0 := by
  rw [ordinary, markOver_classOver, count_pairHom_id]
  split_ifs <;> rfl

open scoped Classical in
lemma markOver_transfer (f : S ⟶ T) (K : Subgroup G) (t : T.V) (s : S.V) :
    markOver K (t, s) (transfer f : BurnsideOver G (T.V × S.V)) =
      if s ∈ fixedPointsSet K S.V ∧ toHom f s = t then 1 else 0 := by
  rw [transfer, markOver_classOver, count_pairHom_id']
  split_ifs <;> rfl

omit [Finite G] in
lemma mem_fixedPointsSet_map (f : S ⟶ T) {K : Subgroup G} {s : S.V}
    (hs : s ∈ fixedPointsSet K S.V) : toHom f s ∈ fixedPointsSet K T.V := fun k hk => by
  rw [← map_smul, hs k hk]

theorem transfer_eq_dual (f : S ⟶ T) :
    transfer f = dual (G := G) (ordinary f : BurnsideOver G (S.V × T.V)) :=
  ext_markOver fun K ⟨t, s⟩ => by rw [markOver_dual, markOver_transfer, markOver_ordinary]

theorem ordinary_id : ordinary (𝟙 S) = 𝟙 (⟨S⟩ : BurnsideCat.{u, w} G) :=
  ext_markOver fun K ⟨s, s'⟩ => by
    classical
    rw [id_def, markOver_spanId', markOver_ordinary, toHom_id_apply]
    by_cases h : s = s'
    · subst h
      simp
    · have h1 : ¬ (s ∈ fixedPointsSet K S.V ∧ s = s') := fun h' => h h'.2
      have h2 : ¬ (s = s' ∧ s ∈ fixedPointsSet K S.V) := fun h' => h h'.1
      simp only [h1, h2, ite_false]

theorem ordinary_comp (f : S ⟶ T) (g : T ⟶ U) :
    ordinary (f ≫ g) = ordinary f ≫ ordinary g :=
  ext_markOver fun K ⟨s, u⟩ => by
    classical
    rw [comp_def, markOver_spanComp, markOver_ordinary]
    simp only [markOver_ordinary, toHom_comp_apply]
    by_cases hs : s ∈ fixedPointsSet K S.V
    · have hfs := mem_fixedPointsSet_map f hs
      simp only [hs, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, hfs]
    · simp [hs]

theorem transfer_id : transfer (𝟙 S) = 𝟙 (⟨S⟩ : BurnsideCat.{u, w} G) := by
  rw [transfer_eq_dual, ordinary_id, id_def, dual_spanId]

theorem transfer_comp (f : S ⟶ T) (g : T ⟶ U) :
    transfer (f ≫ g) = transfer g ≫ transfer f := by
  rw [transfer_eq_dual, transfer_eq_dual, transfer_eq_dual, ordinary_comp, comp_def, comp_def,
    dual_spanComp]

variable (G)

/-- **Ordinary morphisms** (IV (8.6)): the covariant functor from finite `G`-sets to `Ω(G)`. -/
def ordinaryFunctor : Action FintypeCat.{w} G ⥤ BurnsideCat.{u, w} G where
  obj S := ⟨S⟩
  map f := ordinary f
  map_id _ := ordinary_id
  map_comp f g := ordinary_comp f g

/-- **Transfer morphisms** (IV (8.5), (8.7)): the contravariant functor from finite `G`-sets to
`Ω(G)`. -/
def transferFunctor : (Action FintypeCat.{w} G)ᵒᵖ ⥤ BurnsideCat.{u, w} G where
  obj S := ⟨S.unop⟩
  map f := transfer f.unop
  map_id _ := transfer_id
  map_comp f g := transfer_comp g.unop f.unop

variable {G}

/-- **Every span is a transfer followed by an ordinary morphism** (IV (8.5), (8.6), p. 273): the
class of `S ←α Y →β T` is `α^! ≫ β`. -/
theorem classOver_eq_transfer_comp_ordinary {Y : Action FintypeCat.{w} G} (α : Y ⟶ S)
    (β : Y ⟶ T) :
    (classOver Y.V (pairHom (toHom α) (toHom β)) : (⟨S⟩ : BurnsideCat.{u, w} G) ⟶ ⟨T⟩) =
      transfer α ≫ ordinary β :=
  ext_markOver fun K ⟨s, t⟩ => by
    classical
    rw [comp_def, markOver_spanComp, markOver_classOver, count_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [markOver_transfer, markOver_ordinary]
    by_cases hy : y ∈ fixedPointsSet K Y.V
    · by_cases h1 : toHom α y = s
      · by_cases h2 : toHom β y = t
        · simp [hy, h1, h2]
        · simp [hy, h1, h2]
      · simp [hy, h1]
    · simp [hy]

/-! ### The duality (8.8) -/

variable (G)

/-- **The duality** `Ω(G) → Ω(G)ᵒᵖ` (IV (8.8)): the identity on objects, reading spans
backwards on morphisms. -/
def dualFunctor : BurnsideCat.{u, w} G ⥤ (BurnsideCat.{u, w} G)ᵒᵖ where
  obj S := Opposite.op S
  map a := (dual (G := G) a : _ ⟶ _).op
  map_id S := congrArg Quiver.Hom.op (dual_spanId (S := S.obj.V))
  map_comp a b := congrArg Quiver.Hom.op (dual_spanComp a b)

variable {G} in
@[simp] lemma dualFunctor_map {S T : BurnsideCat.{u, w} G} (a : S ⟶ T) :
    (dualFunctor G).map a = Quiver.Hom.op (show T ⟶ S from dual (G := G) a) := rfl

/-- The duality is its own inverse (so `dualFunctor` is an isomorphism of categories
`Ω(G) ≅ Ω(G)ᵒᵖ`, the identity on objects). -/
theorem dualFunctor_map_map {S T : BurnsideCat.{u, w} G} (a : S ⟶ T) :
    ((dualFunctor G).map ((dualFunctor G).map a).unop).unop = a :=
  dual_dual (G := G) a

end BurnsideCat

end TopComb
