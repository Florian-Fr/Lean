module

public import TopComb.EquivariantComparison.FreeWhitehead
public import TopComb.GCW.SimplicialAction
public import TopComb.Index.JoinAction
public import TopComb.Nerve.UpperFiber
public import Mathlib.Algebra.Order.Group.Action.Synonym

/-!
# Equivariant fiber lemmas for free actions on posets

A group `G` acts on a poset `P` by order automorphisms, freely in the sense that `g • p ≤ p` holds
only for `g = 1`. Then `G` acts freely on the order complex of `P`, and the fiber lemma has an
equivariant form by the equivariant Whitehead theorem for free actions:

* `TopComb.nonempty_equivariantHomotopyEquiv_of_realizationMap`: an equivariant simplicial map of
  complexes with free actions that is a homotopy equivalence is an equivariant homotopy
  equivalence;
* `TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_ge`,
  `TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_le`: an equivariant monotone map with
  contractible upper (or lower) fibers induces an equivariant homotopy equivalence of order
  complexes;
* `TopComb.nonempty_equivariantHomotopyEquiv_face`: a complex and the order complex of its face
  poset are equivariantly homotopy equivalent;
* `TopComb.nonempty_equivariantHomotopyEquiv_join_below`,
  `TopComb.nonempty_equivariantHomotopyEquiv_join_above`: for finite `G`, the join `G * K` is
  equivariantly homotopy equivalent to the order complex of the face poset of `K` with the elements
  of `G` added as minimal elements, and with the elements of `G` added as maximal elements. For
  `G = ℤ/2` the join `G * K` is the suspension of `K`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

universe u

/-! ### Actions on order complexes -/

section Action

variable {G : Type*} [Group G] {P : Type*} [PartialOrder P] [MulAction G P]
  [CovariantClass G P (· • ·) (· ≤ ·)]

/-- An order automorphism of the action preserves `≤`. -/
theorem smul_le_smul_of_covariant (g : G) {p q : P} (h : p ≤ q) : g • p ≤ g • q :=
  CovariantClass.elim (μ := ((· • ·) : G → P → P)) (r := ((· ≤ ·) : P → P → Prop)) g h

variable (G P) in
/-- An action by order automorphisms is simplicial on the order complex. -/
theorem isSimplicialAction_orderComplex_of_covariant : (orderComplex P).IsSimplicialAction G where
  smul_mem g σ hσ := by
    rw [mem_orderComplex_iff] at hσ ⊢
    refine ⟨hσ.1.map, ?_⟩
    rw [Finset.coe_map]
    exact hσ.2.image_of_map_rel _ _ _ fun _ _ h => smul_le_smul_of_covariant g h

/-- If `g • p ≤ p` only for `g = 1`, only the unit maps a chain to itself. -/
theorem eq_one_of_map_eq_orderComplex (hP : ∀ (g : G) (p : P), g • p ≤ p → g = 1) (g : G)
    {c : Finset P} (hc : c ∈ orderComplex P)
    (h : c.map ⟨(g • ·), MulAction.injective g⟩ = c) : g = 1 := by
  rw [mem_orderComplex_iff] at hc
  obtain ⟨p, hp⟩ := hc.1
  have hgp : g • p ∈ c := by
    rw [← h]
    exact Finset.mem_map_of_mem _ hp
  rcases hc.2.total hgp hp with hle | hle
  · exact hP g p hle
  · have := smul_le_smul_of_covariant g⁻¹ hle
    rw [inv_smul_smul] at this
    exact inv_eq_one.1 (hP g⁻¹ p this)

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- Freeness is inherited by posets with an equivariant monotone map to a poset with a free
action. -/
theorem eq_one_of_smul_le_of_map {Q : Type*} [PartialOrder Q] [MulAction G Q]
    (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g = 1) (f : P →o Q)
    (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) (g : G) (p : P) (h : g • p ≤ p) : g = 1 :=
  hQ g (f p) (hf g p ▸ f.monotone h)

end Action

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.faceMulAction isSimplicialAction_orderComplex_of_covariant

section Face

variable {G : Type*} [Group G] {V : Type*} (K : AbstractSimplicialComplex V) [MulAction G V]
  [K.IsSimplicialAction G]

variable (G) in
/-- The action on the face poset of `K`, seen as a precomplex. -/
@[instance_reducible]
def faceMulActionPre : MulAction G (Face K.toPreAbstractSimplicialComplex) := K.faceMulAction G

attribute [local instance] faceMulActionPre

/-- The action on the face poset is by order automorphisms. -/
theorem covariantClass_face :
    CovariantClass G (Face K.toPreAbstractSimplicialComplex) (· • ·) (· ≤ ·) :=
  ⟨fun _ _ _ h => Finset.map_subset_map.mpr h⟩

variable {K} in
/-- If only the unit maps a face to itself, then `g • σ ≤ σ` only for `g = 1`. -/
theorem eq_one_of_smul_face_le
    (hK : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) (g : G)
    (σ : Face K.toPreAbstractSimplicialComplex) (h : g • σ ≤ σ) : g = 1 :=
  hK g σ.1 σ.2 (Finset.eq_of_subset_of_card_le h (Finset.card_map _).ge)

end Face

attribute [local instance] faceMulActionPre covariantClass_face

/-! ### Posets with an antichain added -/

/-- The elements of a type as an antichain. -/
def DiscretePoset (α : Type*) : Type _ := α

namespace DiscretePoset

variable {α : Type*}

instance : PartialOrder (DiscretePoset α) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h _ := h

instance [Finite α] : Finite (DiscretePoset α) := inferInstanceAs (Finite α)

instance {G : Type*} [Group G] [MulAction G α] : MulAction G (DiscretePoset α) :=
  inferInstanceAs (MulAction G α)

/-- The element of the antichain given by `a`. -/
def of (a : α) : DiscretePoset α := a

theorem le_iff {a b : DiscretePoset α} : a ≤ b ↔ a = b := Iff.rfl

instance {G : Type*} [Group G] [MulAction G α] :
    CovariantClass G (DiscretePoset α) (· • ·) (· ≤ ·) :=
  ⟨fun g _ _ h => congrArg (g • ·) h⟩

end DiscretePoset

section Lex

variable {G : Type*} [Group G] {P Q : Type*} [PartialOrder P] [PartialOrder Q] [MulAction G P]
  [MulAction G Q]

omit [PartialOrder P] [PartialOrder Q] in
theorem smul_toLex_inl (g : G) (p : P) :
    g • (toLex (Sum.inl p) : P ⊕ₗ Q) = toLex (Sum.inl (g • p)) := rfl

omit [PartialOrder P] [PartialOrder Q] in
theorem smul_toLex_inr (g : G) (q : Q) :
    g • (toLex (Sum.inr q) : P ⊕ₗ Q) = toLex (Sum.inr (g • q)) := rfl

instance [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] :
    CovariantClass G (P ⊕ₗ Q) (· • ·) (· ≤ ·) := by
  refine ⟨fun g x y h => ?_⟩
  obtain ⟨x, rfl⟩ := toLex.surjective x
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases x with x | x <;> rcases y with y | y
  · exact Sum.Lex.inl_le_inl_iff.2 (smul_le_smul_of_covariant g (Sum.Lex.inl_le_inl_iff.1 h))
  · exact Sum.Lex.inl_le_inr _ _
  · exact absurd h Sum.Lex.not_inr_le_inl
  · exact Sum.Lex.inr_le_inr_iff.2 (smul_le_smul_of_covariant g (Sum.Lex.inr_le_inr_iff.1 h))

/-- An ordinal sum of posets with free actions has a free action. -/
theorem eq_one_of_smul_le_lex (hP : ∀ (g : G) (p : P), g • p ≤ p → g = 1)
    (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g = 1) (g : G) (x : P ⊕ₗ Q) (h : g • x ≤ x) : g = 1 := by
  obtain ⟨x, rfl⟩ := toLex.surjective x
  rcases x with x | x
  · exact hP g x (Sum.Lex.inl_le_inl_iff.1 h)
  · exact hQ g x (Sum.Lex.inr_le_inr_iff.1 h)

end Lex

/-- The translation action of a group on itself is free. -/
theorem eq_one_of_smul_le_discretePoset {G : Type*} [Group G] (g : G) (a : DiscretePoset G)
    (h : g • a ≤ a) : g = 1 := by
  have h' : g * (show G from a) = (show G from a) := h
  exact mul_eq_right.1 h'

/-! ### Fibers of maps of ordinal sums -/

section LexFibers

variable {P Q D : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder D]

/-- The map of ordinal sums induced by a map of the lower summand. -/
def lexMapLeft (D : Type*) [PartialOrder D] (f : P →o Q) : P ⊕ₗ D →o Q ⊕ₗ D where
  toFun x := toLex (Sum.map f id (ofLex x))
  monotone' x y h := by
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    rcases x with x | x <;> rcases y with y | y
    · exact Sum.Lex.inl_le_inl_iff.2 (f.monotone (Sum.Lex.inl_le_inl_iff.1 h))
    · exact Sum.Lex.inl_le_inr _ _
    · exact absurd h Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_le_inr_iff.2 (Sum.Lex.inr_le_inr_iff.1 h)

/-- The map of ordinal sums induced by a map of the upper summand. -/
def lexMapRight (D : Type*) [PartialOrder D] (f : P →o Q) : D ⊕ₗ P →o D ⊕ₗ Q where
  toFun x := toLex (Sum.map id f (ofLex x))
  monotone' x y h := by
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    rcases x with x | x <;> rcases y with y | y
    · exact Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inl_iff.1 h)
    · exact Sum.Lex.inl_le_inr _ _
    · exact absurd h Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_le_inr_iff.2 (f.monotone (Sum.Lex.inr_le_inr_iff.1 h))

/-- The upper fiber over an element with a least preimage is contractible. -/
theorem contractibleSpace_fiber_of_least (f : P →o Q) (q : Q) (p₀ : P) (h₀ : q ≤ f p₀)
    (h : ∀ p, q ≤ f p → p₀ ≤ p) :
    ContractibleSpace (orderComplex {p : P // q ≤ f p}).Realization :=
  PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
    (OrderHom.const _ ⟨p₀, h₀⟩) (OrderHom.const _ ⟨p₀, h₀⟩) ⟨p₀, h₀⟩ (fun p => h p.1 p.2)
    le_rfl le_rfl

/-- If the upper fibers of `f` are contractible, so are those of the map induced on an ordinal sum
with `f` on the upper summand. -/
theorem contractibleSpace_lexMapRight (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (orderComplex {p : P // q ≤ f p}).Realization)
    (y : D ⊕ₗ Q) :
    ContractibleSpace (orderComplex {x : D ⊕ₗ P // y ≤ lexMapRight D f x}).Realization := by
  classical
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with d | q
  · refine contractibleSpace_fiber_of_least _ _ (toLex (Sum.inl d)) le_rfl fun x hx => ?_
    obtain ⟨x, rfl⟩ := toLex.surjective x
    rcases x with x | x
    · exact Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inl_iff.1 hx)
    · exact Sum.Lex.inl_le_inr _ _
  · let e : {p : P // q ≤ f p} ↪o {x : D ⊕ₗ P // toLex (Sum.inr q) ≤ lexMapRight D f x} :=
      { toFun := fun p => ⟨toLex (Sum.inr p.1), Sum.Lex.inr_le_inr_iff.2 p.2⟩
        inj' := fun p p' h => Subtype.ext (Sum.inr.inj (congrArg (fun x => ofLex x.1) h))
        map_rel_iff' := Sum.Lex.inr_le_inr_iff }
    have he : Function.Surjective e := by
      rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := toLex.surjective x
      rcases x with x | x
      · exact absurd hx Sum.Lex.not_inr_le_inl
      · exact ⟨⟨x, Sum.Lex.inr_le_inr_iff.1 hx⟩, rfl⟩
    have := hf q
    exact (Nerve.orderComplexHomeomorphOfOrderIso
      (RelIso.ofSurjective e he)).symm.contractibleSpace

/-- A zigzag `id ≥ r ≤ s ≥ const` of monotone self-maps of a poset. -/
def HasZigzag (P : Type*) [PartialOrder P] : Prop :=
  ∃ (r s : P →o P) (p₀ : P), r ≤ OrderHom.id ∧ r ≤ s ∧ OrderHom.const P p₀ ≤ s

theorem HasZigzag.contractibleSpace (h : HasZigzag P) :
    ContractibleSpace (orderComplex P).Realization :=
  let ⟨r, s, p₀, h₁, h₂, h₃⟩ := h
  PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
    r s p₀ h₁ h₂ h₃

/-- A zigzag extends to the ordinal sum with a poset above. -/
theorem HasZigzag.lex (h : HasZigzag P) (D : Type*) [PartialOrder D] : HasZigzag (P ⊕ₗ D) := by
  obtain ⟨r, s, p₀, h₁, h₂, h₃⟩ := h
  refine ⟨lexMapLeft D r, lexMapLeft D s, toLex (Sum.inl p₀), fun x => ?_, fun x => ?_,
    fun x => ?_⟩ <;> obtain ⟨x, rfl⟩ := toLex.surjective x <;> rcases x with x | x
  · exact Sum.Lex.inl_le_inl_iff.2 (h₁ x)
  · exact le_rfl
  · exact Sum.Lex.inl_le_inl_iff.2 (h₂ x)
  · exact le_rfl
  · exact Sum.Lex.inl_le_inl_iff.2 (h₃ x)
  · exact Sum.Lex.inl_le_inr _ _

/-- If the upper fibers of `f` have zigzags, the upper fibers of the map induced on an ordinal sum
with `f` on the lower summand are contractible. -/
theorem contractibleSpace_lexMapLeft (f : P →o Q) (hf : ∀ q : Q, HasZigzag {p : P // q ≤ f p})
    (y : Q ⊕ₗ D) :
    ContractibleSpace (orderComplex {x : P ⊕ₗ D // y ≤ lexMapLeft D f x}).Realization := by
  classical
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with q | d
  · let e : {p : P // q ≤ f p} ⊕ₗ D ↪o {x : P ⊕ₗ D // toLex (Sum.inl q) ≤ lexMapLeft D f x} :=
      { toFun := fun x => ⟨toLex (Sum.map Subtype.val id (ofLex x)), by
          obtain ⟨x, rfl⟩ := toLex.surjective x
          rcases x with x | x
          · exact Sum.Lex.inl_le_inl_iff.2 x.2
          · exact Sum.Lex.inl_le_inr _ _⟩
        inj' := fun x x' h => Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
          (congrArg (fun x => ofLex x.1) h)
        map_rel_iff' := by
          intro x y
          obtain ⟨x, rfl⟩ := toLex.surjective x
          obtain ⟨y, rfl⟩ := toLex.surjective y
          rcases x with x | x <;> rcases y with y | y
          · exact Sum.Lex.inl_le_inl_iff.trans
              (Subtype.coe_le_coe.trans Sum.Lex.inl_le_inl_iff.symm)
          · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
          · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
          · exact Sum.Lex.inr_le_inr_iff.trans Sum.Lex.inr_le_inr_iff.symm }
    have he : Function.Surjective e := by
      rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := toLex.surjective x
      rcases x with x | x
      · exact ⟨toLex (Sum.inl ⟨x, Sum.Lex.inl_le_inl_iff.1 hx⟩), rfl⟩
      · exact ⟨toLex (Sum.inr x), rfl⟩
    have := ((hf q).lex D).contractibleSpace
    exact (Nerve.orderComplexHomeomorphOfOrderIso
      (RelIso.ofSurjective e he)).symm.contractibleSpace
  · refine contractibleSpace_fiber_of_least _ _ (toLex (Sum.inr d)) le_rfl fun x hx => ?_
    obtain ⟨x, rfl⟩ := toLex.surjective x
    rcases x with x | x
    · exact absurd hx Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_le_inr_iff.2 (Sum.Lex.inr_le_inr_iff.1 hx)

section Smul

variable {G : Type*} [Group G] [MulAction G P] [MulAction G Q] [MulAction G D]

theorem lexMapLeft_smul (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) (g : G)
    (x : P ⊕ₗ D) : lexMapLeft D f (g • x) = g • lexMapLeft D f x := by
  obtain ⟨x, rfl⟩ := toLex.surjective x
  rcases x with x | x
  · exact congrArg (fun q => toLex (Sum.inl q)) (hf g x)
  · rfl

theorem lexMapRight_smul (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) (g : G)
    (x : D ⊕ₗ P) : lexMapRight D f (g • x) = g • lexMapRight D f x := by
  obtain ⟨x, rfl⟩ := toLex.surjective x
  rcases x with x | x
  · rfl
  · exact congrArg (fun q => toLex (Sum.inr q)) (hf g x)

end Smul

end LexFibers

/-! ### Face posets of joins with an antichain -/

section JoinFaces

variable {G V : Type*} {K : AbstractSimplicialComplex V}

theorem mem_bot_join_iff {σ : Finset (G ⊕ V)} : σ ∈ (⊥ : AbstractSimplicialComplex G).join K ↔
    σ.Nonempty ∧ (∀ a b, Sum.inl a ∈ σ → Sum.inl b ∈ σ → a = b) ∧
      (σ.toRight = ∅ ∨ σ.toRight ∈ K) := by
  rw [AbstractSimplicialComplex.mem_join_iff]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro (h | h) a b ha hb
    · rw [← Finset.mem_toLeft, h] at ha
      simp at ha
    · obtain ⟨c, hc⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp h
      rw [← Finset.mem_toLeft, hc, Finset.mem_singleton] at ha hb
      rw [ha, hb]
  · intro h
    rcases σ.toLeft.eq_empty_or_nonempty with h' | ⟨a, ha⟩
    · exact Or.inl h'
    · refine Or.inr (TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨a, ?_⟩)
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb =>
        h b a (Finset.mem_toLeft.1 hb) (Finset.mem_toLeft.1 ha)⟩

variable (G K) in
/-- The faces of the join `G * K` of the antichain `G` with `K`. -/
abbrev JoinFace : Type _ :=
  Face ((⊥ : AbstractSimplicialComplex G).join K).toPreAbstractSimplicialComplex

namespace JoinFace

/-- Two elements of `G` in a face of the join `G * K` are equal. -/
theorem inl_unique (σ : JoinFace G K) {a b : G} (ha : Sum.inl a ∈ σ.1) (hb : Sum.inl b ∈ σ.1) :
    a = b :=
  (mem_bot_join_iff.1 σ.2).2.1 a b ha hb

/-- The part in `K` of a face of the join `G * K`. -/
def right (σ : JoinFace G K) (h : σ.1.toRight.Nonempty) :
    Face K.toPreAbstractSimplicialComplex :=
  ⟨σ.1.toRight, (mem_bot_join_iff.1 σ.2).2.2.resolve_left h.ne_empty⟩

theorem exists_inl_or (σ : JoinFace G K) : (∃ a, Sum.inl a ∈ σ.1) ∨ σ.1.toRight.Nonempty := by
  obtain ⟨x | x, hx⟩ := (mem_bot_join_iff.1 σ.2).1
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, Finset.mem_toRight.2 hx⟩

/-- The face of `G * K` with a given vertex in `G` and the part of a face in `K`. -/
def adjoin (a : G) (σ : JoinFace G K) : JoinFace G K :=
  ⟨(σ.1.toRight.map .inr).cons (Sum.inl a) (by simp), mem_bot_join_iff.2 ⟨Finset.cons_nonempty _,
    fun b c hb hc => by
      simp only [Finset.mem_cons, Finset.mem_map, Sum.inl.injEq] at hb hc
      simp only [Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
        or_false] at hb hc
      rw [hb, hc], by
    have h : ((σ.1.toRight.map .inr).cons (Sum.inl a) (by simp)).toRight = σ.1.toRight := by
      ext v
      simp
    rw [h]
    exact (mem_bot_join_iff.1 σ.2).2.2⟩⟩

theorem inl_mem_adjoin {a b : G} {σ : JoinFace G K} : Sum.inl b ∈ (adjoin a σ).1 ↔ b = a := by
  simp [adjoin]

theorem inr_mem_adjoin {a : G} {v : V} {σ : JoinFace G K} :
    Sum.inr v ∈ (adjoin a σ).1 ↔ Sum.inr v ∈ σ.1 := by
  simp [adjoin]

/-- The vertex of `G * K` given by an element of `G`. -/
def apex (a : G) : JoinFace G K :=
  ⟨{Sum.inl a}, ((⊥ : AbstractSimplicialComplex G).join K).singleton_mem _⟩

/-- A face of `K` as a face of `G * K`. -/
def base (τ : Face K.toPreAbstractSimplicialComplex) : JoinFace G K :=
  ⟨τ.1.map .inr, mem_bot_join_iff.2 ⟨(K.isRelLowerSet_faces τ.2).1.map, fun a b ha _ => by
    simp at ha, Or.inr (by
    have h : (τ.1.map (.inr : V ↪ G ⊕ V)).toRight = τ.1 := by
      ext v
      simp
    rw [h]
    exact τ.2)⟩⟩

theorem le_iff {σ τ : JoinFace G K} : σ ≤ τ ↔
    (∀ a, Sum.inl a ∈ σ.1 → Sum.inl a ∈ τ.1) ∧ ∀ v, Sum.inr v ∈ σ.1 → Sum.inr v ∈ τ.1 :=
  ⟨fun h => ⟨fun _ hx => h hx, fun _ hx => h hx⟩, fun h x hx => by
    rcases x with x | x
    · exact h.1 x hx
    · exact h.2 x hx⟩

theorem toRight_subset {σ τ : JoinFace G K} (h : σ ≤ τ) : σ.1.toRight ⊆ τ.1.toRight :=
  Finset.toRight_monotone h

/-! The two maps from the face poset of `G * K` -/

theorem exists_inl_of_not {σ : JoinFace G K} (h : ¬ σ.1.toRight.Nonempty) :
    ∃ a, Sum.inl a ∈ σ.1 := σ.exists_inl_or.resolve_right h

/-- The map from the face poset of `G * K` that sends a face with a vertex in `K` to its part in
`K`, and a vertex in `G` to itself. -/
def toBelow : JoinFace G K →o DiscretePoset G ⊕ₗ Face K.toPreAbstractSimplicialComplex where
  toFun σ := open Classical in if h : σ.1.toRight.Nonempty then toLex (Sum.inr (σ.right h))
    else toLex (Sum.inl (.of (exists_inl_of_not h).choose))
  monotone' σ τ hστ := by
    have hr := toRight_subset hστ
    by_cases hσ : σ.1.toRight.Nonempty
    · simp only [dite_eq_left hσ, dite_eq_left (hσ.mono hr)]
      exact Sum.Lex.inr_le_inr_iff.2 hr
    · by_cases hτ : τ.1.toRight.Nonempty
      · simp only [dite_eq_right hσ, dite_eq_left hτ]
        exact Sum.Lex.inl_le_inr _ _
      · simp only [dite_eq_right hσ, dite_eq_right hτ]
        exact Sum.Lex.inl_le_inl_iff.2 (inl_unique τ
          (hστ (exists_inl_of_not hσ).choose_spec) (exists_inl_of_not hτ).choose_spec)

theorem toBelow_of_nonempty (σ : JoinFace G K) (h : σ.1.toRight.Nonempty) :
    toBelow σ = toLex (Sum.inr (σ.right h)) :=
  dite_eq_left h

theorem toBelow_of_mem (σ : JoinFace G K) (h : ¬ σ.1.toRight.Nonempty) {a : G}
    (ha : Sum.inl a ∈ σ.1) : toBelow σ = toLex (Sum.inl (.of a)) :=
  (dite_eq_right h).trans (congrArg (fun a => toLex (Sum.inl (DiscretePoset.of a)))
    (inl_unique σ (exists_inl_of_not h).choose_spec ha))

theorem inl_le_toBelow {a : G} {σ : JoinFace G K} :
    toLex (Sum.inl (.of a)) ≤ toBelow σ ↔ σ.1.toRight.Nonempty ∨ Sum.inl a ∈ σ.1 := by
  by_cases h : σ.1.toRight.Nonempty
  · rw [toBelow_of_nonempty σ h]
    exact ⟨fun _ => Or.inl h, fun _ => Sum.Lex.inl_le_inr _ _⟩
  · obtain ⟨b, hb⟩ := exists_inl_of_not h
    rw [toBelow_of_mem σ h hb, Sum.Lex.inl_le_inl_iff]
    constructor
    · rintro (rfl : a = b)
      exact Or.inr hb
    · rintro (h' | h')
      · exact absurd h' h
      · exact inl_unique σ h' hb

theorem inr_le_toBelow {τ : Face K.toPreAbstractSimplicialComplex} {σ : JoinFace G K} :
    toLex (Sum.inr τ) ≤ toBelow σ ↔ base τ ≤ σ := by
  have hb : base τ ≤ σ ↔ τ.1 ⊆ σ.1.toRight := by
    simp [le_iff, base, Finset.subset_iff]
  rw [hb]
  by_cases h : σ.1.toRight.Nonempty
  · rw [toBelow_of_nonempty σ h, Sum.Lex.inr_le_inr_iff]
    rfl
  · obtain ⟨b, hb⟩ := exists_inl_of_not h
    rw [toBelow_of_mem σ h hb]
    refine ⟨fun h' => absurd h' Sum.Lex.not_inr_le_inl, fun h' => ?_⟩
    exact absurd ((K.isRelLowerSet_faces τ.2).1.mono h') h

/-- The upper fibers of `toBelow` are contractible. -/
theorem contractibleSpace_toBelow (y : DiscretePoset G ⊕ₗ Face K.toPreAbstractSimplicialComplex) :
    ContractibleSpace (orderComplex {σ : JoinFace G K // y ≤ toBelow σ}).Realization := by
  classical
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with a | τ
  · -- drop the vertices in `G` different from `a`, add `a`, and drop the part in `K`
    have hr (σ : {σ : JoinFace G K // toLex (Sum.inl a) ≤ toBelow σ}) :
        σ.1.1.toRight.Nonempty ∨ Sum.inl a ∈ σ.1.1 := inl_le_toBelow.1 σ.2
    let r : {σ : JoinFace G K // toLex (Sum.inl a) ≤ toBelow σ} →o
        {σ : JoinFace G K // toLex (Sum.inl a) ≤ toBelow σ} :=
      { toFun := fun σ => ⟨⟨σ.1.1.filter fun x => x = Sum.inl a ∨ x.isRight, by
          refine ((⊥ : AbstractSimplicialComplex G).join K).isRelLowerSet_faces.mem_of_le σ.1.2
            (Finset.filter_subset _ _) ?_
          rcases hr σ with ⟨v, hv⟩ | h
          · exact ⟨Sum.inr v, Finset.mem_filter.2 ⟨Finset.mem_toRight.1 hv, Or.inr rfl⟩⟩
          · exact ⟨_, Finset.mem_filter.2 ⟨h, Or.inl rfl⟩⟩⟩, by
          refine inl_le_toBelow.2 ((hr σ).imp ?_ ?_)
          · rintro ⟨v, hv⟩
            exact ⟨v, Finset.mem_toRight.2
              (Finset.mem_filter.2 ⟨Finset.mem_toRight.1 hv, Or.inr rfl⟩)⟩
          · exact fun h => Finset.mem_filter.2 ⟨h, Or.inl rfl⟩⟩
        monotone' := fun _ _ h => Finset.filter_subset_filter _ h }
    let s : {σ : JoinFace G K // toLex (Sum.inl a) ≤ toBelow σ} →o
        {σ : JoinFace G K // toLex (Sum.inl a) ≤ toBelow σ} :=
      { toFun := fun σ => ⟨adjoin a σ.1, inl_le_toBelow.2 (Or.inr (inl_mem_adjoin.2 rfl))⟩
        monotone' := fun σ τ h => le_iff.2 ⟨fun b hb => inl_mem_adjoin.2 (inl_mem_adjoin.1 hb),
          fun v hv => inr_mem_adjoin.2 (h (inr_mem_adjoin.1 hv))⟩ }
    refine PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
      r s ⟨apex a, inl_le_toBelow.2 (Or.inr (Finset.mem_singleton_self _))⟩
      (fun σ => Finset.filter_subset _ _) (fun σ => le_iff.2 ⟨fun b hb => ?_, fun v hv => ?_⟩)
      (fun σ => Finset.singleton_subset_iff.2 (inl_mem_adjoin.2 rfl))
    · exact inl_mem_adjoin.2 (Sum.inl.inj ((Finset.mem_filter.1 hb).2.resolve_right (by simp)))
    · exact inr_mem_adjoin.2 (Finset.mem_filter.1 hv).1
  · let p₀ : {σ : JoinFace G K // toLex (Sum.inr τ) ≤ toBelow σ} :=
      ⟨base τ, inr_le_toBelow.2 le_rfl⟩
    exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
      (OrderHom.const _ p₀) (OrderHom.const _ p₀) p₀ (fun σ => inr_le_toBelow.1 σ.2) le_rfl le_rfl

/-- The map from the face poset of `G * K` that sends a face with a vertex in `G` to this vertex,
and a face of `K` to itself. -/
def toAbove : JoinFace G K →o Face K.toPreAbstractSimplicialComplex ⊕ₗ DiscretePoset G where
  toFun σ := open Classical in if h : ∃ a, Sum.inl a ∈ σ.1 then toLex (Sum.inr (.of h.choose))
    else toLex (Sum.inl (σ.right (σ.exists_inl_or.resolve_left h)))
  monotone' σ τ hστ := by
    by_cases hσ : ∃ a, Sum.inl a ∈ σ.1
    · have hτ : ∃ a, Sum.inl a ∈ τ.1 := hσ.imp fun _ h => hστ h
      simp only [dite_eq_left hσ, dite_eq_left hτ]
      exact Sum.Lex.inr_le_inr_iff.2 (inl_unique τ (hστ hσ.choose_spec) hτ.choose_spec)
    · by_cases hτ : ∃ a, Sum.inl a ∈ τ.1
      · simp only [dite_eq_right hσ, dite_eq_left hτ]
        exact Sum.Lex.inl_le_inr _ _
      · simp only [dite_eq_right hσ, dite_eq_right hτ]
        exact Sum.Lex.inl_le_inl_iff.2 (toRight_subset hστ)

theorem toAbove_of_mem (σ : JoinFace G K) {a : G} (ha : Sum.inl a ∈ σ.1) :
    toAbove σ = toLex (Sum.inr (.of a)) :=
  have h : ∃ a, Sum.inl a ∈ σ.1 := ⟨a, ha⟩
  (dite_eq_left h).trans (congrArg (fun a => toLex (Sum.inr (DiscretePoset.of a)))
    (inl_unique σ h.choose_spec ha))

theorem toAbove_of_not (σ : JoinFace G K) (h : ¬ ∃ a, Sum.inl a ∈ σ.1) :
    toAbove σ = toLex (Sum.inl (σ.right (σ.exists_inl_or.resolve_left h))) :=
  dite_eq_right h

theorem toAbove_le_inr {a : G} {σ : JoinFace G K} :
    toAbove σ ≤ toLex (Sum.inr (.of a)) ↔ ∀ b, Sum.inl b ∈ σ.1 → b = a := by
  by_cases h : ∃ a, Sum.inl a ∈ σ.1
  · obtain ⟨b, hb⟩ := h
    rw [toAbove_of_mem σ hb, Sum.Lex.inr_le_inr_iff]
    exact ⟨fun h c hc => (inl_unique σ hc hb).trans h, fun h => h b hb⟩
  · rw [toAbove_of_not σ h]
    exact ⟨fun _ b hb => absurd ⟨b, hb⟩ h, fun _ => Sum.Lex.inl_le_inr _ _⟩

theorem toAbove_le_inl {τ : Face K.toPreAbstractSimplicialComplex} {σ : JoinFace G K} :
    toAbove σ ≤ toLex (Sum.inl τ) ↔ σ ≤ base τ := by
  by_cases h : ∃ a, Sum.inl a ∈ σ.1
  · obtain ⟨b, hb⟩ := h
    rw [toAbove_of_mem σ hb]
    refine ⟨fun h => absurd h Sum.Lex.not_inr_le_inl, fun h => ?_⟩
    have := h hb
    simp [base] at this
  · rw [toAbove_of_not σ h, Sum.Lex.inl_le_inl_iff]
    change σ.1.toRight ⊆ τ.1 ↔ _
    push Not at h
    simp [le_iff, base, Finset.subset_iff, h]

/-- The lower fibers of `toAbove` are contractible. -/
theorem contractibleSpace_toAbove (y : Face K.toPreAbstractSimplicialComplex ⊕ₗ DiscretePoset G) :
    ContractibleSpace (orderComplex {σ : JoinFace G K // toAbove σ ≤ y}).Realization := by
  classical
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with τ | a
  · exact Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨base τ, toAbove_le_inl.2 le_rfl⟩ fun σ => toAbove_le_inl.1 σ.2
  · let s : {σ : JoinFace G K // toAbove σ ≤ toLex (Sum.inr a)} →o
        {σ : JoinFace G K // toAbove σ ≤ toLex (Sum.inr a)} :=
      { toFun := fun σ => ⟨adjoin a σ.1, toAbove_le_inr.2 fun b hb => inl_mem_adjoin.1 hb⟩
        monotone' := fun σ τ h => le_iff.2 ⟨fun b hb => inl_mem_adjoin.2 (inl_mem_adjoin.1 hb),
          fun v hv => inr_mem_adjoin.2 (h (inr_mem_adjoin.1 hv))⟩ }
    let p₀ : {σ : JoinFace G K // toAbove σ ≤ toLex (Sum.inr a)} :=
      ⟨apex a, toAbove_le_inr.2 fun b hb => Sum.inl.inj (Finset.mem_singleton.1 hb)⟩
    exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' s (OrderHom.const _ p₀) p₀
      (fun σ => le_iff.2 ⟨fun b hb => inl_mem_adjoin.2 (toAbove_le_inr.1 σ.2 b hb),
        fun v hv => inr_mem_adjoin.2 hv⟩)
      (fun σ => Finset.singleton_subset_iff.2 (inl_mem_adjoin.2 rfl)) le_rfl

end JoinFace

end JoinFaces

/-! ### The equivariant fiber lemma -/

section Free

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

section Complex

variable {V W : Type u} (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
  [MulAction G V] [MulAction G W] [K.IsSimplicialAction G] [L.IsSimplicialAction G]

/-- An equivariant simplicial map between complexes with free actions that is a homotopy
equivalence is an equivariant homotopy equivalence. -/
theorem nonempty_equivariantHomotopyEquiv_of_realizationMap [DecidableEq W]
    (hK : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1)
    (hL : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1)
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : ∀ (g : G) (v : V), φ (g • v) = g • φ v)
    (h : ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = φ.realizationMap) :
    Nonempty (EquivariantHomotopyEquiv G K.Realization L.Realization) := by
  have := K.continuousConstSMul_realization G
  have := L.continuousConstSMul_realization G
  have : ContinuousSMul G K.Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : ContinuousSMul G L.Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  obtain ⟨X⟩ := nonempty_gCWComplex_realization_of_free K G hK
  obtain ⟨Y⟩ := nonempty_gCWComplex_realization_of_free L G hL
  let f : EquivariantMap G K.Realization L.Realization :=
    { toContinuousMap := φ.realizationMap
      map_smul' := fun g x => SimplicialJoin.realizationMap_smul K L φ hφ g x }
  obtain ⟨e, -⟩ := X.exists_equivariantHomotopyEquiv_of_free Y
    ((isFreeAction_realization_iff K G).2 hK) ((isFreeAction_realization_iff L G).2 hL) f h
  exact ⟨e⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- A complex with a simplicial action is equivariantly homotopy equivalent to the order complex of
its face poset. -/
theorem nonempty_equivariantHomotopyEquiv_face :
    Nonempty (EquivariantHomotopyEquiv G K.Realization
      (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization) := by
  classical
  let h : (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization ≃ₜ K.Realization :=
    barycentricSubdivisionRealizationHomeomorph K
  exact ⟨.ofEquivariantHomeomorph ⟨h.symm, fun g x =>
    barycentricSubdivisionRealizationHomeomorph_symm_smul K g x⟩⟩

end Complex

section Poset

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [MulAction G P] [MulAction G Q]
  [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] [Finite Q]

/-- **The equivariant fiber lemma** for upper fibers and free actions. -/
theorem nonempty_equivariantHomotopyEquiv_of_fiber_ge
    (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g = 1)
    (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (hc : ∀ q : Q, ContractibleSpace (orderComplex {p : P // q ≤ f p}).Realization) :
    Nonempty (EquivariantHomotopyEquiv G (orderComplex P).Realization
      (orderComplex Q).Realization) := by
  classical
  exact nonempty_equivariantHomotopyEquiv_of_realizationMap _ _
    (fun g _ hσ h => eq_one_of_map_eq_orderComplex (eq_one_of_smul_le_of_map hQ f hf) g hσ h)
    (fun g _ hσ h => eq_one_of_map_eq_orderComplex hQ g hσ h) (orderComplexMap f)
    (fun g p => by rw [orderComplexMap_apply, orderComplexMap_apply, hf])
    (Nerve.exists_homotopyEquiv_orderComplexMap_of_ge f hc)

/-- **The equivariant fiber lemma** for lower fibers and free actions. -/
theorem nonempty_equivariantHomotopyEquiv_of_fiber_le
    (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g = 1)
    (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p)
    (hc : ∀ q : Q, ContractibleSpace (orderComplex {p : P // f p ≤ q}).Realization) :
    Nonempty (EquivariantHomotopyEquiv G (orderComplex P).Realization
      (orderComplex Q).Realization) := by
  classical
  obtain ⟨e, he⟩ := Nerve.exists_homotopyEquiv_orderComplexMap f hc
  exact nonempty_equivariantHomotopyEquiv_of_realizationMap _ _
    (fun g _ hσ h => eq_one_of_map_eq_orderComplex (eq_one_of_smul_le_of_map hQ f hf) g hσ h)
    (fun g _ hσ h => eq_one_of_map_eq_orderComplex hQ g hσ h) (orderComplexMap f)
    (fun g p => by rw [orderComplexMap_apply, orderComplexMap_apply, hf])
    ⟨e, DFunLike.coe_injective he⟩

end Poset

/-! ### Joins with the group -/

section Join

omit [TopologicalSpace G] [DiscreteTopology G] in
variable (G) in
/-- A group acts on itself, as a complex of dimension 0, by translation. -/
theorem isSimplicialAction_bot : (⊥ : AbstractSimplicialComplex G).IsSimplicialAction G where
  smul_mem g σ hσ := by
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨g • v, by simp⟩

attribute [local instance] isSimplicialAction_bot

variable {V : Type} {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]

namespace JoinFace

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem toRight_smul (g : G) (σ : JoinFace G K) :
    (g • σ).1.toRight = σ.1.toRight.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext v
  change v ∈ (σ.1.map _).toRight ↔ _
  simp only [Finset.mem_toRight, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x | x, hx, h⟩
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨x, hx, Sum.inr.inj h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Sum.inr x, hx, rfl⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem inl_mem_smul (g : G) {a : G} {σ : JoinFace G K} (h : Sum.inl a ∈ σ.1) :
    Sum.inl (g * a) ∈ (g • σ).1 :=
  Finset.mem_map_of_mem _ h

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem toBelow_smul (g : G) (σ : JoinFace G K) : toBelow (g • σ) = g • toBelow σ := by
  by_cases h : σ.1.toRight.Nonempty
  · have h' : (g • σ).1.toRight.Nonempty := by rw [toRight_smul]; exact h.map
    rw [toBelow_of_nonempty σ h, toBelow_of_nonempty _ h', smul_toLex_inr]
    exact congrArg (fun x => toLex (Sum.inr x)) (Subtype.ext (toRight_smul g σ))
  · have h' : ¬ (g • σ).1.toRight.Nonempty := by
      rw [toRight_smul, Finset.map_nonempty]; exact h
    obtain ⟨a, ha⟩ := exists_inl_of_not h
    rw [toBelow_of_mem σ h ha, toBelow_of_mem _ h' (inl_mem_smul g ha), smul_toLex_inl]
    rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem toAbove_smul (g : G) (σ : JoinFace G K) : toAbove (g • σ) = g • toAbove σ := by
  by_cases h : ∃ a, Sum.inl a ∈ σ.1
  · obtain ⟨a, ha⟩ := h
    rw [toAbove_of_mem σ ha, toAbove_of_mem _ (inl_mem_smul g ha), smul_toLex_inr]
    rfl
  · have h' : ¬ ∃ a, Sum.inl a ∈ (g • σ).1 := by
      rintro ⟨a, ha⟩
      have := inl_mem_smul g⁻¹ ha
      rw [inv_smul_smul] at this
      exact h ⟨_, this⟩
    rw [toAbove_of_not σ h, toAbove_of_not _ h', smul_toLex_inl]
    exact congrArg (fun x => toLex (Sum.inl x)) (Subtype.ext (toRight_smul g σ))

end JoinFace

variable [Finite G] [Finite V]

/-- For a free action of a finite group `G` on `K`, the join `G * K` is equivariantly homotopy
equivalent to the order complex of the face poset of `K` with the elements of `G` added as an
antichain below all faces. -/
theorem nonempty_equivariantHomotopyEquiv_join_below
    (hK : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    Nonempty (EquivariantHomotopyEquiv G ((⊥ : AbstractSimplicialComplex G).join K).Realization
      (orderComplex (DiscretePoset G ⊕ₗ Face K.toPreAbstractSimplicialComplex)).Realization) := by
  have : Finite (DiscretePoset G ⊕ₗ Face K.toPreAbstractSimplicialComplex) :=
    inferInstanceAs (Finite (DiscretePoset G ⊕ Face K.toPreAbstractSimplicialComplex))
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_face (G := G)
    ((⊥ : AbstractSimplicialComplex G).join K)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_ge (G := G)
    (eq_one_of_smul_le_lex eq_one_of_smul_le_discretePoset (eq_one_of_smul_face_le hK))
    (JoinFace.toBelow (G := G) (K := K)) JoinFace.toBelow_smul JoinFace.contractibleSpace_toBelow
  exact ⟨e₁.trans e₂⟩

/-- For a free action of a finite group `G` on `K`, the join `G * K` is equivariantly homotopy
equivalent to the order complex of the face poset of `K` with the elements of `G` added as an
antichain above all faces. -/
theorem nonempty_equivariantHomotopyEquiv_join_above
    (hK : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    Nonempty (EquivariantHomotopyEquiv G ((⊥ : AbstractSimplicialComplex G).join K).Realization
      (orderComplex (Face K.toPreAbstractSimplicialComplex ⊕ₗ DiscretePoset G)).Realization) := by
  have : Finite (Face K.toPreAbstractSimplicialComplex ⊕ₗ DiscretePoset G) :=
    inferInstanceAs (Finite (Face K.toPreAbstractSimplicialComplex ⊕ DiscretePoset G))
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_face (G := G)
    ((⊥ : AbstractSimplicialComplex G).join K)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_le (G := G)
    (eq_one_of_smul_le_lex (eq_one_of_smul_face_le hK) eq_one_of_smul_le_discretePoset)
    (JoinFace.toAbove (G := G) (K := K)) JoinFace.toAbove_smul JoinFace.contractibleSpace_toAbove
  exact ⟨e₁.trans e₂⟩

end Join

end Free

end TopComb

end
