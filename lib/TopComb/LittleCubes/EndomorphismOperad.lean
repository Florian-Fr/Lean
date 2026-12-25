module

public import TopComb.LittleCubes.Operad

/-!
# The endomorphism operad and the action of an operad on a space

* `endOperad X x₀`: the endomorphism operad of a space `X` with a base point `x₀`; the space
  `End_X(n)` consists of the based maps `X^n → X`. It is not `𝔖`-free
  (`not_isSymmetricFree_endOperad`).
* `OperadAction O X x₀`: an action of the operad `O` on `X`, that is, a morphism of operads
  `O → End_X`; `OperadAction.IsMorphism` are the morphisms of spaces with an action of `O`.
* `ActionMaps O X x₀`: families of maps `Θ_n : X^n × O(n) → X` that are compatible with the
  structural maps, the unit and the symmetric groups; **`operadActionEquiv`: these families are the
  same as the actions of `O` on `X`**.

These are Example 7.3, Definition 7.5 and Lemma 7.6 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.

The maps `X^n → X` are k-continuous, as in `TopComb.LittleCubes.Operad`, and the space `End_X(n)`
has the topology of `Topology.ContinuousMapGeneratedBy`, for which k-continuous maps `Y × Z → X` are
the same as k-continuous maps `Z → Map(Y, X)`. No assumption on `X` is needed. For compactly
generated spaces these are the function spaces of that category.
-/

@[expose] public section

open Equiv Topology
open MulOpposite (op)

universe w v u u'

namespace TopComb

namespace KContinuous

variable {W Y Z T : Type*} [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace T]

theorem subtypeMk {p : Y → Prop} {f : W → Y} (hf : KContinuous.{w} f) (h : ∀ x, p (f x)) :
    KContinuous.{w} fun x ↦ (⟨f x, h x⟩ : Subtype p) :=
  fun _ u ↦ (hf u).subtype_mk _

/-- A map to a space of maps is k-continuous if the corresponding map on the product is. -/
theorem curry {g : Z → ContinuousMapGeneratedBy CompactTest.{w} Y T}
    (hg : KContinuous.{w} fun p : Y × Z ↦ g p.2 p.1) : KContinuous.{w} g :=
  (ContinuousMapGeneratedBy.curryEquiv ⟨fun p : Y × Z ↦ g p.2 p.1, hg⟩).prop

/-- The evaluation of a k-continuous family of maps at a k-continuous family of points. -/
theorem eval {g : W → ContinuousMapGeneratedBy CompactTest.{w} Y T} {y : W → Y}
    (hg : KContinuous.{w} g) (hy : KContinuous.{w} y) : KContinuous.{w} fun x ↦ g x (y x) :=
  (ContinuousMapGeneratedBy.ev (X := CompactTest.{w}) (Y := Y) (Z := T)).prop.comp (hy.prodMk hg)

end KContinuous

/-! ### The endomorphism operad -/

section Endomorphisms

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

variable (X) in
/-- The space `End_X(n)` of the based maps `X^n → X`. -/
def EndSpace (n : ℕ) : Type u :=
  {f : ContinuousMapGeneratedBy CompactTest.{w} (Fin n → X) X // f (fun _ ↦ x₀) = x₀}

namespace EndSpace

variable {x₀} {m n k : ℕ}

instance : TopologicalSpace (EndSpace.{w} X x₀ n) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : FunLike (EndSpace.{w} X x₀ n) (Fin n → X) X where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[ext]
theorem ext {f g : EndSpace.{w} X x₀ n} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

theorem apply_base (f : EndSpace.{w} X x₀ n) : f (fun _ ↦ x₀) = x₀ := f.2

theorem kContinuous (f : EndSpace.{w} X x₀ n) : KContinuous.{w} f := f.1.prop

/-- The based map given by a k-continuous function. -/
def mk (f : (Fin n → X) → X) (hf : KContinuous.{w} f) (h : f (fun _ ↦ x₀) = x₀) :
    EndSpace.{w} X x₀ n := ⟨⟨f, hf⟩, h⟩

theorem mk_apply (f : (Fin n → X) → X) (hf : KContinuous.{w} f) (h : f (fun _ ↦ x₀) = x₀)
    (x : Fin n → X) : mk f hf h x = f x := rfl

/-- A family of based maps is k-continuous if it is as a function of the parameter and the point. -/
theorem kContinuous_of_uncurry {W : Type*} [TopologicalSpace W] {g : W → EndSpace.{w} X x₀ n}
    (hg : KContinuous.{w} fun p : (Fin n → X) × W ↦ g p.2 p.1) : KContinuous.{w} g :=
  (KContinuous.curry (g := fun w ↦ (g w).1) hg).subtypeMk fun w ↦ (g w).2

theorem kContinuous_eval {W : Type*} [TopologicalSpace W] {g : W → EndSpace.{w} X x₀ n}
    {y : W → Fin n → X} (hg : KContinuous.{w} g) (hy : KContinuous.{w} y) :
    KContinuous.{w} fun x ↦ g x (y x) :=
  KContinuous.eval (g := fun x ↦ (g x).1)
    ((continuous_subtype_val.continuousGeneratedBy (X := CompactTest.{w})).comp hg) hy

instance : Unique (EndSpace.{w} X x₀ 0) where
  default := mk (fun _ ↦ x₀) continuous_const.continuousGeneratedBy rfl
  uniq f := ext fun x ↦ (congrArg f (Subsingleton.elim x fun _ ↦ x₀)).trans f.apply_base

/-- The right action of `𝔖_n` on `End_X(n)`: `(f · π)(x₁, …, x_n) = f(x_{π⁻¹(1)}, …, x_{π⁻¹(n)})`.
-/
instance : MulAction (Perm (Fin n))ᵐᵒᵖ (EndSpace.{w} X x₀ n) where
  smul π f := mk (fun x ↦ f fun i ↦ x (π.unop.symm i))
    (f.kContinuous.comp (by fun_prop : Continuous _).continuousGeneratedBy) f.apply_base
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem op_smul_apply (π : Perm (Fin n)) (f : EndSpace.{w} X x₀ n) (x : Fin n → X) :
    (op π • f) x = f fun i ↦ x (π.symm i) := rfl

instance : ContinuousConstSMul (Perm (Fin n))ᵐᵒᵖ (EndSpace.{w} X x₀ n) where
  continuous_const_smul π := by
    refine Continuous.subtype_mk (ContinuousMapGeneratedBy.continuous_iff.2 fun K u ↦ ?_) _
    exact (ContinuousMapGeneratedBy.continuous_precomp
      (⟨fun z i ↦ u z (π.unop.symm i), by fun_prop⟩ : C(CompactTest K, Fin n → X))).comp
      continuous_subtype_val

variable (X x₀) in
/-- The symmetric sequence of the spaces `End_X(n)`. -/
abbrev sequence : SymmetricSequence.{u} := .mk (EndSpace.{w} X x₀)

instance : Unique ((sequence.{w} X x₀).obj 0) := inferInstanceAs (Unique (EndSpace.{w} X x₀ 0))

theorem relabel_apply (e : Fin m ≃ Fin n) (f : EndSpace.{w} X x₀ n) (x : Fin m → X) :
    (show EndSpace.{w} X x₀ m from (sequence.{w} X x₀).relabel e f) x =
      f fun i ↦ x (e.symm i) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-- The composition `f ∘ (g₁ × ⋯ × g_k)`. -/
def comp (n : Fin k → ℕ) (g : ∀ i, EndSpace.{w} X x₀ (n i)) (f : EndSpace.{w} X x₀ k) :
    EndSpace.{w} X x₀ (∑ i, n i) :=
  mk (fun x ↦ f fun i ↦ g i fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩))
    (f.kContinuous.comp (KContinuous.pi fun i ↦
      (g i).kContinuous.comp (by fun_prop : Continuous _).continuousGeneratedBy))
    (by simp only [apply_base])

theorem comp_apply (n : Fin k → ℕ) (g : ∀ i, EndSpace.{w} X x₀ (n i)) (f : EndSpace.{w} X x₀ k)
    (x : Fin (∑ i, n i) → X) :
    comp n g f x = f fun i ↦ g i fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩) := rfl

theorem kContinuous_comp (n : Fin k → ℕ) : KContinuous.{w}
    fun p : (∀ i, EndSpace.{w} X x₀ (n i)) × EndSpace.{w} X x₀ k ↦ comp n p.1 p.2 := by
  refine kContinuous_of_uncurry (kContinuous_eval
    (g := fun q : (Fin (∑ i, n i) → X) × (∀ i, EndSpace.{w} X x₀ (n i)) × EndSpace.{w} X x₀ k ↦
      q.2.2) (by fun_prop : Continuous _).continuousGeneratedBy (KContinuous.pi fun i ↦
    kContinuous_eval
    (g := fun q : (Fin (∑ i, n i) → X) × (∀ i, EndSpace.{w} X x₀ (n i)) × EndSpace.{w} X x₀ k ↦
      q.2.1 i) (by fun_prop : Continuous _).continuousGeneratedBy
      (by fun_prop : Continuous _).continuousGeneratedBy))

end EndSpace

variable (X) in
/-- **The endomorphism operad** `End_X` of a space `X` with a base point: Example 7.3 of
arXiv:2004.12350. The space `End_X(n)` consists of the based maps `X^n → X`, the structural map is
`μ(g₁, …, g_k; f) = f ∘ (g₁ × ⋯ × g_k)`, and the right action of `𝔖_n` is given by
`(f · π)(x₁, …, x_n) = f(x_{π⁻¹(1)}, …, x_{π⁻¹(n)})`. -/
def endOperad : TopOperad.{w, u} where
  toSymmetricSequence := EndSpace.sequence.{w} X x₀
  comp := EndSpace.comp
  continuous_comp := EndSpace.kContinuous_comp
  one := EndSpace.mk (fun x ↦ x 0) (continuous_apply 0).continuousGeneratedBy rfl
  comp_assoc n m c b a := EndSpace.ext fun x ↦ by
    rw [EndSpace.relabel_apply]
    simp only [EndSpace.comp_apply]
    refine congrArg a (funext fun i ↦ congrArg (b i) (funext fun j ↦
      congrArg (c (finSigmaFinEquiv ⟨i, j⟩)) (funext fun l ↦ congrArg x ?_)))
    exact (Equiv.symm_apply_eq _).2 (finSigmaFinEquiv_assoc m i j l).symm
  comp_one {n} a := EndSpace.ext fun x ↦ by
    rw [EndSpace.relabel_apply, EndSpace.comp_apply]
    refine congrArg a (funext fun j ↦ congrArg x (Fin.ext ?_))
    exact finSigmaFinEquiv_one (n := fun _ : Fin 1 ↦ n) ⟨0, j⟩
  one_comp {k} b := EndSpace.ext fun x ↦ by
    rw [EndSpace.relabel_apply, EndSpace.comp_apply]
    refine congrArg b (funext fun i ↦ congrArg x (Fin.ext ?_))
    refine (finSigmaFinEquiv_apply (n := fun _ : Fin k ↦ 1) ⟨i, 0⟩).trans ?_
    simp
  comp_smul n b a π := EndSpace.ext fun x ↦ by
    rw [EndSpace.relabel_apply, EndSpace.comp_apply, EndSpace.comp_apply, EndSpace.op_smul_apply]
    refine congrArg a (funext fun i ↦ congrArg (b (π.symm i)) (funext fun j ↦ congrArg x ?_))
    exact ((Equiv.symm_apply_eq _).2 (blockPermutation_apply π i j).symm).symm
  smul_comp n b a σ := EndSpace.ext fun x ↦ by
    refine congrArg a (funext fun i ↦ ?_)
    refine congrArg (b i) (funext fun j ↦ congrArg x ?_)
    refine ((Equiv.symm_apply_eq (sumPermutation σ)).2 ?_).symm
    refine ((sumPermutation_apply σ i _).trans ?_).symm
    rw [MulOpposite.unop_op, Equiv.apply_symm_apply]

/-- **The endomorphism operad is not `𝔖`-free**: Example 7.3 of arXiv:2004.12350. The constant map
`X² → X` to the base point is fixed by the transposition. -/
theorem not_isSymmetricFree_endOperad : ¬ (endOperad.{w} X x₀).IsSymmetricFree := fun h ↦ by
  have h1 := h 2 (g := op (Equiv.swap 0 1))
    (x := EndSpace.mk (fun _ ↦ x₀) continuous_const.continuousGeneratedBy rfl) rfl
  have h2 := DFunLike.congr_fun (congrArg MulOpposite.unop h1) (0 : Fin 2)
  exact absurd h2 (by decide)

end Endomorphisms

/-! ### Actions of an operad -/

section Actions

variable (O : TopOperad.{w, v}) (X : Type u) [TopologicalSpace X] (x₀ : X)

/-- **An action of the operad `O` on the space `X`** with base point `x₀` is a morphism of operads
`O → End_X`: Definition 7.5 of arXiv:2004.12350. -/
abbrev OperadAction : Type (max u v) := TopOperad.Hom O (endOperad.{w} X x₀)

variable {O X x₀}

/-- The map `Θ_n(a) : X^n → X`, for an action `Θ` and `a ∈ O(n)`. -/
def OperadAction.map (Θ : OperadAction O X x₀) {n : ℕ} (a : O.obj n) : EndSpace.{w} X x₀ n :=
  Θ.toFun n a

/-- **A morphism of spaces with an action of the operad `O`**: a based map `f : X → X'` with
`f ∘ Θ_n(a) = Θ'_n(a) ∘ f^n` for all `a ∈ O(n)`. Definition 7.5 of arXiv:2004.12350. -/
structure OperadAction.IsMorphism {X' : Type u'} [TopologicalSpace X'] {x₀' : X'}
    (Θ : OperadAction O X x₀) (Θ' : OperadAction O X' x₀') (f : X → X') : Prop where
  kContinuous : KContinuous.{w} f
  map_base : f x₀ = x₀'
  map_act {n : ℕ} (a : O.obj n) (x : Fin n → X) : f (Θ.map a x) = Θ'.map a fun i ↦ f (x i)

variable (O X x₀) in
/-- The families of maps `Θ_n : X^n × O(n) → X` with the properties (1), (2), (3) of Lemma 7.6 of
arXiv:2004.12350. The value `act n x a` is `Θ_n(x₁, …, x_n; a)`. -/
structure ActionMaps where
  /-- The map `Θ_n`. -/
  act (n : ℕ) (x : Fin n → X) (a : O.obj n) : X
  kContinuous_act (n : ℕ) : KContinuous.{w} fun p : (Fin n → X) × O.obj n ↦ act n p.1 p.2
  /-- The map `Θ_0` is the inclusion of the base point. -/
  act_zero (x : Fin 0 → X) (a : O.obj 0) : act 0 x a = x₀
  /-- Property (1): the compatibility with the structural maps. -/
  act_comp {k : ℕ} (n : Fin k → ℕ) (x : Fin (∑ i, n i) → X) (b : ∀ i, O.obj (n i)) (a : O.obj k) :
    act _ x (O.comp n b a) =
      act k (fun i ↦ act (n i) (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)) (b i)) a
  /-- Property (2). -/
  act_one (x : X) : act 1 (fun _ ↦ x) O.one = x
  /-- Property (3): the compatibility with the symmetric groups. -/
  act_smul {n : ℕ} (x : Fin n → X) (a : O.obj n) (π : Perm (Fin n)) :
    act n x (op π • a) = act n (fun i ↦ x (π.symm i)) a

namespace ActionMaps

@[ext]
theorem ext {Θ Ψ : ActionMaps O X x₀} (h : ∀ n x a, Θ.act n x a = Ψ.act n x a) : Θ = Ψ := by
  cases Θ
  cases Ψ
  congr
  exact funext fun n ↦ funext fun x ↦ funext (h n x)

/-- The maps `Θ_n( · ; a)` are based: this follows from the properties, applied to `k = n` and
`n₁ = ⋯ = n_k = 0`. -/
theorem act_base (Θ : ActionMaps O X x₀) {n : ℕ} (a : O.obj n) : Θ.act n (fun _ ↦ x₀) a = x₀ := by
  have h := Θ.act_comp (fun _ : Fin n ↦ 0) (fun _ ↦ x₀) (fun _ ↦ default) a
  simp only [Θ.act_zero] at h
  rw [← h]
  have key (m : ℕ) (hm : m = 0) (x : Fin m → X) (c : O.obj m) : Θ.act m x c = x₀ := by
    subst hm
    exact Θ.act_zero x c
  exact key _ (by simp) _ _

end ActionMaps

/-- **Lemma 7.6 of arXiv:2004.12350**: an action `O → End_X` of an operad on a space determines and
is determined by a family of maps `Θ_n : X^n × O(n) → X` with the properties (1), (2), (3) and with
the base point as `Θ_0`. -/
def operadActionEquiv : OperadAction O X x₀ ≃ ActionMaps O X x₀ where
  toFun Θ :=
    { act := fun n x a ↦ Θ.map a x
      kContinuous_act := fun n ↦ EndSpace.kContinuous_eval
        ((Θ.continuous_toFun n).comp continuous_snd.continuousGeneratedBy)
        continuous_fst.continuousGeneratedBy
      act_zero := fun x a ↦ (congrArg (Θ.map a) (Subsingleton.elim x fun _ ↦ x₀)).trans
        (Θ.map a).apply_base
      act_comp := fun n x b a ↦ congrArg (fun f : EndSpace.{w} X x₀ _ ↦ f x) (Θ.map_comp n b a)
      act_one := fun x ↦ congrArg (fun f : EndSpace.{w} X x₀ 1 ↦ f fun _ ↦ x) Θ.map_one
      act_smul := fun x a π ↦ congrArg (fun f : EndSpace.{w} X x₀ _ ↦ f x) (Θ.map_smul π a) }
  invFun Θ :=
    { toFun := fun n a ↦ EndSpace.mk (fun x ↦ Θ.act n x a)
        ((Θ.kContinuous_act n).comp (Continuous.prodMk_left a).continuousGeneratedBy) (Θ.act_base a)
      continuous_toFun := fun n ↦ EndSpace.kContinuous_of_uncurry (Θ.kContinuous_act n)
      map_smul := fun π a ↦ EndSpace.ext fun x ↦ Θ.act_smul x a π
      map_comp := fun n b a ↦ EndSpace.ext fun x ↦ Θ.act_comp n x b a
      map_one := EndSpace.ext fun x ↦ by
        refine (congrArg (fun y ↦ Θ.act 1 y O.one) (funext fun i ↦ ?_)).trans (Θ.act_one (x 0))
        rw [Subsingleton.elim i 0] }
  left_inv _ := rfl
  right_inv _ := rfl

theorem operadActionEquiv_act (Θ : OperadAction O X x₀) {n : ℕ} (x : Fin n → X) (a : O.obj n) :
    (operadActionEquiv Θ).act n x a = Θ.map a x := rfl

/-- **The last part of Lemma 7.6 of arXiv:2004.12350**: for a morphism `f` of spaces with an action
of `O` the maps `Θ_n` and `Θ'_n` commute with `f`. Conversely a based map with this property is a
morphism. -/
theorem OperadAction.isMorphism_iff {X' : Type u'} [TopologicalSpace X'] {x₀' : X'}
    (Θ : OperadAction O X x₀) (Θ' : OperadAction O X' x₀') (f : X → X') :
    Θ.IsMorphism Θ' f ↔ KContinuous.{w} f ∧ f x₀ = x₀' ∧ ∀ (n : ℕ) (x : Fin n → X) (a : O.obj n),
      f ((operadActionEquiv Θ).act n x a) = (operadActionEquiv Θ').act n (fun i ↦ f (x i)) a :=
  ⟨fun h ↦ ⟨h.kContinuous, h.map_base, fun _ x a ↦ h.map_act a x⟩,
    fun h ↦ ⟨h.1, h.2.1, fun a x ↦ h.2.2 _ x a⟩⟩

end Actions

end TopComb
