module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# The unreduced suspension of a `G`-space

The unreduced suspension `SX` of a space `X` is the quotient of `{w₀} ⊔ X × I ⊔ {w₁}` in which
`(x, 0)` is identified with `w₀` and `(x, 1)` with `w₁`, for all `x`. If `X` is nonempty, it is the
quotient of `X × I` in which `X × 0` and `X × 1` are collapsed to one point each. An action of a
group `G` on `X` induces the action `g [x, t] = [g x, t]` on `SX`, which fixes the vertices
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.10, p. 354).

* `TopComb.Suspension X`, with the vertices `TopComb.Suspension.bot`, `TopComb.Suspension.top` and
  the points `TopComb.Suspension.mk x t`;
* `TopComb.Suspension.lift`: maps on the suspension, and `TopComb.Suspension.continuous_prod`: a map
  on `SX × Z`, `X` compact Hausdorff, is continuous if its composition with
  `({w₀} ⊔ X × I ⊔ {w₁}) × Z → SX × Z` is continuous;
* the suspension of a compact Hausdorff space is compact Hausdorff, and the action of `G` on it is
  continuous.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace TopComb

variable {X : Type*}

namespace Suspension

open Classical in
/-- The representative of a point of `{w₀} ⊔ X × I ⊔ {w₁}`: the points `(x, 0)` and `(x, 1)` are
replaced by the vertices. The vertices are written as `Sum.inl false` and `Sum.inl true`. -/
def representative : Bool ⊕ X × I → Bool ⊕ X × I
  | .inl b => .inl b
  | .inr p => if p.2 = 0 then .inl false else if p.2 = 1 then .inl true else .inr p

theorem representative_zero (x : X) : representative (.inr (x, 0)) = .inl false := by
  simp [representative]

theorem representative_one (x : X) : representative (.inr (x, 1)) = .inl true := by
  simp [representative]

theorem representative_of_ne {x : X} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    representative (.inr (x, t)) = .inr (x, t) := by
  simp [representative, h0, h1]

/-- A function with the same value at `(x, 0)` as at `w₀`, and at `(x, 1)` as at `w₁`, has the same
value at a point and at its representative. -/
theorem apply_representative {Z : Type*} (f : Bool ⊕ X × I → Z)
    (h0 : ∀ x, f (.inr (x, 0)) = f (.inl false)) (h1 : ∀ x, f (.inr (x, 1)) = f (.inl true))
    (a : Bool ⊕ X × I) : f (representative a) = f a := by
  obtain b | ⟨x, t⟩ := a
  · rfl
  · by_cases ht0 : t = 0
    · rw [ht0, representative_zero, h0]
    by_cases ht1 : t = 1
    · rw [ht1, representative_one, h1]
    rw [representative_of_ne ht0 ht1]

end Suspension

variable (X) in
/-- **The unreduced suspension** of `X`: the quotient of `{w₀} ⊔ X × I ⊔ {w₁}` in which `(x, 0)` is
identified with `w₀` and `(x, 1)` with `w₁` (Bredon, *Introduction to Compact Transformation
Groups*, p. 354). -/
def Suspension : Type _ :=
  Quotient (Setoid.ker (Suspension.representative (X := X)))

namespace Suspension

/-- The projection from `{w₀} ⊔ X × I ⊔ {w₁}`. -/
def proj (a : Bool ⊕ X × I) : Suspension X := Quotient.mk _ a

theorem proj_eq_proj_iff {a b : Bool ⊕ X × I} :
    proj a = proj b ↔ representative a = representative b :=
  Quotient.eq (r := Setoid.ker representative)

theorem surjective_proj : Function.Surjective (proj (X := X)) := Quotient.mk_surjective

/-- The vertex `w₀`. -/
def bot : Suspension X := proj (.inl false)

/-- The vertex `w₁`. -/
def top : Suspension X := proj (.inl true)

/-- The point `[x, t]`. -/
def mk (x : X) (t : I) : Suspension X := proj (.inr (x, t))

@[simp]
theorem mk_zero (x : X) : mk x 0 = bot :=
  proj_eq_proj_iff.2 (representative_zero x)

@[simp]
theorem mk_one (x : X) : mk x 1 = top :=
  proj_eq_proj_iff.2 (representative_one x)

@[elab_as_elim]
theorem ind {P : Suspension X → Prop} (h0 : P bot) (h1 : P top) (h : ∀ x t, P (mk x t))
    (z : Suspension X) : P z := by
  obtain ⟨(_ | _) | ⟨x, t⟩, rfl⟩ := surjective_proj z
  exacts [h0, h1, h x t]

/-- The function on the suspension defined by its values at the vertices and at the points
`[x, t]`. -/
def lift {Z : Type*} (a b : Z) (f : X → I → Z) (h0 : ∀ x, f x 0 = a) (h1 : ∀ x, f x 1 = b) :
    Suspension X → Z :=
  let F : Bool ⊕ X × I → Z := Sum.elim (fun c => cond c b a) fun p => f p.1 p.2
  Quotient.lift F fun c c' (h : representative c = representative c') => by
    rw [← apply_representative F h0 h1 c, h, apply_representative F h0 h1 c']

section Lift

variable {Z : Type*} (a b : Z) (f : X → I → Z) (h0 : ∀ x, f x 0 = a) (h1 : ∀ x, f x 1 = b)

@[simp]
theorem lift_bot : lift a b f h0 h1 bot = a := rfl

@[simp]
theorem lift_top : lift a b f h0 h1 top = b := rfl

@[simp]
theorem lift_mk (x : X) (t : I) : lift a b f h0 h1 (mk x t) = f x t := rfl

end Lift

/-! ### The height -/

/-- The function `[x, t] ↦ t` on the suspension. -/
def height : Suspension X → I := lift 0 1 (fun _ t => t) (fun _ => rfl) fun _ => rfl

@[simp]
theorem height_bot : height (bot : Suspension X) = 0 := rfl

@[simp]
theorem height_top : height (top : Suspension X) = 1 := rfl

@[simp]
theorem height_mk (x : X) (t : I) : height (mk x t) = t := rfl

theorem eq_bot_of_height {z : Suspension X} (h : height z = 0) : z = bot := by
  induction z using ind with
  | h0 => rfl
  | h1 => exact absurd h one_ne_zero
  | h x t =>
    obtain rfl : t = 0 := h
    exact mk_zero x

theorem eq_top_of_height {z : Suspension X} (h : height z = 1) : z = top := by
  induction z using ind with
  | h0 => exact absurd h zero_ne_one
  | h1 => rfl
  | h x t =>
    obtain rfl : t = 1 := h
    exact mk_one x

/-! ### Topology -/

section Topology

variable [TopologicalSpace X]

instance : TopologicalSpace (Suspension X) := inferInstanceAs (TopologicalSpace (Quotient _))

theorem continuous_proj : Continuous (proj (X := X)) := continuous_quotient_mk'

theorem continuous_mk : Continuous fun p : X × I => mk p.1 p.2 :=
  continuous_proj.comp continuous_inr

instance [CompactSpace X] : CompactSpace (Suspension X) :=
  inferInstanceAs (CompactSpace (Quotient _))

/-- A function on the suspension is continuous if its composition with `(x, t) ↦ [x, t]` is
continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Suspension X → Z} :
    Continuous f ↔ Continuous fun p : X × I => f (mk p.1 p.2) := by
  refine ⟨fun h => h.comp continuous_mk, fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, h⟩)
  exact continuous_of_discreteTopology

theorem continuous_height : Continuous (height (X := X)) :=
  continuous_iff.2 continuous_snd

/-- The function `[x, t] ↦ t (1 - t) φ(x)` on the suspension. -/
def bump (φ : C(X, ℝ)) : Suspension X → ℝ :=
  lift 0 0 (fun x t => (t : ℝ) * (1 - t) * φ x) (by simp) (by simp)

theorem continuous_bump (φ : C(X, ℝ)) : Continuous (bump φ) := by
  refine continuous_iff.2 ?_
  change Continuous fun p : X × I => (p.2 : ℝ) * (1 - p.2) * φ p.1
  fun_prop

/-- **The suspension of a normal Hausdorff space is a Hausdorff space.** -/
instance [T4Space X] : T2Space (Suspension X) where
  t2 z z' hz := by
    by_cases h : height z = height z'
    · have h0 : height z ≠ 0 := fun h0 => hz
        ((eq_bot_of_height h0).trans (eq_bot_of_height (h ▸ h0)).symm)
      have h1 : height z ≠ 1 := fun h1 => hz
        ((eq_top_of_height h1).trans (eq_top_of_height (h ▸ h1)).symm)
      have h0' := h ▸ h0
      have h1' := h ▸ h1
      induction z using ind with
      | h0 => exact absurd rfl h0
      | h1 => exact absurd rfl h1
      | h x t =>
        induction z' using ind with
        | h0 => exact absurd rfl h0'
        | h1 => exact absurd rfl h1'
        | h x' t' =>
          obtain rfl : t = t' := h
          have hx : x ≠ x' := fun hx => hz (by rw [hx])
          obtain ⟨φ, hφ, hφ', -⟩ := exists_continuous_zero_one_of_isClosed
            (isClosed_singleton (x := x)) (isClosed_singleton (x := x'))
            (disjoint_singleton.2 hx)
          refine separated_by_continuous (continuous_bump φ) ?_
          change (t : ℝ) * (1 - t) * φ x ≠ (t : ℝ) * (1 - t) * φ x'
          rw [hφ rfl, hφ' rfl, Pi.zero_apply, Pi.one_apply, mul_zero, mul_one]
          refine (mul_ne_zero ?_ ?_).symm
          · exact fun e => h0 (Subtype.ext e)
          · exact fun e => h1 (Subtype.ext (sub_eq_zero.1 e).symm)
    · exact separated_by_continuous continuous_height h

/-- **Continuity on products.** Let `X` be compact Hausdorff. A function on `SX × Z` is continuous
if it is continuous on `{w₀} × Z` and `{w₁} × Z`, and its composition with
`((x, t), z) ↦ ([x, t], z)` is continuous. -/
theorem continuous_prod [CompactSpace X] [T2Space X] {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {f : Suspension X × Z → W} (h0 : Continuous fun z => f (bot, z))
    (h1 : Continuous fun z => f (top, z))
    (h : Continuous fun p : (X × I) × Z => f (mk p.1.1 p.1.2, p.2)) : Continuous f := by
  have hq : IsQuotientMap (Prod.map proj id : (Bool ⊕ X × I) × Z → Suspension X × Z) :=
    ((continuous_proj.isProperMap).prodMap isProperMap_id).isClosedMap.isQuotientMap
      (continuous_proj.prodMap continuous_id) (surjective_proj.prodMap Function.surjective_id)
  rw [hq.continuous_iff, ← Homeomorph.sumProdDistrib.symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, h⟩
  refine continuous_prod_of_discrete_left.2 fun b => ?_
  cases b
  exacts [h0, h1]

end Topology

/-! ### The action -/

section Action

variable {G : Type*} [Group G] [MulAction G X]

/-- Translations of the suspension. -/
def translate (g : G) : Suspension X → Suspension X :=
  lift bot top (fun x t => mk (g • x) t) (fun _ => mk_zero _) fun _ => mk_one _

/-- **The action on the suspension** `g [x, t] = [g x, t]`, which fixes the vertices (Bredon,
*Introduction to Compact Transformation Groups*, p. 354). -/
instance : MulAction G (Suspension X) where
  smul := translate
  one_smul z := by
    change translate 1 z = z
    induction z using ind with
    | h0 => rfl
    | h1 => rfl
    | h x t => exact congrArg (mk · t) (one_smul G x)
  mul_smul g h z := by
    change translate (g * h) z = translate g (translate h z)
    induction z using ind with
    | h0 => rfl
    | h1 => rfl
    | h x t => exact congrArg (mk · t) (mul_smul g h x)

@[simp]
theorem smul_bot (g : G) : g • (bot : Suspension X) = bot := rfl

@[simp]
theorem smul_top (g : G) : g • (top : Suspension X) = top := rfl

@[simp]
theorem smul_mk (g : G) (x : X) (t : I) : g • mk x t = mk (g • x) t := rfl

instance [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ContinuousSMul G X] : ContinuousSMul G (Suspension X) where
  continuous_smul := by
    refine (continuous_prod (X := X) (Z := G) (f := fun p => p.2 • p.1) continuous_const
      continuous_const ?_).comp continuous_swap
    exact continuous_mk.comp ((continuous_snd.smul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))

end Action

end Suspension

end TopComb
