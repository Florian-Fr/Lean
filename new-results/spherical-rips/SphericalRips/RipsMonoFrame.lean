import TopComb.MetricThickening.CriticalSphere.TetrahedralQuotient
import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralLowHomology
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Frame monodromy on the space of regular simplices

`Q_d = SO(d)/A_{d+1}` (`d = n + 1`, the library's `SimplexRotationQuotient n`) is covered by
`SO(d)`, the space of positively oriented ordered regular simplices, with deck group the
alternating group `A_{d+1}` acting by relabelling the vertices of the reference simplex
(`alternatingRotation`). A loop `γ` in `Q_d` lifts to a path of rotations `Γ`; the lift ends at
the starting frame relabelled by some `σ ∈ A_{d+1}`, `Γ 1 = Γ 0 · a(σ)`. This is the **frame
monodromy** of the manuscript (Section `sec:conn`, before `lem:Qhom`).

* `IsFrameLift γ Γ σ`: `Γ` lies over `γ` and has frame monodromy `σ`.
* `frameMonodromy e : π₁(Q_d, x) →* A_{d+1}`: the monodromy homomorphism of the covering, computed
  by any frame lift (`frameMonodromy_mk`).
* `frameHom e : H₁(Q_d) →+ (A_{d+1})_ab`: through the degree-one Hurewicz isomorphism; it sends the
  class of a loop to the class of its frame monodromy (`frameHom_loopClass`).
* For `d = 3` (`n = 2`): `frameHom` is an isomorphism `H₁(Q₃) ≅ (A₄)_ab ≅ ℤ/3`
  (`frameHom_bijective_two`, the frame-monodromy clause of `lem:Qhom`), and the class of a loop
  whose frame monodromy is a three-cycle is nonzero (`loopClass_ne_zero_of_isThreeCycle`), hence a
  generator of `H₁(Q₃) ≅ ℤ/3` (`exists_zsmul_eq_of_isThreeCycle`).
* `IsPathLift.trans`: frame lifts of two paths, matched at the junction up to a relabelling of
  the reference simplex, concatenate to a frame lift of the composite path.
* `pentagon_transport`: the label transport `3→4, 0→1, 2→3, 4→0, 1→2` along the boundary of the
  balancing pentagon composes to the three-cycle `(0 2 3)` on ring labels, the combinatorial core
  of `lem:monodromy`. Its geometric content (the attaching map on a fibre boundary has
  three-cycle frame monodromy) is not proved here; it enters as the hypothesis `PentagonLoop`
  (module `RipsMonoYhom`), and is proved for `Y_d` (`Yd.pentagonLoop_Yd`, module `RipsYdHom`).
-/

noncomputable section

open CategoryTheory TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame TauCeti
  TauCeti.HurewiczOne Topology

namespace SphericalRips.Mono

variable (n : ℕ)

/-- The space `Q_d = SO(d)/A_{d+1}` of regular simplices inscribed in `S^{d-1}`, `d = n + 1`. -/
abbrev Qd : Type := SimplexRotationQuotient n

/-- The projection `SO(d) → Q_d`. -/
abbrev qmk : Rotation n → Qd n := QuotientGroup.mk

instance : PathConnectedSpace (Qd n) :=
  inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

theorem isDiscrete_simplexRotationGroup :
    IsDiscrete (simplexRotationGroup n : Set (Rotation n)) := by
  have : (simplexRotationGroup n : Set (Rotation n)) = Set.range (alternatingRotation n) :=
    MonoidHom.coe_range _
  rw [this]
  exact (Set.finite_range _).isDiscrete

/-- `SO(d) → Q_d` is the quotient covering map of the right action of `A_{d+1}`. -/
theorem isQuotientCoveringMap_qmk :
    IsQuotientCoveringMap (qmk n) (simplexRotationGroup n).op :=
  (simplexRotationGroup n).isQuotientCoveringMap (isDiscrete_simplexRotationGroup n)

/-- `A_{d+1}` is isomorphic to the group of rotations permuting the reference simplex. -/
def altEquiv : alternatingGroup (Vertices n) ≃* simplexRotationGroup n :=
  MonoidHom.ofInjective (alternatingRotation_injective n)

@[simp] theorem coe_altEquiv (σ : alternatingGroup (Vertices n)) :
    (altEquiv n σ : Rotation n) = alternatingRotation n σ := rfl

/-- The opposite of the opposite deck group is the deck group. -/
def opOpHom : ((simplexRotationGroup n).op)ᵐᵒᵖ →* alternatingGroup (Vertices n) where
  toFun u := (altEquiv n).symm ⟨(u.unop : (Rotation n)ᵐᵒᵖ).unop, Subgroup.mem_op.mp u.unop.2⟩
  map_one' := by
    apply (altEquiv n).injective
    rw [MulEquiv.apply_symm_apply, map_one]
    rfl
  map_mul' u v := by
    apply (altEquiv n).injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl

@[simp] theorem opOpHom_apply (σ : alternatingGroup (Vertices n))
    (h : MulOpposite.op (alternatingRotation n σ) ∈ (simplexRotationGroup n).op) :
    opOpHom n (MulOpposite.op ⟨MulOpposite.op (alternatingRotation n σ), h⟩) = σ := by
  apply (altEquiv n).injective
  rw [opOpHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
  rfl

theorem opOpHom_bijective : Function.Bijective (opOpHom n) := by
  refine ⟨fun u v h => ?_, fun σ => ?_⟩
  · have h' := congrArg (fun w => ((altEquiv n w : Rotation n))) h
    simp only [opOpHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply] at h'
    exact MulOpposite.unop_injective (Subtype.ext (MulOpposite.unop_injective h'))
  · exact ⟨MulOpposite.op ⟨MulOpposite.op (alternatingRotation n σ),
      Subgroup.mem_op.mpr ⟨σ, rfl⟩⟩, opOpHom_apply n σ _⟩

variable {n}

/-- The **frame monodromy** homomorphism `π₁(Q_d, x) → A_{d+1}` of the covering `SO(d) → Q_d`,
based at a frame `e` over `x`. -/
def frameMonodromy {x : Qd n} (e : qmk n ⁻¹' {x}) :
    FundamentalGroup (Qd n) x →* alternatingGroup (Vertices n) :=
  (opOpHom n).comp ((isQuotientCoveringMap_qmk n).fundamentalGroupToMulOpposite e)

/-- `Γ` is a **frame lift** of the loop `γ` in `Q_d` with **frame monodromy** `σ`: it lies over
`γ`, and it ends at the starting frame relabelled by `σ`, `Γ 1 = Γ 0 · a(σ)`. -/
structure IsFrameLift {x : Qd n} (γ : Path x x) (Γ : C(unitInterval, Rotation n))
    (σ : alternatingGroup (Vertices n)) : Prop where
  lifts : ∀ t, qmk n (Γ t) = γ t
  endpoint : Γ 1 = Γ 0 * alternatingRotation n σ

theorem IsFrameLift.mem_fibre {x : Qd n} {γ : Path x x} {Γ : C(unitInterval, Rotation n)}
    {σ : alternatingGroup (Vertices n)} (h : IsFrameLift γ Γ σ) : Γ 0 ∈ qmk n ⁻¹' {x} := by
  simp [h.lifts 0]

/-- The frame monodromy homomorphism evaluates a loop to the frame monodromy of any frame lift. -/
theorem frameMonodromy_mk {x : Qd n} {γ : Path x x} {Γ : C(unitInterval, Rotation n)}
    {σ : alternatingGroup (Vertices n)} (h : IsFrameLift γ Γ σ) :
    frameMonodromy ⟨Γ 0, h.mem_fibre⟩ (FundamentalGroup.fromPath (.mk γ)) = σ := by
  have hmem : MulOpposite.op (alternatingRotation n σ) ∈ (simplexRotationGroup n).op :=
    Subgroup.mem_op.mpr ⟨σ, rfl⟩
  have key := (isQuotientCoveringMap_qmk n).fundamentalGroupToMulOpposite_apply_mk_eq
    (e := ⟨Γ 0, h.mem_fibre⟩) (γ := γ) (g := ⟨_, hmem⟩) (Γ := Γ) (funext h.lifts) rfl
    (by rw [h.endpoint]; rfl)
  rw [frameMonodromy, MonoidHom.comp_apply]
  exact (congrArg (opOpHom n) key).trans (opOpHom_apply n σ hmem)

theorem frameMonodromy_surjective {x : Qd n} (e : qmk n ⁻¹' {x}) :
    Function.Surjective (frameMonodromy e) :=
  (opOpHom_bijective n).2.comp
    ((isQuotientCoveringMap_qmk n).fundamentalGroupToMulOpposite_surjective e)

/-- The homomorphism `H₁(Q_d) → (A_{d+1})_ab` induced by the frame monodromy through the
degree-one Hurewicz isomorphism. -/
def frameHom {x : Qd n} (e : qmk n ⁻¹' {x}) :
    ((singularChains ℤ).obj (TopCat.of (Qd n))).homology 1 →+
      Additive (Group.Abelianization (alternatingGroup (Vertices n))) :=
  (MonoidHom.toAdditive (Group.Abelianization.map (frameMonodromy e))).comp
    (hurewiczHomologyAddEquiv (X := TopCat.of (Qd n)) x).symm.toAddMonoidHom

/-- **The frame monodromy of a loop computes its first homology class**: `frameHom` sends the
class of a loop to the class of its frame monodromy in `(A_{d+1})_ab`. -/
theorem frameHom_loopClass {x : Qd n} {γ : Path x x} {Γ : C(unitInterval, Rotation n)}
    {σ : alternatingGroup (Vertices n)} (h : IsFrameLift γ Γ σ) :
    frameHom ⟨Γ 0, h.mem_fibre⟩ (H₁AddEquivHomology (TopCat.of (Qd n)) (loopClass γ)) =
      Additive.ofMul (Group.Abelianization.of σ) := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of (Qd n)) γ, frameHom,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
    frameMonodromy_mk h]

theorem frameHom_surjective {x : Qd n} (e : qmk n ⁻¹' {x}) :
    Function.Surjective (frameHom e) := by
  intro a
  obtain ⟨b, hb⟩ := Group.Abelianization.surjective_of _ (Additive.toMul a)
  obtain ⟨c, rfl⟩ := frameMonodromy_surjective e b
  refine ⟨hurewiczHomologyAddEquiv (X := TopCat.of (Qd n)) x
    (Additive.ofMul (Group.Abelianization.of c)), ?_⟩
  rw [frameHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of, hb]
  rfl

/-! ### The case `d = 3` -/

theorem card_fin_four : Nat.card (Vertices 2) = 4 := by simp [Vertices]

/-- A three-cycle is not a commutator in `A₄`: the commutator subgroup is the Klein four-group,
of exponent two. -/
theorem abelianization_of_ne_one_of_isThreeCycle {σ : alternatingGroup (Vertices 2)}
    (hσ : (σ : Equiv.Perm (Vertices 2)).IsThreeCycle) : Group.Abelianization.of σ ≠ 1 := by
  intro h
  have hmem : σ ∈ commutator (alternatingGroup (Vertices 2)) := by
    rw [← Group.Abelianization.ker_of]; exact h
  rw [← alternatingGroup.kleinFour_eq_commutator card_fin_four] at hmem
  have hexp := alternatingGroup.exponent_kleinFour_of_card_eq_four card_fin_four
  have hd : orderOf (⟨σ, hmem⟩ : alternatingGroup.kleinFour (Vertices 2)) ∣ 2 := by
    have := Monoid.order_dvd_exponent (⟨σ, hmem⟩ : alternatingGroup.kleinFour (Vertices 2))
    rwa [hexp] at this
  rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_coe, hσ.orderOf] at hd
  exact absurd hd (by decide)

/-- **The class of a loop in `Q₃` with three-cycle frame monodromy is nonzero.** -/
theorem loopClass_ne_zero_of_isThreeCycle {x : Qd 2} {γ : Path x x}
    {Γ : C(unitInterval, Rotation 2)} {σ : alternatingGroup (Vertices 2)} (h : IsFrameLift γ Γ σ)
    (hσ : (σ : Equiv.Perm (Vertices 2)).IsThreeCycle) :
    H₁AddEquivHomology (TopCat.of (Qd 2)) (loopClass γ) ≠ 0 := by
  intro h0
  have := frameHom_loopClass h
  rw [h0, map_zero] at this
  exact abelianization_of_ne_one_of_isThreeCycle hσ
    (congrArg Additive.toMul this.symm)

theorem card_firstHomology_two :
    Nat.card (((singularChains ℤ).obj (TopCat.of (Qd 2))).homology 1) = 3 := by
  rw [Nat.card_congr tetrahedralRotationQuotientFirstHomologyAddEquiv.toEquiv, Nat.card_zmod]

theorem card_abelianization_alternating_four :
    Nat.card (Group.Abelianization (alternatingGroup (Vertices 2))) = 3 := by
  have h12 : Nat.card (alternatingGroup (Vertices 2)) = 12 := by
    rw [nat_card_alternatingGroup, card_fin_four]; decide
  have h4 : Nat.card (commutator (alternatingGroup (Vertices 2))) = 4 := by
    rw [← alternatingGroup.kleinFour_eq_commutator card_fin_four]
    exact alternatingGroup.kleinFour_card_of_card_eq_four card_fin_four
  have hmul := Subgroup.card_mul_index (commutator (alternatingGroup (Vertices 2)))
  rw [h12, h4] at hmul
  have hidx : (commutator (alternatingGroup (Vertices 2))).index = 3 := by omega
  rw [← hidx]
  rfl

/-- **`lem:Qhom` for `d = 3`, frame-monodromy clause**: the frame monodromy induces an
isomorphism `H₁(Q₃) ≅ (A₄)_ab ≅ ℤ/3`. -/
theorem frameHom_bijective_two {x : Qd 2} (e : qmk 2 ⁻¹' {x}) :
    Function.Bijective (frameHom e) := by
  have : Finite (((singularChains ℤ).obj (TopCat.of (Qd 2))).homology 1) :=
    Nat.finite_of_card_ne_zero (by rw [card_firstHomology_two]; decide)
  refine (frameHom_surjective e).bijective_of_nat_card_le ?_
  rw [card_firstHomology_two]
  change 3 ≤ Nat.card (Group.Abelianization (alternatingGroup (Vertices 2)))
  rw [card_abelianization_alternating_four]

/-- **A loop in `Q₃` with three-cycle frame monodromy generates `H₁(Q₃) ≅ ℤ/3`.** -/
theorem exists_zsmul_eq_of_isThreeCycle {x : Qd 2} {γ : Path x x}
    {Γ : C(unitInterval, Rotation 2)} {σ : alternatingGroup (Vertices 2)} (h : IsFrameLift γ Γ σ)
    (hσ : (σ : Equiv.Perm (Vertices 2)).IsThreeCycle)
    (y : ((singularChains ℤ).obj (TopCat.of (Qd 2))).homology 1) :
    ∃ k : ℤ, y = k • H₁AddEquivHomology (TopCat.of (Qd 2)) (loopClass γ) := by
  set e := tetrahedralRotationQuotientFirstHomologyAddEquiv
  have hne : e (H₁AddEquivHomology (TopCat.of (Qd 2)) (loopClass γ)) ≠ 0 := by
    rw [map_ne_zero_iff _ e.injective]; exact loopClass_ne_zero_of_isThreeCycle h hσ
  have key : ∀ y z : ZMod 3, z ≠ 0 → ∃ k : Fin 3, y = (k : ℕ) • z := by decide
  obtain ⟨k, hk⟩ := key (e y) _ hne
  exact ⟨(k : ℕ), e.injective (by rw [map_zsmul, hk, natCast_zsmul])⟩

/-! ### Concatenating frame lifts -/

/-- `Γ` is a frame lift of the path `γ` in `Q_d`: it lies over `γ`. -/
def IsPathLift {x y : Qd n} (γ : Path x y) (Γ : C(unitInterval, Rotation n)) : Prop :=
  ∀ t, qmk n (Γ t) = γ t

/-- Right multiplication by a relabelling of the reference simplex preserves frame lifts. -/
theorem IsPathLift.mul_right {x y : Qd n} {γ : Path x y} {Γ : C(unitInterval, Rotation n)}
    (h : IsPathLift γ Γ) (τ : alternatingGroup (Vertices n)) :
    IsPathLift γ ⟨fun t => Γ t * alternatingRotation n τ, by fun_prop⟩ := fun t => by
  change qmk n (Γ t * alternatingRotation n τ) = γ t
  rw [← h t]
  exact QuotientGroup.eq.mpr (by simpa using ⟨τ, rfl⟩)

/-- **Frame lifts concatenate**: if `Γ₁` lifts `γ₁`, `Γ₂` lifts `γ₂`, and at the junction
`Γ₂ 0 = Γ₁ 1 · a(τ)`, then `Γ₁` followed by `Γ₂ · a(τ)⁻¹` lifts `γ₁ ⬝ γ₂`. -/
theorem IsPathLift.trans {x y z : Qd n} {γ₁ : Path x y} {γ₂ : Path y z}
    {Γ₁ Γ₂ : C(unitInterval, Rotation n)} (h₁ : IsPathLift γ₁ Γ₁) (h₂ : IsPathLift γ₂ Γ₂)
    {τ : alternatingGroup (Vertices n)} (hj : Γ₂ 0 = Γ₁ 1 * alternatingRotation n τ) :
    ∃ Γ : C(unitInterval, Rotation n), IsPathLift (γ₁.trans γ₂) Γ ∧ Γ 0 = Γ₁ 0 ∧
      Γ 1 = Γ₂ 1 * alternatingRotation n τ⁻¹ := by
  let P₁ : Path (Γ₁ 0) (Γ₁ 1) := ⟨Γ₁, rfl, rfl⟩
  have hj' : Γ₂ 0 * alternatingRotation n τ⁻¹ = Γ₁ 1 := by
    rw [hj, mul_assoc, ← (alternatingRotation n).map_mul, mul_inv_cancel,
      (alternatingRotation n).map_one, mul_one]
  let P₂ : Path (Γ₁ 1) (Γ₂ 1 * alternatingRotation n τ⁻¹) :=
    ⟨⟨fun t => Γ₂ t * alternatingRotation n τ⁻¹, by fun_prop⟩, hj', rfl⟩
  refine ⟨(P₁.trans P₂).toContinuousMap, fun t => ?_, (P₁.trans P₂).source,
    (P₁.trans P₂).target⟩
  have h₂' := h₂.mul_right τ⁻¹
  change qmk n ((P₁.trans P₂) t) = (γ₁.trans γ₂) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂' _

/-- A frame lift of a loop starting and ending at relabelled frames has that frame monodromy. -/
theorem IsPathLift.isFrameLift {x : Qd n} {γ : Path x x} {Γ : C(unitInterval, Rotation n)}
    (h : IsPathLift γ Γ) {σ : alternatingGroup (Vertices n)}
    (he : Γ 1 = Γ 0 * alternatingRotation n σ) : IsFrameLift γ Γ σ := ⟨h, he⟩

/-! ### The label transport around the balancing pentagon -/

/-- Transport of a frame label through the exchange of ring label `a` for ring label `b`. -/
def exch (a b : ZMod 5) (x : ZMod 5) : ZMod 5 := if x = a then b else x

/-- **The combinatorial core of `lem:monodromy`.** Going around the boundary of the balancing
pentagon `P_*`, the ring parts of the successive positive bases are `{0,2,3}, {0,2,4}, {1,2,4},
{1,3,4}, {0,1,3}`, and the labels of the recovered frame are transported along `3→4`, `0→1`,
`2→3`, `4→0`, `1→2`. On the starting labels `0, 2, 3` the composite is the three-cycle
`0 ↦ 2 ↦ 3 ↦ 0`. -/
theorem pentagon_transport :
    (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 0 = 2 ∧
    (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 2 = 3 ∧
    (exch 1 2 ∘ exch 4 0 ∘ exch 2 3 ∘ exch 0 1 ∘ exch 3 4) 3 = 0 := by
  decide

/-- The consecutive positive bases around `P_*` differ by the listed exchanges. -/
theorem pentagon_bases :
    ((({0, 2, 3} : Finset (ZMod 5)).erase 3 ∪ {4} = {0, 2, 4}) ∧
    (({0, 2, 4} : Finset (ZMod 5)).erase 0 ∪ {1} = {1, 2, 4}) ∧
    (({1, 2, 4} : Finset (ZMod 5)).erase 2 ∪ {3} = {1, 3, 4}) ∧
    (({1, 3, 4} : Finset (ZMod 5)).erase 4 ∪ {0} = {0, 1, 3}) ∧
    (({0, 1, 3} : Finset (ZMod 5)).erase 1 ∪ {2} = {0, 2, 3})) := by
  decide

end SphericalRips.Mono
