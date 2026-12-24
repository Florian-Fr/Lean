module

public import TopComb.Cech.NerveMaps.PointCoverings
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Lifting cocycles to finite `2`-groups

Let `F` be a space. Cochains on the nerves of the coverings of `F` indexed by its points are
functions of the tuples of points (`TopComb.Cech.NerveMaps.PointCoverings`).

* `NerveMaps.Vanishes F A i`: every `A`-valued cocycle of degree `i` on the nerve of a covering is a
  coboundary on a finer covering;
* `NerveMaps.Vanishes.of_card_eq_two_pow`: if this holds for `ℤ/2`, then it holds for every finite
  abelian group of order a power of `2`;
* `NerveMaps.exists_lift`: cocycles lift along a surjection `A → B` if the condition holds for the
  kernel in the next degree;
* `NerveMaps.ringCup_self_eq_zero_of_odd`: if `q` is odd and `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`,
  then `x² = 0` for every `x ∈ Ȟ^q(F; ℤ/2)`, `q ≥ 2`.
-/

noncomputable section

open Finset CategoryTheory
open TopComb.Smith TopComb.Cech TopComb.AlexanderSpanier

namespace TopComb.NerveMaps

universe u

section Cochains

variable {F : Type u} [TopologicalSpace F] [LinearOrder F] {A B : Type*} [AddCommGroup A]
  [AddCommGroup B] {i : ℕ}

/-- `c` is a cocycle on the nerve of `u`. -/
def IsCocycleOn (u : PointCovering F) (c : (Fin i → F) → A) : Prop :=
  ∀ a, IsTuple u.nerve a → coboundary c a = 0

/-- `c = δb` on the nerve of `u`. -/
def IsCoboundaryOn (u : PointCovering F) (b : (Fin i → F) → A) (c : (Fin (i + 1) → F) → A) : Prop :=
  ∀ a, IsTuple u.nerve a → coboundary b a = c a

theorem IsTuple.anti {u u' : PointCovering F} (h : u ≤ u') {a : Fin i → F}
    (ha : IsTuple u'.nerve a) : IsTuple u.nerve a :=
  ha.mono (PointCovering.nerve_anti h)

theorem IsCocycleOn.mono {u u' : PointCovering F} {c : (Fin i → F) → A} (hc : IsCocycleOn u c)
    (h : u ≤ u') : IsCocycleOn u' c :=
  fun a ha => hc a (ha.anti h)

theorem IsCoboundaryOn.mono {u u' : PointCovering F} {b : (Fin i → F) → A}
    {c : (Fin (i + 1) → F) → A} (hc : IsCoboundaryOn u b c) (h : u ≤ u') :
    IsCoboundaryOn u' b c :=
  fun a ha => hc a (ha.anti h)

omit [TopologicalSpace F] [LinearOrder F] in
/-- Homomorphisms of the coefficients commute with the coboundary. -/
theorem coboundary_comp (f : A →+ B) (c : (Fin i → F) → A) (a : Fin (i + 1) → F) :
    coboundary (fun a => f (c a)) a = f (coboundary c a) := by
  simp only [coboundary, map_sum, map_zsmul]

theorem IsCoboundaryOn.isCocycleOn {u : PointCovering F} {b : (Fin (i + 1) → F) → A}
    {c : (Fin (i + 2) → F) → A} (h : IsCoboundaryOn u b c) : IsCocycleOn u c := fun a ha =>
  (coboundary_congr fun j => (h _ (ha.succAbove j)).symm).trans
    (congrFun (coboundary_coboundary b) a)

variable (F A) in
/-- **Vanishing in degree `i`**: every `A`-valued cocycle of degree `i` on the nerve of a covering
indexed by the points is a coboundary on a finer covering. -/
def Vanishes (i : ℕ) : Prop :=
  ∀ (u : PointCovering F) (c : (Fin (i + 1) → F) → A), IsCocycleOn u c →
    ∃ u', u ≤ u' ∧ ∃ b : (Fin i → F) → A, IsCoboundaryOn u' b c

theorem Vanishes.congr (h : Vanishes F A i) (e : A ≃+ B) : Vanishes F B i := fun u c hc => by
  obtain ⟨u', hu, b, hb⟩ := h u (fun a => e.symm (c a)) fun a ha =>
    (coboundary_comp e.symm.toAddMonoidHom c a).trans ((congrArg e.symm (hc a ha)).trans
      (map_zero e.symm))
  refine ⟨u', hu, fun a => e (b a), fun a ha => ?_⟩
  exact (coboundary_comp e.toAddMonoidHom b a).trans
    ((congrArg e (hb a ha)).trans (e.apply_symm_apply _))

/-- **Vanishing for an extension.** -/
theorem Vanishes.of_ker (p : A →+ B) (hp : Function.Surjective p) (hK : Vanishes F p.ker i)
    (hB : Vanishes F B i) : Vanishes F A i := fun u c hc => by
  obtain ⟨u₁, h₁, b, hb⟩ := hB u (fun a => p (c a)) fun a ha => by
    rw [coboundary_comp p, hc a ha, map_zero]
  choose s hs using hp
  let k (a : Fin (i + 1) → F) : A := c a - coboundary (fun a => s (b a)) a
  have hk (a) (ha : IsTuple u₁.nerve a) : k a ∈ p.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, ← coboundary_comp p, sub_eq_zero]
    refine (hb a ha).symm.trans ?_
    simp only [hs]
  classical
  let k' (a : Fin (i + 1) → F) : p.ker := if h : k a ∈ p.ker then ⟨k a, h⟩ else 0
  have hk' (a) (ha : IsTuple u₁.nerve a) : (k' a : A) = k a := by
    rw [show k' a = ⟨k a, hk a ha⟩ from dite_eq_left (hk a ha)]
  obtain ⟨u₂, h₂, b', hb'⟩ := hK u₁ k' fun a ha => Subtype.ext <| by
    rw [← AddSubgroup.coe_subtype, ← coboundary_comp p.ker.subtype]
    refine (coboundary_congr (ψ := k) fun j => hk' _ (ha.succAbove j)).trans ?_
    have h3 : coboundary k a = coboundary c a - coboundary (coboundary fun a => s (b a)) a :=
      congrFun (coboundary_sub c (coboundary fun a => s (b a))) a
    rw [h3, hc a (ha.anti h₁), coboundary_coboundary]
    simp
  refine ⟨u₂, h₁.trans h₂, fun a => s (b a) + b' a, fun a ha => ?_⟩
  have h3 := congrFun (coboundary_add (fun a => s (b a)) fun a => (b' a : A)) a
  refine h3.trans ?_
  have h4 : coboundary (fun a => (b' a : A)) a = k a := by
    rw [← hk' a (ha.anti h₂), ← hb' a ha]
    exact coboundary_comp p.ker.subtype b' a
  rw [Pi.add_apply, h4]
  exact add_sub_cancel _ _

theorem Vanishes.of_subsingleton [Subsingleton A] : Vanishes F A i :=
  fun u _ _ => ⟨u, le_rfl, 0, fun _ _ => Subsingleton.elim _ _⟩

/-- **Vanishing for all finite `2`-groups** follows from vanishing for `ℤ/2`. -/
theorem Vanishes.of_card_eq_two_pow (h : Vanishes F (ZMod 2) i) (k : ℕ) :
    ∀ (A : Type) [AddCommGroup A], Nat.card A = 2 ^ k → Vanishes F A i := by
  induction k with
  | zero =>
    intro A _ hA
    have := (Nat.card_eq_one_iff_unique.1 (hA.trans (pow_zero 2))).1
    exact .of_subsingleton
  | succ k ih =>
    intro A _ hA
    have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2
      (by rw [hA]; exact dvd_pow_self 2 k.succ_ne_zero)
    let H := AddSubgroup.zmultiples x
    have hH : Nat.card H = 2 := (Nat.card_zmultiples x).trans hx
    refine .of_ker (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H) ?_ (ih _ ?_)
    · rw [QuotientAddGroup.ker_mk']
      exact h.congr ((zmodAddCyclicAddEquiv (G := H) inferInstance).symm.trans
        (ZMod.ringEquivCongr hH).toAddEquiv).symm
    · have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      rw [hA, hH, pow_succ] at h1
      exact (Nat.eq_of_mul_eq_mul_right two_pos h1).symm

/-- **Lifting cocycles** along a surjection, on a finer covering. -/
theorem exists_lift (p : A →+ B) (hp : Function.Surjective p) (hK : Vanishes F p.ker (i + 1))
    (u : PointCovering F) (c : (Fin (i + 1) → F) → B) (hc : IsCocycleOn u c) :
    ∃ u', u ≤ u' ∧ ∃ z : (Fin (i + 1) → F) → A, IsCocycleOn u' z ∧ ∀ a, p (z a) = c a := by
  choose s hs using hp
  let k := coboundary fun a => s (c a)
  have hk (a) (ha : IsTuple u.nerve a) : k a ∈ p.ker := by
    rw [AddMonoidHom.mem_ker, ← coboundary_comp p]
    simpa only [hs] using hc a ha
  classical
  let k' (a : Fin (i + 2) → F) : p.ker := if h : k a ∈ p.ker then ⟨k a, h⟩ else 0
  have hk' (a) (ha : IsTuple u.nerve a) : (k' a : A) = k a := by
    rw [show k' a = ⟨k a, hk a ha⟩ from dite_eq_left (hk a ha)]
  obtain ⟨u', hu, b, hb⟩ := hK u k' fun a ha => Subtype.ext <| by
    rw [← AddSubgroup.coe_subtype, ← coboundary_comp p.ker.subtype]
    refine (coboundary_congr (ψ := k) fun j => hk' _ (ha.succAbove j)).trans ?_
    exact congrFun (coboundary_coboundary _) a
  refine ⟨u', hu, fun a => s (c a) - b a, fun a ha => ?_, fun a => ?_⟩
  · refine (congrFun (coboundary_sub (fun a => s (c a)) fun a => (b a : A)) a).trans ?_
    refine sub_eq_zero.2 (Eq.trans ?_ (coboundary_comp p.ker.subtype b a).symm)
    rw [hb a ha]
    exact (hk' a (ha.anti hu)).symm
  · rw [map_sub, hs, (b a).2, sub_zero]

end Cochains

section Products

variable {X : Type*} {p q n : ℕ}

/-- The front face `[0, …, p]` of `[0, …, p + q]`. -/
def front (h : p + q = n) : Fin (p + 1) → Fin (n + 1) := fun i => ⟨i, by omega⟩

/-- The back face `[p, …, p + q]` of `[0, …, p + q]`. -/
def back (h : p + q = n) : Fin (q + 1) → Fin (n + 1) := fun i => ⟨p + i, by omega⟩

theorem strictMono_front (h : p + q = n) : StrictMono (front h) := fun _ _ hij => hij

theorem strictMono_back (h : p + q = n) : StrictMono (back h) := fun _ _ hij =>
  Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 hij) p)

/-- The product of two cochains with the front and the back face. -/
def cupFun {R : Type*} [Mul R] (h : p + q = n) (c : (Fin (p + 1) → X) → R)
    (c' : (Fin (q + 1) → X) → R) (a : Fin (n + 1) → X) : R :=
  c (a ∘ front h) * c' (a ∘ back h)

variable {F : Type u} [TopologicalSpace F] [LinearOrder F] {R : Type} [CommRing R] {m : ℕ}

/-- The `R`-valued cocycle `c` represents the class `x` of `Ȟᵐ(F; R)`. -/
def RepresentsRing (u : PointCovering F) (c : (Fin (m + 1) → F) → R) (x : CohomologyGroup R F m) :
    Prop :=
  Represents (M := fieldCoeff.{0, u} R) u (fun a => ULift.up (c a)) x

/-- The coefficients in the universe of the space. -/
def upHom (R : Type) [CommRing R] : R ≃+ fieldCoeff.{0, u} R := AddEquiv.ulift.symm

namespace RepresentsRing

variable {u u' : PointCovering F} {c c' : (Fin (m + 1) → F) → R} {x : CohomologyGroup R F m}

theorem mono (h : RepresentsRing u c x) (hu : u ≤ u') : RepresentsRing u' c x :=
  Represents.mono h hu

theorem congr (h : RepresentsRing u c x) (hc : ∀ a, IsTuple u.nerve a → c a = c' a) :
    RepresentsRing u c' x :=
  Represents.congr h fun a ha => congrArg ULift.up (hc a ha)

theorem isCocycleOn (h : RepresentsRing u c x) : IsCocycleOn u c := fun a ha =>
  (upHom.{u} R).injective (((coboundary_comp (upHom.{u} R).toAddMonoidHom c a).symm.trans
    (Represents.coboundary_eq_zero h ha)).trans (map_zero _).symm)

theorem eq_zero_of_isCoboundaryOn {c : (Fin (m + 2) → F) → R} {x : CohomologyGroup R F (m + 1)}
    (h : RepresentsRing u c x) {b : (Fin (m + 1) → F) → R} (hb : IsCoboundaryOn u b c) : x = 0 :=
  Represents.eq_zero_of_coboundary h (fun a => ULift.up (b a)) fun a ha =>
    (coboundary_comp (upHom.{u} R).toAddMonoidHom b a).trans (congrArg ULift.up (hb a ha))

theorem exists_isCoboundaryOn {c : (Fin (m + 2) → F) → R}
    (h : RepresentsRing (m := m + 1) u c 0) :
    ∃ u', u ≤ u' ∧ ∃ b : (Fin (m + 1) → F) → R, IsCoboundaryOn u' b c := by
  obtain ⟨u', hu, b, hb⟩ := Represents.exists_coboundary h
  refine ⟨u', hu, fun a => (b a).down, fun a ha => ?_⟩
  exact (coboundary_comp (upHom.{u} R).symm.toAddMonoidHom b a).trans
    (congrArg ULift.down (hb a ha))

theorem smul (r : R) (h : RepresentsRing u c x) : RepresentsRing u (fun a => r * c a) (r • x) :=
  Represents.smul r h

/-- **Products of classes.** -/
theorem ringCup {c : (Fin (p + 1) → F) → R} {c' : (Fin (q + 1) → F) → R}
    {x : CohomologyGroup R F p} {x' : CohomologyGroup R F q} (h : p + q = n)
    (hc : RepresentsRing u c x) (hc' : RepresentsRing u c' x') :
    RepresentsRing u (cupFun h c c') (Cech.ringCup h x x') := by
  refine Represents.congr (Represents.ringCup h hc hc') fun a _ => ?_
  have h1 : seqSeg p (seqExt a) = a ∘ front h :=
    funext fun i => seqExt_apply_of_le a (by omega)
  have h2 : (seqSeg q fun i => seqExt a (p + i)) = a ∘ back h :=
    funext fun i => seqExt_apply_of_le a (by omega)
  rw [h1, h2]
  rfl

end RepresentsRing

theorem exists_representsRing (x : CohomologyGroup R F m) :
    ∃ (u : PointCovering F) (c : (Fin (m + 1) → F) → R), RepresentsRing u c x :=
  let ⟨u, c, h⟩ := exists_represents x
  ⟨u, fun a => (c a).down, h⟩

/-- **Vanishing cohomology** gives vanishing on the nerves. -/
theorem vanishes_of_subsingleton [Subsingleton (CohomologyGroup R F (m + 1))] :
    Vanishes F R (m + 1) := fun u c hc => by
  obtain ⟨x, hx⟩ := exists_class (M := fieldCoeff.{0, u} R) u (fun a => ULift.up (c a))
    fun a ha => (coboundary_comp (upHom.{u} R).toAddMonoidHom c a).trans
      (congrArg ULift.up (hc a ha))
  have h : RepresentsRing u c x := hx
  rw [Subsingleton.elim (α := CohomologyGroup R F (m + 1)) x 0] at h
  exact h.exists_isCoboundaryOn

end Products

section Odd

variable {F : Type u} [TopologicalSpace F]

/-- The reduction `ℤ/4 → ℤ/2`. -/
def fourTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _

theorem fourTwo_surjective : Function.Surjective fourTwo := ZMod.castHom_surjective _

/-- The inclusion `2 : ℤ/2 → ℤ/4`. -/
def twoFour : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨(AddMonoidHom.mulLeft (2 : ZMod 4)).comp (Int.castAddHom (ZMod 4)), by decide⟩

theorem twoFour_fourTwo : ∀ t : ZMod 4, twoFour (fourTwo t) = 2 * t := by decide

theorem twoFour_injective : Function.Injective twoFour := by decide

theorem exists_twoFour_eq : ∀ t : ZMod 4, fourTwo t = 0 → ∃ s, twoFour s = t := by decide

/-- **Squares of classes of odd degree.** If `q ≥ 2` is odd and `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`,
then `x² = 0` for every `x ∈ Ȟ^q(F; ℤ/2)`. -/
theorem ringCup_self_eq_zero_of_odd {q n : ℕ} (hq : Odd q) (hq2 : 2 ≤ q) (hn : q + q = n)
    (hF : ∀ i, q < i → i < 2 * q → Subsingleton (CohomologyGroup (ZMod 2) F i))
    (x : CohomologyGroup (ZMod 2) F q) : ringCup hn x x = 0 := by
  classical
  let _ : LinearOrder F := linearOrderOfSTO WellOrderingRel
  have hV (i : ℕ) (h1 : q ≤ i) (h2 : i + 1 < 2 * q) : Vanishes F (ZMod 2) (i + 1) := by
    have := hF (i + 1) (by omega) h2
    exact vanishes_of_subsingleton
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  obtain ⟨u, c, hc⟩ := exists_representsRing x
  have hK : Vanishes F fourTwo.toAddMonoidHom.ker (q + 1) := by
    refine (hV q le_rfl (by omega)).of_card_eq_two_pow 1 _ ?_
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup fourTwo.toAddMonoidHom.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
      fourTwo_surjective).toEquiv, Nat.card_zmod, Nat.card_zmod] at h1
    omega
  -- a lift with values in `ℤ/4`
  obtain ⟨u₁, h₁, z, hz, hzc⟩ := exists_lift fourTwo.toAddMonoidHom fourTwo_surjective hK u c
    hc.isCocycleOn
  obtain ⟨X, hX⟩ : ∃ X : CohomologyGroup (ZMod 4) F q, RepresentsRing u₁ z X :=
    exists_class (M := fieldCoeff.{0, u} (ZMod 4)) u₁ (fun a => ULift.up (z a)) fun a ha =>
      (coboundary_comp (upHom.{u} (ZMod 4)).toAddMonoidHom z a).trans
        (congrArg ULift.up (hz a ha))
  -- twice its square is a coboundary
  have hX2 : (2 : ZMod 4) • ringCup hn X X = 0 := by
    have h := ringCup_comm hn hn X X
    rw [(hq.mul hq).neg_one_pow, neg_one_smul] at h
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have h2 := (hX.ringCup hn hX).smul 2
  rw [hX2] at h2
  obtain ⟨u₂, h₂, b, hb⟩ := h2.exists_isCoboundaryOn
  -- its reduction is a coboundary
  have hbc : IsCocycleOn u₂ fun a => fourTwo (b a) := fun a ha => by
    refine (coboundary_comp fourTwo.toAddMonoidHom b a).trans ?_
    rw [hb a ha]
    exact (map_mul fourTwo _ _).trans (zero_mul _)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + q := ⟨r - q, by omega⟩
  obtain ⟨u₃, h₃, e, he⟩ := hV (m + q) (by omega) (by omega) u₂ _ hbc
  choose s hs using fourTwo_surjective
  have hw (a : Fin (m + q + 2) → F) (ha : IsTuple u₃.nerve a) :
      fourTwo (b a - coboundary (fun a => s (e a)) a) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine (he a ha).symm.trans ?_
    refine Eq.trans ?_ (coboundary_comp fourTwo.toAddMonoidHom (fun a => s (e a)) a)
    exact congrArg (coboundary · a) (funext fun a => (hs _).symm)
  let w (a : Fin (m + q + 2) → F) : ZMod 2 :=
    if h : fourTwo (b a - coboundary (fun a => s (e a)) a) = 0 then
      (exists_twoFour_eq _ h).choose else 0
  have hw' (a) (ha : IsTuple u₃.nerve a) :
      twoFour (w a) = b a - coboundary (fun a => s (e a)) a := by
    rw [show w a = (exists_twoFour_eq _ (hw a ha)).choose from dite_eq_left (hw a ha)]
    exact (exists_twoFour_eq _ (hw a ha)).choose_spec
  refine ((hc.ringCup hn hc).mono ((h₁.trans h₂).trans h₃)).eq_zero_of_isCoboundaryOn (b := w)
    fun a ha => twoFour_injective ?_
  rw [← coboundary_comp twoFour]
  refine (coboundary_congr (ψ := b - coboundary fun a => s (e a)) fun j =>
    hw' _ (ha.succAbove j)).trans ?_
  rw [coboundary_sub, coboundary_coboundary, sub_zero]
  refine (hb a (ha.anti h₃)).trans ((twoFour_fourTwo _).symm.trans ?_)
  refine congrArg twoFour ((map_mul fourTwo _ _).trans ?_)
  exact congrArg₂ (· * ·) (hzc _) (hzc _)

end Odd

end TopComb.NerveMaps
