module

public import TopComb.Cohomology.ReducedPower.Cyclic
public import TopComb.Cohomology.ReducedPower.Multilinear
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# The rotation of the variables

The cyclic group `ZMod p` of prime order rotates the variables of the operations with `p`
variables. Off the diagonal the rotation is free, and this gives:

* `ReducedPower.exists_sum_eq`: the sum of the values of an operation over all tuples from a finite
  family is the sum of the values at the constant tuples up to values of its norm.
* `ReducedPower.exists_eq_step`: a scalar-valued operation annihilated by `N` or by `T − 1` that
  vanishes on the diagonal is in the image of `T − 1`, respectively of `N`.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

/-! ### Free orbits -/

section Orbits

variable {p : ℕ} [Fact p.Prime] {X : Type*} {act : ZMod p → X → X}

theorem act_eq_self_of_ne_zero (h₀ : ∀ x, act 0 x = x)
    (h₁ : ∀ a b x, act (a + b) x = act a (act b x)) {a : ZMod p} (ha : a ≠ 0) {x : X}
    (hx : act a x = x) (b : ZMod p) : act b x = x := by
  have key : ∀ i : ℕ, act (i * a) x = x := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero, zero_mul, h₀]
    | succ i ih => rw [Nat.cast_succ, add_mul, one_mul, h₁, hx, ih]
  have h := key (b * a⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha, mul_one] at h

/-- **An equivariant function to the group** off the fixed points. -/
theorem exists_orbit_coordinate (h₀ : ∀ x, act 0 x = x)
    (h₁ : ∀ a b x, act (a + b) x = act a (act b x)) :
    ∃ θ : X → ZMod p, ∀ x, act 1 x ≠ x → ∀ a, θ (act a x) = a + θ x := by
  let r : Setoid X :=
    { r := fun x y => ∃ a, act a x = y
      iseqv := ⟨fun x => ⟨0, h₀ x⟩, fun {x y} ⟨a, ha⟩ => ⟨-a, by
        rw [← ha, ← h₁, neg_add_cancel, h₀]⟩, fun {x y z} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b + a, by
          rw [h₁, ha, hb]⟩⟩ }
  have hr : ∀ x, ∃ a, act a (Quotient.out (Quotient.mk r x)) = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk r x))
  choose θ hθ using hr
  refine ⟨θ, fun x hx a => ?_⟩
  have e : Quotient.mk r (act a x) = Quotient.mk r x :=
    (Quotient.sound (show r x (act a x) from ⟨a, rfl⟩)).symm
  have h := hθ (act a x)
  rw [e] at h
  have h' : act (a + θ x) (Quotient.out (Quotient.mk r x)) = act a x := by rw [h₁, hθ]
  by_contra hne
  refine hx ?_
  have hf : act (θ (act a x) - (a + θ x)) x = x := by
    have h₂ : act (θ (act a x) - (a + θ x)) (act a x) = act a x := by
      have h₃ := h₁ (θ (act a x) - (a + θ x)) (a + θ x) (Quotient.out (Quotient.mk r x))
      rw [sub_add_cancel, h, h'] at h₃
      exact h₃.symm
    have h₃ := congrArg (act (-a)) h₂
    rw [← h₁, ← h₁, ← h₁, neg_add_cancel, h₀] at h₃
    rwa [show -a + (θ (act a x) - (a + θ x)) + a = θ (act a x) - (a + θ x) by ring] at h₃
  exact act_eq_self_of_ne_zero h₀ h₁ (sub_ne_zero.2 hne) hf 1

/-- **A sum over a set with an action** is the sum over the fixed points and over free orbits. -/
theorem exists_sum_orbits [Fintype X] [DecidableEq X] (h₀ : ∀ x, act 0 x = x)
    (h₁ : ∀ a b x, act (a + b) x = act a (act b x)) :
    ∃ S : Finset X, ∀ {A : Type} [AddCommGroup A] (f : X → A),
      ∑ x, f x = ∑ x with act 1 x = x, f x + ∑ x ∈ S, ∑ a, f (act a x) := by
  obtain ⟨θ, hθ⟩ := exists_orbit_coordinate h₀ h₁
  refine ⟨univ.filter fun x => act 1 x ≠ x ∧ θ x = 0, fun {A} _ f => ?_⟩
  rw [← sum_filter_add_sum_filter_not univ fun x => act 1 x = x]
  refine congrArg (_ + ·) ?_
  have hn : ∀ x, act 1 x ≠ x → ∀ a, act 1 (act a x) ≠ act a x := by
    intro x hx a h
    refine hx ?_
    rw [← h₁, add_comm, h₁] at h
    have := congrArg (act (-a)) h
    rwa [← h₁, ← h₁, neg_add_cancel, zero_add, ← h₁, neg_add_cancel, h₀] at this
  rw [← sum_product']
  symm
  refine sum_nbij' (fun x => act x.2 x.1) (fun x => (act (-θ x) x, θ x)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx ⊢
    exact hn _ hx.1 _
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx ⊢
    exact ⟨hn _ hx _, by rw [hθ x hx, neg_add_cancel]⟩
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hθ _ hx.1, hx.2, add_zero, ← h₁, neg_add_cancel, h₀]
    · dsimp only
      rw [hθ _ hx.1, hx.2, add_zero]
  · intro x hx
    dsimp only
    rw [← h₁, add_neg_cancel, h₀]
  · exact fun _ _ => rfl

/-- **Invariant functions are norms** if they vanish at the fixed points. -/
theorem exists_eq_sum_act {A : Type*} [AddCommGroup A] (h₀ : ∀ x, act 0 x = x)
    (h₁ : ∀ a b x, act (a + b) x = act a (act b x)) (f : X → A) (hf : ∀ a x, f (act a x) = f x)
    (hfix : ∀ x, act 1 x = x → f x = 0) : ∃ g : X → A, ∀ x, f x = ∑ a, g (act a x) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_orbit_coordinate h₀ h₁
  refine ⟨fun x => if θ x = 0 then f x else 0, fun x => ?_⟩
  by_cases hx : act 1 x = x
  · rw [hfix x hx, eq_comm]
    refine sum_eq_zero fun a _ => ?_
    dsimp only
    rw [hf, hfix x hx, ite_self]
  · rw [sum_eq_single (-θ x)]
    · dsimp only
      rw [hθ x hx, neg_add_cancel, ite_eq_left rfl, hf]
    · intro a _ ha
      dsimp only
      rw [hθ x hx, ite_eq_right]
      exact fun h => ha (eq_neg_of_add_eq_zero_left h)
    · exact fun h => absurd (mem_univ _) h

/-- **Functions of norm zero are differences** if they vanish at the fixed points. -/
theorem exists_eq_act_sub {A : Type*} [AddCommGroup A] (h₀ : ∀ x, act 0 x = x)
    (h₁ : ∀ a b x, act (a + b) x = act a (act b x)) (f : X → A) (hf : ∀ x, ∑ a, f (act a x) = 0)
    (hfix : ∀ x, act 1 x = x → f x = 0) : ∃ g : X → A, ∀ x, f x = g (act 1 x) - g x := by
  classical
  obtain ⟨θ, hθ⟩ := exists_orbit_coordinate h₀ h₁
  refine ⟨fun x => ∑ l ∈ range (θ x).val, f (act ((l : ZMod p) - θ x) x), fun x => ?_⟩
  by_cases hx : act 1 x = x
  · dsimp only
    rw [hx, sub_self, hfix x hx]
  dsimp only
  rw [hθ x hx]
  have e : ∀ l : ZMod p, act (l - (1 + θ x)) (act 1 x) = act (l - θ x) x := fun l => by
    rw [← h₁, show l - (1 + θ x) + 1 = l - θ x by ring]
  simp only [e]
  have hl : f (act (((θ x).val : ZMod p) - θ x) x) = f x := by
    rw [ZMod.natCast_zmod_val, sub_self, h₀]
  rcases lt_or_ge ((θ x).val + 1) p with h | h
  · have hv : (1 + θ x).val = (θ x).val + 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (θ x), add_comm, ← Nat.cast_one, ← Nat.cast_add]
      exact ZMod.val_cast_of_lt h
    rw [hv, sum_range_succ, hl, add_sub_cancel_left]
  · have hp : (θ x).val + 1 = p := le_antisymm (ZMod.val_lt _) h
    have hv : 1 + θ x = 0 := by
      have := congrArg (Nat.cast (R := ZMod p)) hp
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one, add_comm] at this
    rw [hv, ZMod.val_zero, range_zero, sum_empty, zero_sub, eq_neg_iff_add_eq_zero, ← hl, add_comm,
      ← sum_range_succ, hp, ← hf x]
    refine sum_nbij' (fun l => (l : ZMod p) - θ x) (fun a => (a + θ x).val) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_univ _
    · exact fun a _ => mem_range.2 (ZMod.val_lt _)
    · intro l hl
      rw [sub_add_cancel, ZMod.val_cast_of_lt (mem_range.1 hl)]
    · intro a _
      rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    · exact fun _ _ => rfl

end Orbits

/-! ### The rotation -/

variable {F : Type} [CommRing F] {V W : SimplicialModule F} {M : CosimplicialModule F} {p : ℕ}

/-- **The rotation of the variables**: `(Tᵃ φ)(x) = φ (i ↦ x (i + a))`. -/
def rotation (p : ℕ) (V : SimplicialModule F) (M : CosimplicialModule F) :
    CyclicAction p (multi V M (ZMod p)) where
  act a := rename V M (Equiv.addRight a)
  act_zero φ := MultilinearMap.ext fun x => congrArg φ (funext fun i => congrArg x (add_zero i))
  act_add a b m φ := MultilinearMap.ext fun x => congrArg φ (funext fun i => congrArg x (by
    change i + (a + b) = i + b + a
    ring))

theorem rotation_apply (a : ZMod p) {m : ℕ} (φ : (multi V M (ZMod p)).obj m)
    (x : ZMod p → V.obj m) :
    ((rotation p V M).act a).app m φ x = φ fun i => x (i + a) :=
  rfl

theorem norm_rotation_apply [NeZero p] {m : ℕ} (φ : (multi V M (ZMod p)).obj m)
    (x : ZMod p → V.obj m) :
    (rotation p V M).norm.app m φ x = ∑ a, φ fun i => x (i + a) := by
  rw [CyclicAction.norm_apply, sum_apply]
  rfl

theorem diag_rotation (a : ZMod p) {m : ℕ} (φ : (multi V M (ZMod p)).obj m) :
    (diag V M (ZMod p)).app m (((rotation p V M).act a).app m φ) = (diag V M (ZMod p)).app m φ :=
  rfl

/-- The differences `T φ − φ` and the norms vanish on the diagonal. -/
theorem diag_step [NeZero p] (hp : (p : F) = 0) (j : ℕ) {m : ℕ}
    (φ : (multi V M (ZMod p)).obj m) :
    (diag V M (ZMod p)).app m (((rotation p V M).step j).app m φ) = 0 := by
  by_cases h : Even j
  · rw [CyclicAction.step_of_even h, CyclicAction.norm_apply, map_sum]
    refine (sum_congr rfl fun a _ => diag_rotation a φ).trans ?_
    rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul F, hp, zero_smul]
  · rw [CyclicAction.step_of_odd h, CyclicAction.diff_apply, map_sub, diag_rotation, sub_self]

/-- **The sum over all tuples** from a finite family of natural maps: up to values of the norm of
`φ` only the constant tuples contribute. -/
theorem exists_sum_eq [Fact p.Prime] {β : Type} [Fintype β] [DecidableEq β] :
    ∃ S : Finset (ZMod p → β), ∀ (s : β → SimplicialModule.Hom W V) {m : ℕ}
      (φ : (multi V M (ZMod p)).obj m),
      ∑ t : ZMod p → β, (evaluate M fun i => s (t i)).app m φ =
        ∑ b, (evaluate M fun _ : ZMod p => s b).app m φ +
          ∑ t ∈ S, (evaluate M fun i => s (t i)).app m ((rotation p V M).norm.app m φ) := by
  obtain ⟨S, hS⟩ := exists_sum_orbits (p := p) (X := ZMod p → β)
    (act := fun a t i => t (i + a)) (fun t => funext fun i => congrArg t (add_zero i))
    (fun a b t => funext fun i => congrArg t (by ring))
  refine ⟨S, fun s m φ => ?_⟩
  rw [hS]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun t _ => ?_)
  · symm
    refine sum_nbij' (fun b _ => b) (fun t => t 0) ?_ ?_ ?_ ?_ ?_
    · exact fun b _ => mem_filter.2 ⟨mem_univ _, rfl⟩
    · exact fun _ _ => mem_univ _
    · exact fun _ _ => rfl
    · intro t ht
      have h : ∀ i : ZMod p, t (i + 1) = t i := congrFun (mem_filter.1 ht).2
      have key : ∀ i : ℕ, t (i : ZMod p) = t 0 := by
        intro i
        induction i with
        | zero => rw [Nat.cast_zero]
        | succ i ih => rw [Nat.cast_succ, h, ih]
      refine funext fun i => ?_
      rw [← ZMod.natCast_zmod_val i, key]
    · exact fun _ _ => rfl
  · rw [CyclicAction.norm_apply, map_sum]
    rfl

/-- A multilinear map with prescribed values on the tuples of a finite basis. -/
theorem exists_multilinear_of_basis {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E]
    {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι] (b : Module.Basis β F E)
    (g : (ι → β) → F) :
    ∃ ψ : MultilinearMap (RingHom.id F) (fun _ : ι => E) F, ∀ v, ψ (fun i => b (v i)) = g v := by
  classical
  refine ⟨∑ v : ι → β, g v • (MultilinearMap.mkPiAlgebra F ι F).compLinearMap
    fun i => b.coord (v i), fun v => ?_⟩
  rw [sum_apply, sum_eq_single v]
  · change g v * ∏ i, b.coord (v i) (b (v i)) = g v
    rw [prod_eq_one, mul_one]
    intro i _
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    change g w * ∏ i, b.coord (w i) (b (v i)) = 0
    rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hi]
  · exact fun h => absurd (mem_univ _) h

/-- **Exactness of the resolution off the diagonal**: a scalar-valued operation that is annihilated
by `N` or `T − 1` and vanishes on the diagonal is in the image of the preceding map. -/
theorem exists_eq_step {F : Type} [Field F] {V : SimplicialModule F} [Fact p.Prime] (j : ℕ) {m : ℕ}
    [FiniteDimensional F (V.obj m)]
    (φ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m)
    (h : ((rotation p V (CosimplicialModule.unit F)).step j).app m φ = 0)
    (hd : (diag V (CosimplicialModule.unit F) (ZMod p)).app m φ = 0) :
    ∃ ψ, φ = ((rotation p V (CosimplicialModule.unit F)).step (j + 1)).app m ψ := by
  let b := Module.finBasis F (V.obj m)
  let act : ZMod p → (ZMod p → Fin (Module.finrank F (V.obj m))) →
    (ZMod p → Fin (Module.finrank F (V.obj m))) := fun a t i => t (i + a)
  have h₀ : ∀ t, act 0 t = t := fun t => funext fun i => congrArg t (add_zero i)
  have h₁ : ∀ a c t, act (a + c) t = act a (act c t) := fun a c t =>
    funext fun i => congrArg t (by ring)
  have hfix : ∀ t, act 1 t = t → φ (fun i => b (t i)) = 0 := by
    intro t ht
    have key : ∀ i : ℕ, t (i : ZMod p) = t 0 := by
      intro i
      induction i with
      | zero => rw [Nat.cast_zero]
      | succ i ih => rw [Nat.cast_succ, ← ih]; exact congrFun ht _
    have e : (fun i => b (t i)) = fun _ => b (t 0) := funext fun i => by
      rw [← ZMod.natCast_zmod_val i, key]
    rw [e]
    exact congrFun hd (b (t 0))
  by_cases hj : Even j
  · rw [CyclicAction.step_of_even hj] at h
    rw [CyclicAction.step_of_odd (by rw [Nat.even_add_one, not_not]; exact hj)]
    obtain ⟨g, hg⟩ := exists_eq_act_sub h₀ h₁ (fun t => (φ fun i => b (t i) : F))
      (fun t => (norm_rotation_apply φ fun i => b (t i)).symm.trans
        (congrArg (fun χ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m =>
          (χ fun i => b (t i) : F)) h)) hfix
    obtain ⟨ψ, hψ⟩ := exists_multilinear_of_basis b g
    refine ⟨ψ, Module.Basis.ext_multilinear (fun _ => b) fun t => ?_⟩
    refine (hg t).trans ?_
    rw [← hψ, ← hψ]
    rfl
  · rw [CyclicAction.step_of_odd hj, CyclicAction.diff_apply, sub_eq_zero] at h
    rw [CyclicAction.step_of_even (by rw [Nat.even_add_one]; exact hj)]
    have h' : ∀ a : ZMod p, ((rotation p V (CosimplicialModule.unit F)).act a).app m φ = φ := by
      have key : ∀ i : ℕ,
          ((rotation p V (CosimplicialModule.unit F)).act (i : ZMod p)).app m φ = φ := by
        intro i
        induction i with
        | zero => rw [Nat.cast_zero, CyclicAction.act_zero]
        | succ i ih => rw [Nat.cast_succ, CyclicAction.act_add, h, ih]
      intro a
      rw [← ZMod.natCast_zmod_val a, key]
    obtain ⟨g, hg⟩ := exists_eq_sum_act h₀ h₁ (fun t => (φ fun i => b (t i) : F))
      (fun a t => congrArg (fun χ : (multi V (CosimplicialModule.unit F) (ZMod p)).obj m =>
          (χ fun i => b (t i) : F)) (h' a)) hfix
    obtain ⟨ψ, hψ⟩ := exists_multilinear_of_basis b g
    refine ⟨ψ, Module.Basis.ext_multilinear (fun _ => b) fun t => ?_⟩
    refine (hg t).trans ((sum_congr rfl fun a _ => (hψ _).symm).trans
      (norm_rotation_apply (V := V) (M := CosimplicialModule.unit F) ψ fun i => b (t i)).symm)

end TopComb.ReducedPower
