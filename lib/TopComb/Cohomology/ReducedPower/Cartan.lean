module

public import TopComb.Cohomology.ReducedPower.Operations

@[expose] public section

/-!
# The Cartan formula for the power operations

For an odd prime number `p` the power operations of a cup product are the sums of the products of
the power operations of the factors, up to coboundaries of natural functions.

* `ReducedPower.mixed`: the products of the terms of two resolving families, according to a diagonal
  approximation of the standard resolution of the cyclic group, and `ReducedPower.mixed_step`, its
  compatibility with the resolution.
* `ReducedPower.power_cup_mem_cob`: the Cartan formula.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

/-! ### Two sums over triangles -/

theorem sum_triangle_right {A : Type*} [AddCommGroup A] (g : ℕ → ℕ → A) (n : ℕ) :
    ∑ s ∈ range n, ∑ r ∈ range s, (g r (s + 1) - g r s) =
      ∑ r ∈ range n, g r n - ∑ r ∈ range n, g r (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun r => g r (n + 1)),
      sum_range_succ (fun r => g r (r + 1)), sum_sub_distrib]
    abel

theorem sum_triangle_both {A : Type*} [AddCommGroup A] (g : ℕ → ℕ → A) (n : ℕ) :
    ∑ s ∈ range n, ∑ r ∈ range s, (g (r + 1) (s + 1) - g r s) =
      ∑ r ∈ range n, g r n - g 0 n - ∑ s ∈ range n, g 0 s + g 0 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ' (fun r => g r (n + 1)),
      sum_range_succ (fun s => g 0 s), sum_sub_distrib]
    abel

variable {p : ℕ} [Fact p.Prime]

theorem sum_zmod {A : Type*} [AddCommMonoid A] (f : ZMod p → A) :
    ∑ a, f a = ∑ r ∈ range p, f (r : ZMod p) := by
  refine sum_nbij' (fun s => s.val) (fun i => (i : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · exact fun s _ => mem_range.2 (ZMod.val_lt s)
  · exact fun i _ => mem_univ _
  · exact fun s _ => ZMod.natCast_zmod_val s
  · exact fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)
  · exact fun s _ => by rw [ZMod.natCast_zmod_val]

/-! ### Operations in two families of variables -/

variable (p) in
/-- **The scalar-valued operations** in `p` cocycles of degree `k` and `p` cocycles of degree
`l`. -/
abbrev PairOperations (k l : ℕ) : CosimplicialModule (ZMod p) :=
  multi (cocycles (ZMod p) k) (Operations p l) (ZMod p)

variable (p) in
/-- **The simultaneous rotation** of both families of variables. -/
def pairRotation (k l : ℕ) : CyclicAction p (PairOperations p k l) where
  act a :=
    { app := fun m =>
        { toFun := fun φ => (((operationRotation p l).act a).app m).compMultilinearMap
            (φ.domDomCongr (Equiv.addRight a))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ => rfl }
  act_zero φ := MultilinearMap.ext fun x => MultilinearMap.ext fun y => by
    change (φ (fun i => x (i + 0)) : MultilinearMap (RingHom.id _) _ _) (fun i => y (i + 0)) = _
    simp only [add_zero]
  act_add a b m φ := MultilinearMap.ext fun x => MultilinearMap.ext fun y => by
    change (φ (fun i => x (i + (a + b))) : MultilinearMap (RingHom.id _) _ _)
      (fun i => y (i + (a + b))) = (φ (fun i => x (i + b + a)) : MultilinearMap (RingHom.id _) _ _)
        (fun i => y (i + b + a))
    simp only [add_assoc, add_comm a b]

/-- The exterior product of scalar-valued operations. -/
abbrev times {k l : ℕ} (m : ℕ) {a b : ℕ} (φ : (Operations p k).obj a) (ψ : (Operations p l).obj b) :
    (PairOperations p k l).obj m :=
  cross (cocycles (ZMod p) k) (cocycles (ZMod p) l) (ZMod p) a b m φ ψ

theorem act_times {k l : ℕ} (m : ℕ) {a b : ℕ} (φ : (Operations p k).obj a)
    (ψ : (Operations p l).obj b) (r : ZMod p) :
    ((pairRotation p k l).act r).app m (times m φ ψ) =
      times m (((operationRotation p k).act r).app a φ) (((operationRotation p l).act r).app b ψ) :=
  rfl

/-- **The mixed products** `φ × ψ` for `i` even, `φ × T ψ` for `i` odd and `j` even, and
`∑_{r < s} Tʳ φ × Tˢ ψ` for `i` and `j` odd. -/
def mixed {k l : ℕ} (i j m : ℕ) {a b : ℕ} (φ : (Operations p k).obj a)
    (ψ : (Operations p l).obj b) : (PairOperations p k l).obj m :=
  if Even i then times m φ ψ else
    if Even j then times m φ (((operationRotation p l).act 1).app b ψ) else
      ∑ s ∈ range p, ∑ r ∈ range s, times m (((operationRotation p k).act (r : ZMod p)).app a φ)
        (((operationRotation p l).act (s : ZMod p)).app b ψ)

section Mixed

variable {k l : ℕ} {i j m a b : ℕ} (φ : (Operations p k).obj a) (ψ : (Operations p l).obj b)

theorem mixed_of_even (hi : Even i) : mixed i j m φ ψ = times m φ ψ :=
  ite_eq_left hi

theorem mixed_of_odd_even (hi : ¬ Even i) (hj : Even j) :
    mixed i j m φ ψ = times m φ (((operationRotation p l).act 1).app b ψ) :=
  (ite_eq_right hi).trans (ite_eq_left hj)

theorem mixed_of_odd_odd (hi : ¬ Even i) (hj : ¬ Even j) :
    mixed i j m φ ψ = ∑ s ∈ range p, ∑ r ∈ range s,
      times m (((operationRotation p k).act (r : ZMod p)).app a φ)
        (((operationRotation p l).act (s : ZMod p)).app b ψ) :=
  (ite_eq_right hi).trans (ite_eq_right hj)

omit [Fact p.Prime] in
theorem times_zero_left : times m (0 : (Operations p k).obj a) ψ = 0 := by
  rw [times, map_zero, LinearMap.zero_apply]

omit [Fact p.Prime] in
theorem times_zero_right : times m φ (0 : (Operations p l).obj b) = 0 :=
  map_zero _

theorem mixed_zero_left : mixed i j m (0 : (Operations p k).obj a) ψ = 0 := by
  by_cases hi : Even i
  · rw [mixed_of_even _ _ hi, times_zero_left]
  · by_cases hj : Even j
    · rw [mixed_of_odd_even _ _ hi hj, times_zero_left]
    · rw [mixed_of_odd_odd _ _ hi hj]
      refine sum_eq_zero fun s _ => sum_eq_zero fun r _ => ?_
      rw [map_zero, times_zero_left]

theorem mixed_zero_right : mixed i j m φ (0 : (Operations p l).obj b) = 0 := by
  by_cases hi : Even i
  · rw [mixed_of_even _ _ hi, times_zero_right]
  · by_cases hj : Even j
    · rw [mixed_of_odd_even _ _ hi hj, map_zero, times_zero_right]
    · rw [mixed_of_odd_odd _ _ hi hj]
      refine sum_eq_zero fun s _ => sum_eq_zero fun r _ => ?_
      rw [map_zero, times_zero_right]

/-- **The Leibniz rule** for the mixed products. -/
theorem d_mixed (h : a + b = m) :
    (PairOperations p k l).d m (mixed i j m φ ψ) =
      mixed i j (m + 1) ((Operations p k).d a φ) ψ +
        (-1 : ZMod p) ^ a • mixed i j (m + 1) φ ((Operations p l).d b ψ) := by
  subst h
  by_cases hi : Even i
  · rw [mixed_of_even _ _ hi, mixed_of_even _ _ hi, mixed_of_even _ _ hi]
    exact d_cross _ _ _ _
  · by_cases hj : Even j
    · rw [mixed_of_odd_even _ _ hi hj, mixed_of_odd_even _ _ hi hj, mixed_of_odd_even _ _ hi hj,
        CosimplicialModule.Hom.app_d]
      exact d_cross _ _ _ _
    · rw [mixed_of_odd_odd _ _ hi hj, mixed_of_odd_odd _ _ hi hj, mixed_of_odd_odd _ _ hi hj,
        map_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [map_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [CosimplicialModule.Hom.app_d, CosimplicialModule.Hom.app_d]
      exact d_cross _ _ _ _

omit [Fact p.Prime] in
theorem times_sum_left {ι : Type*} (S : Finset ι) (f : ι → (Operations p k).obj a) :
    times m (∑ r ∈ S, f r) ψ = ∑ r ∈ S, times m (f r) ψ := by
  rw [times, map_sum, LinearMap.sum_apply]

omit [Fact p.Prime] in
theorem times_sum_right {ι : Type*} (S : Finset ι) (f : ι → (Operations p l).obj b) :
    times m φ (∑ r ∈ S, f r) = ∑ r ∈ S, times m φ (f r) :=
  map_sum _ _ _

theorem times_sub_left (φ' : (Operations p k).obj a) :
    times m (φ - φ') ψ = times m φ ψ - times m φ' ψ := by
  rw [times, map_sub, LinearMap.sub_apply]

theorem times_sub_right (ψ' : (Operations p l).obj b) :
    times m φ (ψ - ψ') = times m φ ψ - times m φ ψ' :=
  map_sub _ _ _

/-- **The compatibility of the mixed products with the resolution.** -/
theorem mixed_step :
    mixed (i + 1) j m (((operationRotation p k).step (i + 1)).app a φ) ψ +
        (-1 : ZMod p) ^ i • mixed i (j + 1) m φ (((operationRotation p l).step (j + 1)).app b ψ) =
      ((pairRotation p k l).step (i + j + 1)).app m (mixed i j m φ ψ) := by
  let g : ℕ → ℕ → (PairOperations p k l).obj m := fun r s =>
    times m (((operationRotation p k).act (r : ZMod p)).app a φ)
      (((operationRotation p l).act (s : ZMod p)).app b ψ)
  have hg0 : ∀ s : ℕ, g 0 s = times m φ (((operationRotation p l).act (s : ZMod p)).app b ψ) :=
    fun s => by
      change times m (((operationRotation p k).act ((0 : ℕ) : ZMod p)).app a φ) _ = _
      rw [Nat.cast_zero, CyclicAction.act_zero]
  have hgp : ∀ r : ℕ, g r p = times m (((operationRotation p k).act (r : ZMod p)).app a φ) ψ :=
    fun r => by
      change times m _ (((operationRotation p l).act ((p : ℕ) : ZMod p)).app b ψ) = _
      rw [ZMod.natCast_self, CyclicAction.act_zero]
  have hg00 : g 0 0 = times m φ ψ := by rw [hg0, Nat.cast_zero, CyclicAction.act_zero]
  have hact : ∀ r s : ℕ, ((pairRotation p k l).act 1).app m (g r s) = g (r + 1) (s + 1) := by
    intro r s
    rw [act_times, ← CyclicAction.act_add, ← CyclicAction.act_add, add_comm, ← Nat.cast_succ,
      add_comm, ← Nat.cast_succ]
  have hnorm : ∀ s : ℕ, (pairRotation p k l).norm.app m (g 0 s) =
      ∑ r ∈ range p, g r (r + s) := by
    intro s
    rw [CyclicAction.norm_apply, sum_zmod]
    refine sum_congr rfl fun r _ => ?_
    rw [act_times, ← CyclicAction.act_add, ← CyclicAction.act_add, Nat.cast_zero, add_zero,
      ← Nat.cast_add]
  have hN₁ : times m ((operationRotation p k).norm.app a φ) ψ = ∑ r ∈ range p, g r p := by
    rw [CyclicAction.norm_apply, sum_zmod, times_sum_left]
    exact sum_congr rfl fun r _ => (hgp r).symm
  have hN₂ : times m φ ((operationRotation p l).norm.app b ψ) = ∑ s ∈ range p, g 0 s := by
    rw [CyclicAction.norm_apply, sum_zmod, times_sum_right]
    exact sum_congr rfl fun r _ => (hg0 r).symm
  by_cases hi : Even i <;> by_cases hj : Even j
  · have hi' : ¬ Even (i + 1) := by rw [Nat.even_add_one, not_not]; exact hi
    have hj' : ¬ Even (j + 1) := by rw [Nat.even_add_one, not_not]; exact hj
    have hij : ¬ Even (i + j + 1) := by rw [Nat.even_add_one, not_not]; exact hi.add hj
    rw [mixed_of_odd_even _ _ hi' hj, mixed_of_even _ _ hi, mixed_of_even _ _ hi,
      CyclicAction.step_of_odd hi', CyclicAction.step_of_odd hj', CyclicAction.step_of_odd hij,
      hi.neg_one_pow, one_smul, CyclicAction.diff_apply, CyclicAction.diff_apply,
      CyclicAction.diff_apply, times_sub_left, times_sub_right, act_times]
    abel
  · have hi' : ¬ Even (i + 1) := by rw [Nat.even_add_one, not_not]; exact hi
    have hj' : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
    have hij : Even (i + j + 1) := by
      rw [Nat.even_add_one, Nat.even_add]
      exact fun h => hj (h.1 hi)
    rw [mixed_of_odd_odd _ _ hi' hj, mixed_of_even _ _ hi, mixed_of_even _ _ hi,
      CyclicAction.step_of_odd hi', CyclicAction.step_of_even hj', CyclicAction.step_of_even hij,
      hi.neg_one_pow, one_smul, ← hg00, hnorm, hN₂, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [CyclicAction.diff_apply]
    have e : ∀ r : ℕ, times m (((operationRotation p k).act (r : ZMod p)).app a
        (((operationRotation p k).act 1).app a φ - φ))
          (((operationRotation p l).act (s : ZMod p)).app b ψ) = g (r + 1) s - g r s := by
      intro r
      rw [map_sub, times_sub_left, ← CyclicAction.act_add, ← Nat.cast_succ]
    rw [sum_congr rfl fun r _ => e r, sum_range_sub fun r => g r s, add_zero]
    abel
  · have hi' : Even (i + 1) := by rw [Nat.even_add_one]; exact hi
    have hj' : ¬ Even (j + 1) := by rw [Nat.even_add_one, not_not]; exact hj
    have hij : Even (i + j + 1) := by
      rw [Nat.even_add_one, Nat.even_add]
      exact fun h => hi (h.2 hj)
    rw [mixed_of_even _ _ hi', mixed_of_odd_odd _ _ hi hj', mixed_of_odd_even _ _ hi hj,
      CyclicAction.step_of_even hi', CyclicAction.step_of_odd hj', CyclicAction.step_of_even hij,
      (Nat.not_even_iff_odd.1 hi).neg_one_pow, neg_one_smul, hN₁,
      show times m φ (((operationRotation p l).act 1).app b ψ) = g 0 1 by rw [hg0, Nat.cast_one],
      hnorm]
    have e : ∀ s r : ℕ, times m (((operationRotation p k).act (r : ZMod p)).app a φ)
        (((operationRotation p l).act (s : ZMod p)).app b
          ((operationRotation p l).diff.app b ψ)) = g r (s + 1) - g r s := by
      intro s r
      rw [CyclicAction.diff_apply, map_sub, times_sub_right, ← CyclicAction.act_add,
        ← Nat.cast_succ]
    rw [sum_congr rfl fun s _ => sum_congr rfl fun r _ => e s r, sum_triangle_right]
    abel
  · have hi' : Even (i + 1) := by rw [Nat.even_add_one]; exact hi
    have hj' : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
    have hij : ¬ Even (i + j + 1) := by
      rw [Nat.even_add_one, not_not, Nat.even_add]
      exact ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    rw [mixed_of_even _ _ hi', mixed_of_odd_even _ _ hi hj', mixed_of_odd_odd _ _ hi hj,
      CyclicAction.step_of_even hi', CyclicAction.step_of_even hj', CyclicAction.step_of_odd hij,
      (Nat.not_even_iff_odd.1 hi).neg_one_pow, neg_one_smul, hN₁, CyclicAction.act_norm, hN₂,
      CyclicAction.diff_apply, map_sum]
    have e : ∀ s : ℕ, ((pairRotation p k l).act 1).app m (∑ r ∈ range s, g r s) =
        ∑ r ∈ range s, g (r + 1) (s + 1) := by
      intro s
      rw [map_sum]
      exact sum_congr rfl fun r _ => hact r s
    rw [sum_congr rfl fun s _ => e s, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine Eq.trans ?_ (sum_triangle_both g p).symm
    have h0p : g 0 p = g 0 0 := by
      rw [hg0, hg00, ZMod.natCast_self, CyclicAction.act_zero]
    rw [h0p]
    abel

end Mixed

/-! ### The product of resolving families -/

/-- **The product of two resolving families.** -/
def productFamily {k l : ℕ} (A : ∀ m, (Operations p k).obj m) (B : ∀ m, (Operations p l).obj m)
    (m : ℕ) : (PairOperations p k l).obj m :=
  ∑ x ∈ antidiagonal m, mixed x.1 x.2 m (A x.1) (B x.2)

/-- The product of two resolving families is a resolving family. -/
theorem isResolving_productFamily {k l : ℕ} {A : ∀ m, (Operations p k).obj m}
    {B : ∀ m, (Operations p l).obj m} (hA : (operationRotation p k).IsResolving A)
    (hB : (operationRotation p l).IsResolving B)
    (hA₀ : ((operationRotation p k).step (0 + 1)).app 0 (A 0) = 0)
    (hB₀ : ((operationRotation p l).step (0 + 1)).app 0 (B 0) = 0) :
    (pairRotation p k l).IsResolving (productFamily A B) := by
  intro m
  let G : ℕ × ℕ → (PairOperations p k l).obj (m + 1) := fun x =>
    mixed (x.1 + 1) x.2 (m + 1) (((operationRotation p k).step (x.1 + 1)).app x.1 (A x.1)) (B x.2)
  let H : ℕ × ℕ → (PairOperations p k l).obj (m + 1) := fun x =>
    (-1 : ZMod p) ^ x.1 • mixed x.1 (x.2 + 1) (m + 1) (A x.1)
      (((operationRotation p l).step (x.2 + 1)).app x.2 (B x.2))
  have h₁ : (PairOperations p k l).d m (productFamily A B m) =
      ∑ x ∈ antidiagonal m, (G (x.1 + 1, x.2) + H (x.1, x.2 + 1)) := by
    rw [productFamily, map_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [d_mixed _ _ (mem_antidiagonal.1 hx), hA x.1, hB x.2]
    refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
    · change _ = mixed (x.1 + 1 + 1) x.2 (m + 1)
        (((operationRotation p k).step (x.1 + 1 + 1)).app (x.1 + 1) (A (x.1 + 1))) (B x.2)
      rw [CyclicAction.step_add_two, mixed, mixed]
      simp only [Nat.even_add_one, not_not]
    · change _ = mixed x.1 (x.2 + 1 + 1) (m + 1) (A x.1)
        (((operationRotation p l).step (x.2 + 1 + 1)).app (x.2 + 1) (B (x.2 + 1)))
      rw [CyclicAction.step_add_two, mixed, mixed]
      simp only [Nat.even_add_one, not_not]
  have h₂ : ((pairRotation p k l).step m).app (m + 1) (productFamily A B (m + 1)) =
      ∑ x ∈ antidiagonal (m + 1), (G x + H x) := by
    rw [productFamily, map_sum]
    refine sum_congr rfl fun x hx => ?_
    refine Eq.trans ?_ (mixed_step (i := x.1) (j := x.2) (m := m + 1) (A x.1) (B x.2)).symm
    rw [mem_antidiagonal.1 hx, CyclicAction.step_add_two]
  have hG : G (0, m + 1) = 0 := by
    change mixed _ _ _ (((operationRotation p k).step (0 + 1)).app 0 (A 0)) _ = _
    rw [hA₀, mixed_zero_left]
  have hH : H (m + 1, 0) = 0 := by
    change _ • mixed _ _ _ _ (((operationRotation p l).step (0 + 1)).app 0 (B 0)) = _
    rw [hB₀, mixed_zero_right, smul_zero]
  rw [h₁, h₂, sum_add_distrib, sum_add_distrib, Finset.Nat.sum_antidiagonal_succ, hG, zero_add,
    Finset.Nat.sum_antidiagonal_succ', hH, zero_add]

theorem step_powerFamily_zero {k : ℕ} (hk : Even k) :
    ((operationRotation p k).step (0 + 1)).app 0 (powerFamily p k 0) = 0 := by
  have h := isPowerFamily (p := p) hk
  rw [CyclicAction.step_of_odd (by decide)]
  rcases Nat.eq_zero_or_pos k with rfl | h₀
  · rw [CyclicAction.diff_apply, sub_eq_zero]
    have e : powerFamily p 0 0 = topOperation (ZMod p) p 0 := h.top
    rw [e]
    refine MultilinearMap.ext fun c => ?_
    have hseg : ∀ s : ZMod p, seg 0 (s.val * 0) (p * 0) = OrderHom.id := fun s =>
      cell_ext fun x => by
        have h₁ := (seg 0 (s.val * 0) (p * 0) x).2
        have h₂ := ((OrderHom.id : Cell 0 0) x).2
        omega
    refine Fintype.prod_equiv (Equiv.addRight 1) _ _ fun s => ?_
    exact congrArg (c (s + 1)).1 ((hseg s).trans (hseg (s + 1)).symm)
  · exact h.resolving.diff_zero ((concentrated_operations k).exactAt 0
      (Nat.mul_pos (Fact.out (p := p.Prime)).pos h₀).ne)

/-! ### The power operations of a cup product -/

section Comparison

variable {k l n : ℕ} (h : k + l = n)

variable (p) in
/-- **The operations on cup products** as operations in two families of variables. -/
def cupPull : CosimplicialModule.Hom (Operations p n) (PairOperations p k l) where
  app m :=
    { toFun := fun φ => (LinearMap.applyₗ φ).compMultilinearMap
        ((MultilinearMap.compLinearMapMultilinear (N₃ := ZMod p) (σ₂₃ := RingHom.id (ZMod p))
          (M₁ := fun _ : ZMod p => (cocycles (ZMod p) l).obj m)
          (M₂ := fun _ : ZMod p => (cocycles (ZMod p) n).obj m)).compLinearMap
            fun _ => cupCocycles h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

theorem cupPull_apply {m : ℕ} (φ : (Operations p n).obj m)
    (x : ZMod p → (cocycles (ZMod p) k).obj m) (y : ZMod p → (cocycles (ZMod p) l).obj m) :
    ((cupPull p h).app m φ x : MultilinearMap (RingHom.id (ZMod p))
      (fun _ : ZMod p => (cocycles (ZMod p) l).obj m) (ZMod p)) y =
        φ fun i => cupCocycles h (x i) (y i) :=
  rfl

theorem cupPull_step (j : ℕ) {m : ℕ} (φ : (Operations p n).obj m) :
    (cupPull p h).app m (((operationRotation p n).step j).app m φ) =
      ((pairRotation p k l).step j).app m ((cupPull p h).app m φ) := by
  by_cases hj : Even j
  · rw [CyclicAction.step_of_even hj, CyclicAction.step_of_even hj, CyclicAction.norm_apply,
      CyclicAction.norm_apply, map_sum]
    rfl
  · rw [CyclicAction.step_of_odd hj, CyclicAction.step_of_odd hj]
    rfl

variable (p k l) in
/-- **The restriction to the diagonals** of the operations in two families of variables. -/
def pairDiag : CosimplicialModule.Hom (PairOperations p k l)
    (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l))
      (CosimplicialModule.unit (ZMod p))) where
  app m :=
    { toFun := fun φ x => (φ fun _ => x.1 : MultilinearMap (RingHom.id (ZMod p))
        (fun _ : ZMod p => (cocycles (ZMod p) l).obj m) (ZMod p)) fun _ => x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

theorem pairDiag_act (a : ZMod p) {m : ℕ} (φ : (PairOperations p k l).obj m) :
    (pairDiag p k l).app m (((pairRotation p k l).act a).app m φ) = (pairDiag p k l).app m φ :=
  rfl

theorem pairDiag_step (j : ℕ) {m : ℕ} (φ : (PairOperations p k l).obj m) :
    (pairDiag p k l).app m (((pairRotation p k l).step j).app m φ) = 0 := by
  by_cases hj : Even j
  · rw [CyclicAction.step_of_even hj, CyclicAction.norm_apply, map_sum]
    refine (sum_congr rfl fun a _ => pairDiag_act a φ).trans ?_
    rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
      zero_smul]
  · rw [CyclicAction.step_of_odd hj, CyclicAction.diff_apply, map_sub, pairDiag_act, sub_self]

include h in
theorem concentrated_pairOperations : (PairOperations p k l).Concentrated (p * n) := by
  have h' := concentrated_multi_cocycles k (concentrated_operations (p := p) l) (ZMod.card p)
  rwa [← mul_add, h] at h'

include h in
theorem d_times_topOperation : (PairOperations p k l).d (p * n)
    (times (p * n) (topOperation (ZMod p) p k) (topOperation (ZMod p) p l)) = 0 := by
  have e : p * k + p * l = p * n := by rw [← mul_add, h]
  rw [← e]
  refine (d_cross _ _ _ _).trans ?_
  rw [d_topOperation, d_topOperation, map_zero, map_zero, smul_zero, add_zero,
    LinearMap.zero_apply]

theorem pairDiag_cupPull_top
    (x : ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l)).obj (p * n)) :
    ((pairDiag p k l).app _ ((cupPull p h).app _ (topOperation (ZMod p) p n)) x : ZMod p) =
      cupPower n p (fun _ => cup h x.1.1 x.2.1) OrderHom.id :=
  topOperation_apply fun _ => cupCocycles h x.1 x.2

theorem pairDiag_times_top (hn : p * k + p * l = p * n)
    (x : ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l)).obj (p * n)) :
    ((pairDiag p k l).app _
      (times (p * n) (topOperation (ZMod p) p k) (topOperation (ZMod p) p l)) x : ZMod p) =
      cup hn (cupPower k p fun _ => x.1.1) (cupPower l p fun _ => x.2.1) OrderHom.id :=
  congrArg₂ (· * ·)
    (topOperation_apply fun _ => (cocycles (ZMod p) k).map (seg (p * k) 0 (p * n)) x.1)
    (topOperation_apply fun _ => (cocycles (ZMod p) l).map (seg (p * l) (p * k) (p * n)) x.2)

/-- The two products of `p` cup products `c_s ∪ c'_s` agree up to a coboundary. -/
theorem cupPull_sub_times_mem_cob (hk : Even k) (hl : Even l) :
    (cupPull p h).app _ (topOperation (ZMod p) p n) -
      times (p * n) (topOperation (ZMod p) p k) (topOperation (ZMod p) p l) ∈
        (PairOperations p k l).cob (p * n) := by
  refine sub_mem_cob_of_concentrated (concentrated_pairOperations h) (pairDiag p k l)
    (by rw [← CosimplicialModule.Hom.app_d, d_topOperation, map_zero])
    (d_times_topOperation h) fun a b hab => ?_
  obtain ⟨i, rfl⟩ : ∃ i, k = i * 2 := by
    obtain ⟨i, rfl⟩ := hk
    exact ⟨i, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j, l = j * 2 := by
    obtain ⟨j, rfl⟩ := hl
    exact ⟨j, by ring⟩
  have hn : p * n = 2 * (p * (i + j)) := by rw [← h]; ring
  have hkl : p * (i * 2) + p * (j * 2) = p * n := by rw [← mul_add, h]
  rw [map_add, map_smul, map_smul] at hab
  have hd := detect_eq_zero (ZMod.natCast_self p)
    ((carryPower (ZMod p) p i).prod (carryPower (ZMod p) p j)) hn hab
  refine Eq.trans ?_ hd
  have e : ∀ s : Fin (p * (i + j)) → ZMod p, ∀ f g : (functions ((cocycles (ZMod p) (i * 2)).prod
      (cocycles (ZMod p) (j * 2))) (CosimplicialModule.unit (ZMod p))).obj (p * n), ∀ x,
      ((a • f + b • g) x : ZMod p) = a * (f x : ZMod p) + b * (g x : ZMod p) :=
    fun _ _ _ _ => rfl
  refine Eq.trans ?_ (sum_congr rfl fun s _ => (e s _ _ _).symm)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_congr rfl fun s _ => pairDiag_cupPull_top h _,
    sum_congr rfl fun s _ => pairDiag_times_top hkl _, sum_isPowerOn, sum_isPowerOn, mul_one,
    mul_one]
  · intro s
    have := (IsPowerOn.cupPower (fun _ => isPowerOn_carryPower (F := ZMod p) (n := p * n) s i)
      p).cup (IsPowerOn.cupPower (fun _ => isPowerOn_carryPower s j) p) hkl
    rwa [← mul_add] at this
  · exact fun s => IsPowerOn.cupPower
      (fun _ => (isPowerOn_carryPower s i).cup (isPowerOn_carryPower s j) h) p

include h in
theorem productFamily_top (hk : Even k) (hl : Even l) :
    productFamily (powerFamily p k) (powerFamily p l) (p * n) =
      times (p * n) (topOperation (ZMod p) p k) (topOperation (ZMod p) p l) := by
  have hA := isPowerFamily (p := p) hk
  have hB := isPowerFamily (p := p) hl
  have e : p * k + p * l = p * n := by rw [← mul_add, h]
  rw [productFamily, sum_eq_single (p * k, p * l)]
  · rw [mixed_of_even _ _ (hk.mul_left p), hA.top, hB.top]
  · intro x hx hne
    rw [mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 (p * k) with h₁ | h₁ | h₁
    · rw [hB.above x.2 (by omega), mixed_zero_right]
    · exact absurd (Prod.ext h₁ (by dsimp only; omega)) hne
    · rw [hA.above x.1 h₁, mixed_zero_left]
  · exact fun hne => absurd (mem_antidiagonal.2 e) hne

include h in
theorem productFamily_above (hk : Even k) (hl : Even l) {m : ℕ} (hm : p * n < m) :
    productFamily (powerFamily p k) (powerFamily p l) m = 0 := by
  have hA := isPowerFamily (p := p) hk
  have hB := isPowerFamily (p := p) hl
  have e : p * k + p * l = p * n := by rw [← mul_add, h]
  refine sum_eq_zero fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rcases lt_or_ge (p * k) x.1 with h₁ | h₁
  · rw [hA.above x.1 h₁, mixed_zero_left]
  · rw [hB.above x.2 (by omega), mixed_zero_right]

variable (p) in
/-- **The sum of the products of the power operations** of two cocycles. -/
def powerProduct (k l m : ℕ) : (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l))
    (CosimplicialModule.unit (ZMod p))).obj m :=
  fun c => ∑ x ∈ antidiagonal m with Even x.1 ∨ Even x.2,
    (power p k x.1 ((cocycles (ZMod p) k).map (seg x.1 0 m) c.1) : ZMod p) *
      (power p l x.2 ((cocycles (ZMod p) l).map (seg x.2 x.1 m) c.2) : ZMod p)

theorem pairDiag_productFamily (hp : p ≠ 2) (m : ℕ) :
    (pairDiag p k l).app m (productFamily (powerFamily p k) (powerFamily p l) m) =
      powerProduct p k l m := by
  rw [productFamily, map_sum]
  funext c
  rw [Finset.sum_apply, powerProduct, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : Even x.1
  · rw [mixed_of_even _ _ hi, ite_eq_left (Or.inl hi)]
    rfl
  · by_cases hj : Even x.2
    · rw [mixed_of_odd_even _ _ hi hj, ite_eq_left (Or.inr hj)]
      rfl
    · rw [mixed_of_odd_odd _ _ hi hj, ite_eq_right (by tauto), map_sum]
      let f : (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l))
        (CosimplicialModule.unit (ZMod p))).obj m :=
          (pairDiag p k l).app m (times m (powerFamily p k x.1) (powerFamily p l x.2))
      have e : ∀ s : ℕ, (pairDiag p k l).app m (∑ r ∈ range s,
          times m (((operationRotation p k).act (r : ZMod p)).app x.1 (powerFamily p k x.1))
            (((operationRotation p l).act (s : ZMod p)).app x.2 (powerFamily p l x.2))) =
              (s : ZMod p) • f := by
        intro s
        rw [map_sum]
        refine (sum_congr rfl fun r _ => (rfl : _ = f)).trans ?_
        rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      rw [sum_congr rfl fun s _ => e s, ← sum_smul]
      have h₀ : ∑ s ∈ range p, (s : ZMod p) = 0 := by
        have h₂ : (∑ s ∈ range p, (s : ZMod p)) * 2 = 0 := by
          rw [← Nat.cast_sum, ← Nat.cast_two, ← Nat.cast_mul, sum_range_id_mul_two, Nat.cast_mul,
            ZMod.natCast_self, zero_mul]
        refine (mul_eq_zero.1 h₂).resolve_right fun h => hp ?_
        have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at h'
        exact (Nat.prime_dvd_prime_iff_eq (Fact.out (p := p.Prime)) Nat.prime_two).1 h'
      rw [h₀, zero_smul]
      rfl

/-- **The Cartan formula**: for `p` odd and `k`, `l` even the power operations of `c ∪ c'` are the
sums of the products of the power operations of `c` and `c'`, up to coboundaries of natural
functions. -/
theorem power_cup_mem_cob (hp : p ≠ 2) (hk : Even k) (hl : Even l) (m : ℕ) :
    (fun c => power p n m (cupCocycles h c.1 c.2)) - powerProduct p k l m ∈
      (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l))
        (CosimplicialModule.unit (ZMod p))).cob m := by
  have hn : Even n := h ▸ hk.add hl
  have hC := isPowerFamily (p := p) hn
  have e : (fun c => power p n m (cupCocycles h c.1 c.2) :
      (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) l))
        (CosimplicialModule.unit (ZMod p))).obj m) =
      (pairDiag p k l).app m ((cupPull p h).app m (powerFamily p n m)) := rfl
  rw [e, ← pairDiag_productFamily hp]
  rcases lt_or_ge (p * n) m with hm | hm
  · rw [hC.above m hm, productFamily_above h hk hl hm, map_zero, map_zero, sub_zero]
    exact Submodule.zero_mem _
  have hE := isResolving_productFamily (isPowerFamily (p := p) hk).resolving
    (isPowerFamily (p := p) hl).resolving (step_powerFamily_zero hk) (step_powerFamily_zero hl)
  have hD : (pairRotation p k l).IsResolving fun m =>
      (cupPull p h).app m (powerFamily p n m) -
        productFamily (powerFamily p k) (powerFamily p l) m := by
    intro m
    dsimp only
    rw [map_sub, map_sub, ← hE m, ← cupPull_step, ← hC.resolving m, CosimplicialModule.Hom.app_d]
  obtain ⟨b, hb⟩ := hD.exists_sub_step_mem_cob (n := p * n)
    (fun m hm => (concentrated_pairOperations h).exactAt m hm.ne) (by
      dsimp only
      rw [productFamily_top h hk hl, hC.top]
      exact cupPull_sub_times_mem_cob h hk hl) m hm
  have := (pairDiag p k l).app_mem_cob hb
  rwa [map_sub, pairDiag_step, sub_zero, map_sub] at this

end Comparison

end TopComb.ReducedPower
