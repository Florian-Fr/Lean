module

public import TopComb.Cohomology.ReducedPower.Products
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Detection of operations on the cohomology of the cyclic group

The simplices of the classifying space of `ZMod p` are tuples of elements of `ZMod p` up to
translation. The carry cocycle `t (a, b, c)` of degree `2` and the cycle
`∑ₛ (0, 1, s₁, s₁ + 1, s₂, s₂ + 1, …, s_N)` show that no power of the class of `t` vanishes, and
this detects natural operations.

* `ReducedPower.detect_eq_zero`: a coboundary of natural functions vanishes on the cycle, for every
  translation invariant family of arguments.
* `ReducedPower.carryPower`: the power `tʲ` as such a family, and
  `ReducedPower.sum_prod_carry`: its value on the cycle is `1`.
* `ReducedPower.diag_topOperation_notMem_cob`: the power `c ↦ cᵖ` on the cocycles of even degree is
  not a coboundary of natural functions.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

variable {p : ℕ}

/-! ### The cycle -/

/-- **The vertices** `0, 1, s₀, s₀ + 1, s₁, s₁ + 1, …` of the simplices of the cycle. -/
def cycleVertex {N : ℕ} (s : Fin N → ZMod p) (n : ℕ) : ZMod p :=
  (if h : 0 < n / 2 ∧ n / 2 - 1 < N then s ⟨n / 2 - 1, h.2⟩ else 0) + (n % 2 : ℕ)

theorem cycleVertex_zero {N : ℕ} (s : Fin N → ZMod p) : cycleVertex s 0 = 0 := by
  rw [cycleVertex, dite_eq_right (by omega), Nat.zero_mod, Nat.cast_zero, zero_add]

theorem cycleVertex_one {N : ℕ} (s : Fin N → ZMod p) : cycleVertex s 1 = 1 := by
  rw [cycleVertex, dite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), Nat.cast_one, zero_add]

theorem cycleVertex_odd {N : ℕ} (s : Fin N → ZMod p) (n : ℕ) :
    cycleVertex s (2 * n + 1) = cycleVertex s (2 * n) + 1 := by
  rw [cycleVertex, cycleVertex, add_assoc]
  congr 1
  · simp only [show (2 * n + 1) / 2 = 2 * n / 2 by omega]
  · rw [show (2 * n + 1) % 2 = 1 by omega, show 2 * n % 2 = 0 by omega, Nat.cast_zero, zero_add,
      Nat.cast_one]

theorem cycleVertex_even {N : ℕ} (s : Fin N → ZMod p) {n : ℕ} (hn : n < N) :
    cycleVertex s (2 * n + 2) = s ⟨n, hn⟩ := by
  rw [cycleVertex, dite_eq_left ⟨by omega, by omega⟩, show (2 * n + 2) % 2 = 0 by omega,
    Nat.cast_zero, add_zero]
  exact congrArg s (Fin.ext (by dsimp only; omega))

/-- The vertices of a changed tuple. -/
theorem cycleVertex_add {N : ℕ} (s u : Fin N → ZMod p) (n : ℕ) :
    cycleVertex (s + u) n = cycleVertex s n +
      if h : 0 < n / 2 ∧ n / 2 - 1 < N then u ⟨n / 2 - 1, h.2⟩ else 0 := by
  rw [cycleVertex, cycleVertex]
  split_ifs
  · rw [Pi.add_apply]
    ring
  · ring

/-- The simplex of the cycle that belongs to the tuple `s`. -/
def cycleSimplex (n : ℕ) {N : ℕ} (s : Fin N → ZMod p) (x : Fin (n + 1)) : ZMod p :=
  cycleVertex s x.1

theorem sum_alternating_pairs {A : Type*} [CommRing A] (a : ℕ → A) (N : ℕ)
    (h : ∀ i < N, a (2 * i) = a (2 * i + 1)) : ∑ j ∈ range (2 * N), (-1 : A) ^ j * a j = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih fun i hi => h i (by omega), h N (by omega), pow_succ]
    ring

theorem sum_eq_zero_of_update [NeZero p] {A : Type*} [CommRing A] (hp : (p : A) = 0) {N : ℕ}
    (i : Fin N) (f : (Fin N → ZMod p) → A) (hf : ∀ s a, f (s + Pi.single i a) = f s) :
    ∑ s, f s = 0 := by
  classical
  have h : ∑ s, f s = ∑ x : ZMod p × ({j // j ≠ i} → ZMod p),
      f ((Equiv.funSplitAt i (ZMod p)).symm (0, x.2)) := by
    rw [← (Equiv.funSplitAt i (ZMod p)).symm.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [← hf ((Equiv.funSplitAt i (ZMod p)).symm (0, x.2)) x.1]
    refine congrArg f (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h, Fintype.sum_prod_type]
  dsimp only
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hp, zero_mul]

/-- **The boundary of the cycle vanishes**: for a translation invariant function `y` of tuples the
alternating sum over all faces of the simplices of the cycle is zero. -/
theorem sum_cycle_faces [NeZero p] {A : Type*} [CommRing A] (hp : (p : A) = 0) {n N : ℕ}
    (hn : n + 1 = 2 * N) (y : (Fin (n + 1) → ZMod p) → A)
    (hy : ∀ w a, y (fun i => w i + a) = y w) :
    ∑ s : Fin N → ZMod p, ∑ j ∈ range (n + 2),
      (-1 : A) ^ j * y (fun x => cycleSimplex (n + 1) s (face n j x)) = 0 := by
  classical
  have hval : ∀ (s : Fin N → ZMod p) j (x : Fin (n + 1)), cycleSimplex (n + 1) s (face n j x) =
      if x.1 < j then cycleVertex s x.1 else cycleVertex s (x.1 + 1) := by
    intro s j x
    rw [cycleSimplex, face_val]
    split_ifs <;> rfl
  rw [sum_comm, sum_range_succ]
  -- the last face does not depend on the last variable
  have hlast : ∑ s : Fin N → ZMod p,
      (-1 : A) ^ (n + 1) * y (fun x => cycleSimplex (n + 1) s (face n (n + 1) x)) = 0 := by
    refine sum_eq_zero_of_update hp (⟨N - 1, by omega⟩ : Fin N) _ fun s a => ?_
    refine congrArg _ (congrArg y (funext fun x => ?_))
    rw [hval, hval, ite_eq_left x.2, ite_eq_left x.2, cycleVertex_add]
    split_ifs with h
    · rw [Pi.single_eq_of_ne, add_zero]
      intro e
      have := congrArg Fin.val e
      dsimp only at this
      have := x.2
      omega
    · rw [add_zero]
  rw [hlast, add_zero]
  simp only [← mul_sum]
  refine Eq.trans (congrArg (fun l => ∑ j ∈ range l, (-1 : A) ^ j *
    ∑ s : Fin N → ZMod p, y fun x => cycleSimplex (n + 1) s (face n j x)) hn)
    (sum_alternating_pairs _ N fun i hi => ?_)
  -- the faces `2 i` and `2 i + 1` cancel
  cases i with
  | zero =>
    refine (Fintype.sum_equiv (Equiv.addRight (fun _ : Fin N => (1 : ZMod p)))
      (fun s => y fun x => cycleSimplex (n + 1) (s + fun _ => 1) (face n (2 * 0) x)) _
      fun _ => rfl).symm.trans ?_
    refine sum_congr rfl fun s _ => ?_
    rw [← hy (fun x => cycleSimplex (n + 1) s (face n (2 * 0 + 1) x)) 1]
    refine congrArg y (funext fun x => ?_)
    rw [hval, hval, ite_eq_right (by omega), cycleVertex_add]
    by_cases hx : x.1 = 0
    · rw [hx, ite_eq_left (by omega), dite_eq_right (by omega), cycleVertex_zero, Nat.zero_add,
        cycleVertex_one]
      ring
    · have := x.2
      rw [ite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
  | succ i =>
    let u : Fin N → ZMod p := Pi.single ⟨i, by omega⟩ 1
    have hu : ∀ k (h : k < N), k ≠ i → u ⟨k, h⟩ = 0 := fun k h hk =>
      Pi.single_eq_of_ne (fun e => hk (congrArg Fin.val e)) _
    refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.addRight u)
      (fun s => y fun x => cycleSimplex (n + 1) (s + u) (face n (2 * (i + 1) + 1) x)) _
      fun _ => rfl)
    refine sum_congr rfl fun s _ => ?_
    refine congrArg y (funext fun x => ?_)
    rw [hval, hval]
    rcases lt_trichotomy x.1 (2 * (i + 1)) with hx | hx | hx
    · rw [ite_eq_left hx, ite_eq_left (by omega), cycleVertex_add]
      split_ifs with h
      · rw [hu _ _ (by omega), add_zero]
      · rw [add_zero]
    · rw [hx, ite_eq_right (by omega), ite_eq_left (by omega), cycleVertex_add,
        cycleVertex_odd, dite_eq_left ⟨by omega, by omega⟩]
      refine congrArg _ (Eq.symm ?_)
      rw [show (⟨2 * (i + 1) / 2 - 1, _⟩ : Fin N) = ⟨i, by omega⟩ from Fin.ext (by
        dsimp only; omega)]
      exact Pi.single_eq_same _ _
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), cycleVertex_add]
      split_ifs with h
      · rw [hu _ _ (by omega), add_zero]
      · rw [add_zero]

/-! ### Invariant families -/

variable {F : Type} [CommRing F]

/-- **Translation invariant families** of elements of a simplicial module over the simplices of the
classifying space of `ZMod p`. -/
structure InvariantFamily (p : ℕ) (V : SimplicialModule F) where
  /-- The element over a tuple of vertices. -/
  val : ∀ m, (Fin (m + 1) → ZMod p) → V.obj m
  naturality : ∀ {m n : ℕ} (f : Cell m n) (w : Fin (n + 1) → ZMod p),
    val m (fun x => w (f x)) = V.map f (val n w)
  invariant : ∀ (m : ℕ) (w : Fin (m + 1) → ZMod p) (a : ZMod p),
    val m (fun x => w x + a) = val m w

/-- **Coboundaries of natural functions vanish on the cycle.** -/
theorem detect_eq_zero [NeZero p] (hp : (p : F) = 0) {V : SimplicialModule F}
    (v : InvariantFamily p V) {n N : ℕ} (hn : n = 2 * N)
    {Θ : (functions V (CosimplicialModule.unit F)).obj n}
    (hΘ : Θ ∈ (functions V (CosimplicialModule.unit F)).cob n) :
    ∑ s : Fin N → ZMod p, (Θ (v.val n (cycleSimplex n s)) : F) = 0 := by
  cases n with
  | zero =>
    rw [(CosimplicialModule.mem_cob_zero _).1 hΘ]
    exact sum_eq_zero fun _ _ => rfl
  | succ n =>
    obtain ⟨η, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1 hΘ
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (sum_cycle_faces hp hn
      (fun w => (η (v.val n w) : F)) fun w a => congrArg η (v.invariant n w a))
    refine (functions_d_apply η _).trans (sum_congr rfl fun j _ => ?_)
    exact congrArg (fun x => (-1 : F) ^ j * (η x : F)) (v.naturality (face n j) _).symm

/-- The product of invariant families. -/
def InvariantFamily.prod {V W : SimplicialModule F} (v : InvariantFamily p V)
    (w : InvariantFamily p W) : InvariantFamily p (V.prod W) where
  val m x := (v.val m x, w.val m x)
  naturality f x := Prod.ext (v.naturality f x) (w.naturality f x)
  invariant m x a := Prod.ext (v.invariant m x a) (w.invariant m x a)

/-! ### The carry cocycle -/

variable (F) in
/-- **The carry function** of three vertices. -/
def carry (a b c : ZMod p) : F :=
  if p ≤ (b - a).val + (c - b).val then 1 else 0

variable (F) in
/-- **The carry cochain** of a tuple. -/
def carryCochain {m : ℕ} (w : Fin (m + 1) → ZMod p) (μ : Cell 2 m) : F :=
  carry F (w (μ 0)) (w (μ 1)) (w (μ 2))

theorem carry_cocycle [NeZero p] (a b c d : ZMod p) :
    carry F b c d - carry F a c d + carry F a b d - carry F a b c = 0 := by
  have key : ∀ x y : ZMod p, (x + y).val = x.val + y.val ∧ ¬ p ≤ x.val + y.val ∨
      (x + y).val + p = x.val + y.val ∧ p ≤ x.val + y.val := by
    intro x y
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    rw [ZMod.val_add]
    rcases lt_or_ge (x.val + y.val) p with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt h, by omega⟩
    · refine Or.inr ⟨?_, h⟩
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have h₁ := key (b - a) (c - b)
  have h₂ := key (c - b) (d - c)
  have h₃ := key (c - a) (d - c)
  have h₄ := key (b - a) (d - b)
  rw [show b - a + (c - b) = c - a by ring] at h₁
  rw [show c - b + (d - c) = d - b by ring] at h₂
  rw [show c - a + (d - c) = d - a by ring] at h₃
  rw [show b - a + (d - b) = d - a by ring] at h₄
  have l₁ := ZMod.val_lt (d - a)
  have l₂ := ZMod.val_lt (d - b)
  have l₃ := ZMod.val_lt (c - a)
  rw [carry, carry, carry, carry]
  split_ifs <;> first | (exfalso; omega) | ring

theorem cochainD_carryCochain [NeZero p] {m : ℕ} (w : Fin (m + 1) → ZMod p) :
    cochainD F 2 m (carryCochain F w) = 0 := by
  funext μ
  rw [cochainD_apply, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  refine Eq.trans ?_ (carry_cocycle (F := F) (w (μ 0)) (w (μ 1)) (w (μ 2)) (w (μ 3)))
  have e : ∀ j, carryCochain F w (μ.comp (face 2 j)) =
      carry F (w (μ (face 2 j 0))) (w (μ (face 2 j 1))) (w (μ (face 2 j 2))) := fun _ => rfl
  rw [e, e, e, e, show face 2 0 0 = 1 from rfl, show face 2 0 1 = 2 from rfl,
    show face 2 0 2 = 3 from rfl, show face 2 1 0 = 0 from rfl, show face 2 1 1 = 2 from rfl,
    show face 2 1 2 = 3 from rfl, show face 2 2 0 = 0 from rfl, show face 2 2 1 = 1 from rfl,
    show face 2 2 2 = 3 from rfl, show face 2 3 0 = 0 from rfl, show face 2 3 1 = 1 from rfl,
    show face 2 3 2 = 2 from rfl]
  ring

variable (F) in
/-- **The powers of the carry cocycle** as an invariant family of cocycles. -/
def carryPower (p : ℕ) [NeZero p] (j : ℕ) : InvariantFamily p (cocycles F (j * 2)) where
  val m w := ⟨cupPower 2 j fun _ => carryCochain F w,
    LinearMap.mem_ker.2 (cochainD_cupPower 2 j fun _ => cochainD_carryCochain w)⟩
  naturality _ _ := rfl
  invariant m w a := by
    have h : carryCochain F (fun x => w x + a) = carryCochain F w := funext fun μ => by
      rw [carryCochain, carryCochain, carry, carry, add_sub_add_right_eq_sub,
        add_sub_add_right_eq_sub]
    rw [Subtype.mk.injEq, h]

/-! ### The value on the cycle -/

variable (F) in
/-- The value `1` if the vertices `2 r` and `2 r + 2` agree and `0` otherwise. -/
def stay {N : ℕ} (s : Fin N → ZMod p) (r : ℕ) : F :=
  if cycleVertex s (2 * r + 2) = cycleVertex s (2 * r) then 1 else 0

/-- The cochain `x` of degree `2 j` has the value of the `j`-th power of the carry cocycle on the
segments of the simplex of the cycle that belongs to `s`. -/
def IsPowerOn {N : ℕ} (s : Fin N → ZMod p) (j : ℕ) {a n : ℕ} (x : Cell a n → F) : Prop :=
  a = 2 * j ∧ ∀ r, 2 * r + a ≤ n → x (seg a (2 * r) n) = ∏ l ∈ range j, stay F s (r + l)

theorem isPowerOn_carry [Fact p.Prime] {n N : ℕ} (s : Fin N → ZMod p) :
    IsPowerOn s 1 (carryCochain F (cycleSimplex n s)) := by
  refine ⟨rfl, fun r hr => ?_⟩
  have e : ∀ i ≤ 2, ∀ h, cycleSimplex n s (seg 2 (2 * r) n ⟨i, h⟩) = cycleVertex s (2 * r + i) :=
    fun i hi h => congrArg (cycleVertex s) (by rw [seg_val]; dsimp only; omega)
  rw [prod_range_one, add_zero, carryCochain, show (0 : Fin (2 + 1)) = ⟨0, by omega⟩ from rfl,
    show (1 : Fin (2 + 1)) = ⟨1, by omega⟩ from rfl,
    show (2 : Fin (2 + 1)) = ⟨2, by omega⟩ from rfl, e 0 (by omega), e 1 (by omega),
    e 2 (by omega), add_zero, cycleVertex_odd, carry, stay, add_sub_cancel_left,
    ZMod.val_one]
  refine if_congr ?_ rfl rfl
  have h₁ : ∀ x : ZMod p, p ≤ 1 + x.val ↔ x + 1 = 0 := by
    intro x
    have hx := ZMod.val_lt x
    have h : x + 1 = 0 ↔ p ∣ x.val + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h]
    constructor
    · intro h
      rw [show x.val + 1 = p by omega]
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  rw [h₁, show cycleVertex s (2 * r + 2) - (cycleVertex s (2 * r) + 1) + 1 =
    cycleVertex s (2 * r + 2) - cycleVertex s (2 * r) by ring, sub_eq_zero]

theorem IsPowerOn.cup {N : ℕ} {s : Fin N → ZMod p} {i j a b c n : ℕ} {x : Cell a n → F}
    {y : Cell b n → F} (hx : IsPowerOn s i x) (hy : IsPowerOn s j y) (h : a + b = c) :
    IsPowerOn s (i + j) (cup h x y) := by
  obtain ⟨rfl, hx⟩ := hx
  obtain ⟨rfl, hy⟩ := hy
  subst h
  refine ⟨by ring, fun r hr => ?_⟩
  rw [cup_apply, seg_comp_seg (by omega), seg_comp_seg le_rfl, add_zero, hx r (by omega),
    show 2 * r + 2 * i = 2 * (r + i) by ring, hy (r + i) (by omega), prod_range_add]
  simp only [add_assoc]

theorem IsPowerOn.cupPower {N : ℕ} {s : Fin N → ZMod p} {j a n : ℕ} {x : ℕ → Cell a n → F}
    (hx : ∀ i, IsPowerOn s j (x i)) (M : ℕ) : IsPowerOn s (M * j) (cupPower a M x) := by
  induction M with
  | zero =>
    refine ⟨by ring, fun r _ => ?_⟩
    rw [show range (0 * j) = ∅ by rw [Nat.zero_mul, range_zero], prod_empty]
    rfl
  | succ M ih =>
    rw [cupPower_succ, Nat.succ_mul]
    exact ih.cup (hx M) _

theorem isPowerOn_carryPower [Fact p.Prime] {n N : ℕ} (s : Fin N → ZMod p) (j : ℕ) :
    IsPowerOn s j ((carryPower F p j).val n (cycleSimplex n s)).1 := by
  have h := IsPowerOn.cupPower (fun _ => isPowerOn_carry (F := F) (n := n) s) j
  rwa [Nat.mul_one] at h

/-- **The value of a power of the carry cocycle on the cycle** is `1`. -/
theorem sum_isPowerOn [NeZero p] {n N : ℕ} {x : (Fin N → ZMod p) → Cell n n → F}
    (hx : ∀ s, IsPowerOn s N (x s)) : ∑ s, x s OrderHom.id = 1 := by
  have e : ∀ s, x s OrderHom.id = ∏ l ∈ range N, stay F s l := by
    intro s
    have h := (hx s).2 0 (by omega)
    rw [Nat.mul_zero, seg_self] at h
    rw [h]
    exact prod_congr rfl fun l _ => by rw [Nat.zero_add]
  rw [sum_eq_single 0]
  · rw [e]
    refine prod_eq_one fun l _ => ?_
    have h : ∀ r, cycleVertex (0 : Fin N → ZMod p) (2 * r) = 0 := by
      intro r
      rw [cycleVertex, show 2 * r % 2 = 0 by omega, Nat.cast_zero, add_zero]
      split_ifs <;> rfl
    rw [stay, show 2 * l + 2 = 2 * (l + 1) by ring, h, h, ite_eq_left rfl]
  · intro s _ hs
    rw [e]
    by_contra hne
    refine hs ?_
    have h : ∀ l < N, cycleVertex s (2 * l + 2) = cycleVertex s (2 * l) := by
      intro l hl
      by_contra h
      exact hne (prod_eq_zero (mem_range.2 hl) (ite_eq_right h))
    have h' : ∀ l ≤ N, cycleVertex s (2 * l) = 0 := by
      intro l
      induction l with
      | zero => exact fun _ => cycleVertex_zero s
      | succ l ih => exact fun hl => (h l hl).trans (ih (by omega))
    funext i
    rw [← cycleVertex_even s i.2]
    exact h' (i.1 + 1) i.2
  · exact fun h => absurd (mem_univ _) h

/-- **The power `c ↦ cᵖ`** on the cocycles of even degree is not a coboundary of natural
functions. -/
theorem diag_topOperation_notMem_cob [Nontrivial F] [Fact p.Prime] (hp : (p : F) = 0) (j : ℕ) :
    (diag _ _ _).app _ (topOperation F p (j * 2)) ∉
      (functions (cocycles F (j * 2)) (CosimplicialModule.unit F)).cob (p * (j * 2)) := by
  intro h
  have h₁ := detect_eq_zero hp (carryPower F p j) (N := p * j) (by ring) h
  refine one_ne_zero (α := F) (Eq.trans ?_ h₁)
  refine ((sum_isPowerOn (N := p * j) (p := p) (F := F) fun s => IsPowerOn.cupPower
    (fun _ => isPowerOn_carryPower (F := F) (n := p * (j * 2)) s j) p).symm).trans ?_
  exact sum_congr rfl fun s _ => (topOperation_apply (p := p) (k := j * 2)
    fun _ => (carryPower F p j).val _ (cycleSimplex _ s)).symm

end TopComb.ReducedPower
