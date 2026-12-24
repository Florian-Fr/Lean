module

public import TopComb.CechBorel.SquaresCochains
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The cochains of Steenrod's map for a group of order two

Let `G = {1, T}` have order two and let `W` be a `G`-set with an equivariant map `θ : W → G`. For
a family `A = (A_h)` of mod-two cochains on the tuples of a complex `K` on `W`, indexed by `h ∈ G`,

`norm θ A (w₀, …, wₙ) = A_{θ(w₀)⁻¹}(w₀, …, wₙ)`.

If `A` is equivariant, `A_h(g w) = A_{hg}(w)`, this cochain is invariant. For the invariant cocycle
`sigma θ (w₀, w₁) = [θ(w₀) ≠ θ(w₁)]` of degree one there is the formula

`δ norm(A) = norm(δA) + sigma ∪ norm(A + A^T)`, `A^T_h = A_{Th}`  (`CechBorel.cobd_norm`),

since only the face without the vertex `w₀` changes the index. So the sum
`tot(A₀, A₁, …) = ∑ᵢ sigmaⁱ ∪ norm(Aᵢ)` has the coboundary
`δ tot(A) = tot(i ↦ δAᵢ + Aᵢ₋₁ + Aᵢ₋₁^T)` (`CechBorel.cobd_tot`).

For cochains `c_h`, `h ∈ G`, let `square c i h = c_h ∪ᵢ c_{Th}`. If the `c_h` are cocycles, then
`tot(square c)` is a cocycle (`CechBorel.cobd_tot_square`), and it changes by a coboundary if the
`c_h` change by the coboundaries of a family (`CechBorel.tot_square_add_cobd`).
-/

noncomputable section

open CategoryTheory Opposite

namespace TopComb.CechBorel

universe u

/-- Closes an equation in a module over `ZMod 2` that holds after cancelling
equal pairs. -/
local macro "char_two" : tactic =>
  `(tactic| ((rw [← sub_eq_zero]; abel_nf) <;>
    (simp only [Steenrod.zsmul_mod_two, Steenrod.nsmul_mod_two, smul_smul]; push_cast;
      simp [Steenrod.ofNat_mod_two, Steenrod.neg_mod_two])))

section OrderTwo

variable {G : Type} [Group G]

/-- In a group of order two different elements differ by the nontrivial element. -/
theorem eq_mul_of_ne (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) {a b : G} (h : a ≠ b) :
    a = T * b := by
  have hab : a * b⁻¹ ≠ 1 := fun h' => h (mul_inv_eq_one.1 h')
  obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1 hG
  have key : ∀ c : G, c = x ∨ c = y := fun c => by
    have := hxy.symm ▸ Set.mem_univ c
    exact this
  rw [← mul_inv_eq_iff_eq_mul]
  rcases key 1 with h₁ | h₁ <;> rcases key T with h₂ | h₂ <;> rcases key (a * b⁻¹) with h₃ | h₃ <;>
    first
    | exact absurd (h₂.trans h₁.symm) hT
    | exact absurd (h₃.trans h₁.symm) hab
    | exact h₃.trans h₂.symm

theorem mul_self_of_card_two (hG : Nat.card G = 2) (T : G) : T * T = 1 := by
  by_cases hT : T = 1
  · rw [hT, one_mul]
  · exact (eq_mul_of_ne hG hT (Ne.symm hT)).symm

end OrderTwo

section Cochains

variable {W : Type u} {G : Type} [Group G] {K : PreAbstractSimplicialComplex W} (θ : W → G)

/-- **The cochain** `(w₀, …, wₙ) ↦ A_{θ(w₀)⁻¹}(w₀, …, wₙ)` of a family. -/
def norm (A : G → Steenrod.Cochains (tupleSet K)) : Steenrod.Cochains (tupleSet K) :=
  fun n (w : Tuple K n) => A (θ (w.1 0))⁻¹ n w

open Classical in
/-- **The cochain** `sigma (w₀, w₁) = [θ(w₀) ≠ θ(w₁)]` of degree one. -/
def sigma (K : PreAbstractSimplicialComplex W) : Steenrod.Cochains (tupleSet K) :=
  Pi.single 1 fun w : Tuple K 1 => if θ (w.1 0) = θ (w.1 1) then 0 else 1

omit [Group G] in
theorem sigma_ne (m : ℕ) (h : m ≠ 1) : sigma θ K m = 0 := Pi.single_eq_of_ne h _

omit [Group G] in
open Classical in
theorem sigma_one (w : Tuple K 1) :
    sigma θ K 1 w = if θ (w.1 0) = θ (w.1 1) then 0 else 1 := by
  have h : sigma θ K 1 = fun w : Tuple K 1 => if θ (w.1 0) = θ (w.1 1) then 0 else 1 :=
    Pi.single_eq_same _ _
  exact congrFun h w

theorem norm_add (A B : G → Steenrod.Cochains (tupleSet K)) :
    norm θ (A + B) = norm θ A + norm θ B := rfl

theorem norm_zero : norm θ (0 : G → Steenrod.Cochains (tupleSet K)) = 0 := rfl

omit [Group G] in
/-- The product with `sigma`: `(sigma ∪ b)(w₀, …, wₙ₊₁) = sigma(w₀, w₁) b(w₁, …, wₙ₊₁)`. -/
theorem cup_sigma_succ (b : Steenrod.Cochains (tupleSet K)) (n : ℕ) (w : Tuple K (n + 1)) :
    Steenrod.cup 0 (sigma θ K) b (n + 1) w =
      sigma θ K 1 (w.comp ![0, 1]) * b n (w.comp (Fin.succAbove 0)) := by
  refine (Steenrod.cup_zero_apply (K := tupleSet K) (sigma θ K) b (n + 1) w).trans ?_
  rw [Finset.sum_eq_single (1, n)]
  · have e₁ : Tuple.comp w (Steenrod.front (n + 1) 1).toOrderHom = w.comp ![0, 1] := by
      refine Subtype.ext (funext fun (i : Fin 2) => congrArg w.1 (Fin.ext ?_))
      rw [Steenrod.front_apply]
      fin_cases i
      · exact Nat.zero_min _
      · exact Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le n))
    have e₂ : Tuple.comp w (Steenrod.back (n + 1) n).toOrderHom =
        w.comp (Fin.succAbove 0) := by
      refine Subtype.ext (funext fun (i : Fin (n + 1)) => congrArg w.1 (Fin.ext ?_))
      rw [Steenrod.back_apply, Fin.succAbove_zero]
      have := i.2
      change min ((i : ℕ) + (n + 1 - n)) (n + 1) = i + 1
      omega
    exact congrArg₂ (fun s t => sigma θ K 1 s * b n t) e₁ e₂
  · intro u hu hne
    rw [Finset.mem_antidiagonal] at hu
    have h : u.1 ≠ 1 := fun h => hne (Prod.ext h (by dsimp only; omega))
    rw [sigma_ne θ _ h]
    exact zero_mul _
  · exact fun h => absurd (Finset.mem_antidiagonal.2 (Nat.add_comm 1 n)) h

omit [Group G] in
theorem cup_sigma_zero (b : Steenrod.Cochains (tupleSet K)) :
    Steenrod.cup 0 (sigma θ K) b 0 = 0 := by
  funext w
  refine (Steenrod.cup_zero_apply (K := tupleSet K) (sigma θ K) b 0 w).trans ?_
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, sigma_ne θ 0 (Nat.zero_ne_one)]
  exact zero_mul _

open Classical in
/-- `sigma` is a cocycle for a group of order two. -/
theorem cobd_sigma (hG : Nat.card G = 2) : Steenrod.cobd (sigma θ K) = 0 := by
  funext m w
  cases m with
  | zero => rfl
  | succ m =>
    refine (cobd_succ_apply (sigma θ K) m w).trans ?_
    by_cases hm : m = 1
    · subst hm
      obtain ⟨T, hT⟩ : ∃ T : G, T ≠ 1 := by
        have : Finite G := Nat.finite_of_card_ne_zero (by omega)
        have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
        exact exists_ne 1
      simp only [sigma_one]
      rw [Fin.sum_univ_three]
      change (if θ (w.1 1) = θ (w.1 2) then (0 : ZMod 2) else 1) +
        (if θ (w.1 0) = θ (w.1 2) then 0 else 1) + (if θ (w.1 0) = θ (w.1 1) then 0 else 1) = 0
      by_cases h₁ : θ (w.1 1) = θ (w.1 2)
      · rw [ite_eq_left h₁, h₁, zero_add]
        exact Steenrod.add_self_mod_two _
      · by_cases h₂ : θ (w.1 0) = θ (w.1 2)
        · rw [h₂, ite_eq_right h₁, ite_eq_left rfl, ite_eq_right (Ne.symm h₁)]
          exact (congrArg (· + 1) (add_zero _)).trans (Steenrod.add_self_mod_two _)
        · have h₃ : θ (w.1 0) = θ (w.1 1) :=
            (eq_mul_of_ne hG hT h₂).trans (eq_mul_of_ne hG hT h₁).symm
          rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, add_zero]
          exact Steenrod.add_self_mod_two _
    · rw [sigma_ne θ m hm]
      exact Finset.sum_const_zero

open Classical in
/-- **The coboundary of the norm**:
`δ norm(A) = norm(δA) + sigma ∪ norm(A + A^T)`, `A^T_h = A_{Th}`. -/
theorem cobd_norm (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)
    (A : G → Steenrod.Cochains (tupleSet K)) :
    Steenrod.cobd (norm θ A) = norm θ (fun h => Steenrod.cobd (A h)) +
      Steenrod.cup 0 (sigma θ K) (norm θ fun h => A h + A (T * h)) := by
  funext m
  cases m with
  | zero =>
    change _ = norm θ (fun h => Steenrod.cobd (A h)) 0 + Steenrod.cup 0 _ _ 0
    rw [cup_sigma_zero]
    rfl
  | succ m =>
    refine funext fun (w : Tuple K (m + 1)) => ?_
    have h₁ : Steenrod.cobd (norm θ A) (m + 1) w =
        A (θ (w.1 1))⁻¹ m (w.comp (Fin.succAbove 0)) +
          ∑ i : Fin (m + 1), A (θ (w.1 0))⁻¹ m (w.comp i.succ.succAbove) :=
      (cobd_succ_apply (norm θ A) m w).trans (Fin.sum_univ_succ _)
    have h₂ : Steenrod.cobd (A (θ (w.1 0))⁻¹) (m + 1) w =
        A (θ (w.1 0))⁻¹ m (w.comp (Fin.succAbove 0)) +
          ∑ i : Fin (m + 1), A (θ (w.1 0))⁻¹ m (w.comp i.succ.succAbove) :=
      (cobd_succ_apply (A (θ (w.1 0))⁻¹) m w).trans (Fin.sum_univ_succ _)
    have h₃ : Steenrod.cup 0 (sigma θ K) (norm θ fun h => A h + A (T * h)) (m + 1) w =
        (if θ (w.1 0) = θ (w.1 1) then (0 : ZMod 2) else 1) *
          (A (θ (w.1 1))⁻¹ m (w.comp (Fin.succAbove 0)) +
            A (T * (θ (w.1 1))⁻¹) m (w.comp (Fin.succAbove 0))) :=
      (cup_sigma_succ θ _ m w).trans (congrArg (· * _) (sigma_one θ (w.comp ![0, 1])))
    refine h₁.trans (Eq.trans ?_ (congrArg₂ (· + ·) h₂ h₃).symm)
    by_cases h : θ (w.1 0) = θ (w.1 1)
    · rw [ite_eq_left h, zero_mul, add_zero, h]
    · have h' := eq_mul_of_ne hG hT (fun e => h (inv_injective e))
      rw [ite_eq_right h, one_mul, ← h']
      char_two

variable (K) in
/-- **The sum** `tot m A = ∑_{i < m} sigmaⁱ ∪ norm(Aᵢ)`. -/
def tot : ℕ → (ℕ → G → Steenrod.Cochains (tupleSet K)) → Steenrod.Cochains (tupleSet K)
  | 0, _ => 0
  | m + 1, A => norm θ (A 0) + Steenrod.cup 0 (sigma θ K) (tot m fun i => A (i + 1))

theorem tot_succ (m : ℕ) (A : ℕ → G → Steenrod.Cochains (tupleSet K)) :
    tot K θ (m + 1) A =
      norm θ (A 0) + Steenrod.cup 0 (sigma θ K) (tot K θ m fun i => A (i + 1)) := rfl

theorem tot_add (m : ℕ) (A B : ℕ → G → Steenrod.Cochains (tupleSet K)) :
    tot K θ m (A + B) = tot K θ m A + tot K θ m B := by
  induction m generalizing A B with
  | zero => exact (add_zero _).symm
  | succ m ih =>
    have e := ih (fun i => A (i + 1)) fun i => B (i + 1)
    rw [tot_succ, tot_succ, tot_succ]
    change norm θ (A 0 + B 0) + Steenrod.cup 0 _
      (tot K θ m ((fun i => A (i + 1)) + fun i => B (i + 1))) = _
    rw [e, norm_add, Steenrod.cup_add_right]
    abel

theorem tot_zero (m : ℕ) : tot K θ m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tot_succ]
    change norm θ 0 + Steenrod.cup 0 _ (tot K θ m 0) = 0
    rw [ih, norm_zero, Steenrod.cup_zero_right, add_zero]

theorem tot_succ_of_eq_zero (m : ℕ) (A : ℕ → G → Steenrod.Cochains (tupleSet K)) (h : A m = 0) :
    tot K θ (m + 1) A = tot K θ m A := by
  induction m generalizing A with
  | zero =>
    rw [tot_succ, h, norm_zero, tot, Steenrod.cup_zero_right, add_zero]
    rfl
  | succ m ih => rw [tot_succ, ih _ h, tot_succ]

/-- **The differential of a sequence of families**: `(DA)ᵢ = δAᵢ + Aᵢ₋₁ + Aᵢ₋₁^T`. -/
def famDiff (T : G) (A : ℕ → G → Steenrod.Cochains (tupleSet K)) :
    ℕ → G → Steenrod.Cochains (tupleSet K)
  | 0, h => Steenrod.cobd (A 0 h)
  | i + 1, h => Steenrod.cobd (A (i + 1) h) + (A i h + A i (T * h))

/-- **The coboundary of the sum**: `δ tot(A) = tot(DA)`. -/
theorem cobd_tot (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) (m : ℕ)
    (A : ℕ → G → Steenrod.Cochains (tupleSet K)) (h : A m = 0) :
    Steenrod.cobd (tot K θ m A) = tot K θ (m + 1) (famDiff T A) := by
  induction m generalizing A with
  | zero =>
    have e : famDiff T A 0 = 0 := funext fun g => by
      rw [famDiff, h]
      exact map_zero _
    rw [tot_succ, e, norm_zero, tot, tot, map_zero, Steenrod.cup_zero_right, add_zero]
  | succ m ih =>
    let B : ℕ → G → Steenrod.Cochains (tupleSet K) := Pi.single 0 fun g => A 0 g + A 0 (T * g)
    have hB : (fun i => famDiff T A (i + 1)) = famDiff T (fun i => A (i + 1)) + B := by
      funext i g
      cases i with
      | zero =>
        change _ = famDiff T _ 0 g + (Pi.single 0 _ : ℕ → G → Steenrod.Cochains (tupleSet K)) 0 g
        rw [Pi.single_eq_same]
        rfl
      | succ i =>
        change _ = famDiff T _ (i + 1) g +
          (Pi.single 0 _ : ℕ → G → Steenrod.Cochains (tupleSet K)) (i + 1) g
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero i)]
        exact (add_zero _).symm
    have hB' : tot K θ (m + 1) B = norm θ fun g => A 0 g + A 0 (T * g) := by
      have e₀ : B 0 = fun g => A 0 g + A 0 (T * g) := Pi.single_eq_same _ _
      have e₁ : (fun i => B (i + 1)) = 0 :=
        funext fun i => Pi.single_eq_of_ne (Nat.succ_ne_zero i) _
      rw [tot_succ, e₀, e₁, tot_zero, Steenrod.cup_zero_right, add_zero]
    rw [tot_succ, map_add, cobd_norm θ hG hT, Steenrod.cobd_cup_zero, cobd_sigma θ hG,
      Steenrod.cup_zero_left, zero_add, ih _ h, tot_succ θ (m + 1), hB, tot_add, hB',
      Steenrod.cup_add_right]
    change norm θ (fun h => Steenrod.cobd (A 0 h)) + _ + _ =
      norm θ (fun h => Steenrod.cobd (A 0 h)) + _
    abel

/-! ### Steenrod's sum -/

variable (T : G)

/-- **The products** `square c i h = c_h ∪ᵢ c_{Th}`. -/
def square (c : G → Steenrod.Cochains (tupleSet K)) (i : ℕ) (h : G) :
    Steenrod.Cochains (tupleSet K) :=
  Steenrod.cupWith Steenrod.ndiag i (c h) (c (T * h))

theorem square_eq_zero {n : ℕ} {c : G → Steenrod.Cochains (tupleSet K)}
    (hc : ∀ h, ∀ m ≠ n, c h m = 0) : square T c (n + 1) = 0 :=
  funext fun h =>
    Steenrod.cupWith_ndiag_eq_zero (hc h) (hc (T * h)) (Or.inl (Nat.lt_succ_self n))

variable {T}

/-- For cocycles `c_h` the products satisfy `D(square c) = 0`. -/
theorem famDiff_square (hG : Nat.card G = 2) {c : G → Steenrod.Cochains (tupleSet K)}
    (hc : ∀ h, Steenrod.cobd (c h) = 0) : famDiff T (square T c) = 0 := by
  funext i h
  have e : ∀ j g, Steenrod.cobd (square T c j g) =
      Steenrod.symCupWith Steenrod.ndiag j (c g) (c (T * g)) := fun j g => by
    rw [square, Steenrod.cobd_cupWith _ Steenrod.isHigherDiagonals_ndiag.rel, hc, hc,
      Steenrod.cupWith_zero_left, Steenrod.cupWith_zero_right, zero_add, zero_add]
  cases i with
  | zero => exact (e 0 h).trans rfl
  | succ i =>
    have hT : T * (T * h) = h := by rw [← mul_assoc, mul_self_of_card_two hG, one_mul]
    rw [famDiff, e, Steenrod.symCupWith, square, square, hT]
    exact Steenrod.add_self_mod_two _

/-- **Steenrod's sum of cocycles is a cocycle.** -/
theorem cobd_tot_square (hG : Nat.card G = 2) (hT : T ≠ 1) {n : ℕ}
    {c : G → Steenrod.Cochains (tupleSet K)} (hc : ∀ h, Steenrod.cobd (c h) = 0)
    (hd : ∀ h, ∀ m ≠ n, c h m = 0) :
    Steenrod.cobd (tot K θ (n + 1) (square T c)) = 0 := by
  rw [cobd_tot θ hG hT _ _ (square_eq_zero T hd), famDiff_square hG hc, tot_zero]

variable (T) in
/-- The families that relate the sums of `c` and of `c + δv`. -/
def squareHtpy (c v : G → Steenrod.Cochains (tupleSet K)) :
    ℕ → G → Steenrod.Cochains (tupleSet K)
  | 0, h => Steenrod.cupWith Steenrod.ndiag 0 (v h) (c (T * h)) +
      Steenrod.cupWith Steenrod.ndiag 0 (c h) (v (T * h)) +
        Steenrod.cupWith Steenrod.ndiag 0 (v h) (Steenrod.cobd (v (T * h)))
  | i + 1, h => Steenrod.cupWith Steenrod.ndiag (i + 1) (v h) (c (T * h)) +
      Steenrod.cupWith Steenrod.ndiag (i + 1) (c h) (v (T * h)) +
        Steenrod.cupWith Steenrod.ndiag (i + 1) (v h) (Steenrod.cobd (v (T * h))) +
          Steenrod.cupWith Steenrod.ndiag i (v (T * h)) (v h)

theorem famDiff_squareHtpy (hG : Nat.card G = 2) {c : G → Steenrod.Cochains (tupleSet K)}
    (hc : ∀ h, Steenrod.cobd (c h) = 0) (v : G → Steenrod.Cochains (tupleSet K)) :
    famDiff T (squareHtpy T c v) =
      square T (fun h => c h + Steenrod.cobd (v h)) + square T c := by
  funext i h
  have hT : T * (T * h) = h := by rw [← mul_assoc, mul_self_of_card_two hG, one_mul]
  have hx := Steenrod.isHigherDiagonals_ndiag.rel
  have h₀ := hc h
  have h₁ := hc (T * h)
  change _ = Steenrod.cupWith _ i (c h + Steenrod.cobd (v h))
    (c (T * h) + Steenrod.cobd (v (T * h))) + Steenrod.cupWith _ i (c h) (c (T * h))
  rcases i with _ | _ | i
  · rw [famDiff, squareHtpy]
    simp only [map_add, Steenrod.cobd_cupWith _ hx, h₀, h₁, Steenrod.cobd_cobd,
      Steenrod.symCupWith, Steenrod.cupWith_add_left, Steenrod.cupWith_add_right,
      Steenrod.cupWith_zero_left, Steenrod.cupWith_zero_right]
    refine (one_smul (ZMod 2) _).symm.trans ?_
    match_scalars <;> decide
  · rw [famDiff, squareHtpy, squareHtpy, squareHtpy, hT]
    simp only [map_add, Steenrod.cobd_cupWith _ hx, h₀, h₁, Steenrod.cobd_cobd,
      Steenrod.symCupWith, Steenrod.cupWith_add_left, Steenrod.cupWith_add_right,
      Steenrod.cupWith_zero_left, Steenrod.cupWith_zero_right]
    refine (one_smul (ZMod 2) _).symm.trans ?_
    match_scalars <;> decide
  · rw [famDiff, squareHtpy, squareHtpy, squareHtpy, hT]
    simp only [map_add, Steenrod.cobd_cupWith _ hx, h₀, h₁, Steenrod.cobd_cobd,
      Steenrod.symCupWith, Steenrod.cupWith_add_left, Steenrod.cupWith_add_right,
      Steenrod.cupWith_zero_left, Steenrod.cupWith_zero_right]
    refine (one_smul (ZMod 2) _).symm.trans ?_
    match_scalars <;> decide

/-- **Steenrod's sum for `c + δv`** differs from the one for `c` by a coboundary. -/
theorem tot_square_add_cobd (hG : Nat.card G = 2) (hT : T ≠ 1) {n : ℕ}
    {c v : G → Steenrod.Cochains (tupleSet K)} (hc : ∀ h, Steenrod.cobd (c h) = 0)
    (hd : ∀ h, ∀ m ≠ n, c h m = 0) (hv : ∀ h, ∀ m, m + 1 ≠ n → v h m = 0) :
    tot K θ (n + 1) (square T fun h => c h + Steenrod.cobd (v h)) + tot K θ (n + 1) (square T c) =
      Steenrod.cobd (tot K θ (n + 1) (squareHtpy T c v)) := by
  have hdv : ∀ h, ∀ m ≠ n, Steenrod.cobd (v h) m = 0 := fun h m hm => by
    cases m with
    | zero => rfl
    | succ m =>
      funext w
      refine (cobd_succ_apply (v h) m w).trans ?_
      rw [hv h m hm]
      exact Finset.sum_const_zero
  have hv' : ∀ h, ∀ m ≠ n - 1, v h m = 0 := fun h m hm => hv h m (by omega)
  have h₁ : squareHtpy T c v (n + 1) = 0 := funext fun h => by
    have hlast : Steenrod.cupWith Steenrod.ndiag n (v (T * h)) (v h) = 0 := by
      cases n with
      | zero =>
        have : v h = 0 := funext fun m => hv h m (Nat.succ_ne_zero m)
        rw [this, Steenrod.cupWith_zero_right]
      | succ n =>
        exact Steenrod.cupWith_ndiag_eq_zero (hv' (T * h)) (hv' h) (Or.inl (Nat.lt_succ_self n))
    rw [squareHtpy, hlast,
      Steenrod.cupWith_ndiag_eq_zero (hv' h) (hd (T * h)) (Or.inr (Nat.lt_succ_self n)),
      Steenrod.cupWith_ndiag_eq_zero (hd h) (hv' (T * h)) (Or.inl (Nat.lt_succ_self n)),
      Steenrod.cupWith_ndiag_eq_zero (hv' h) (hdv (T * h)) (Or.inr (Nat.lt_succ_self n))]
    simp only [add_zero]
    rfl
  have h₂ : square T (fun h => c h + Steenrod.cobd (v h)) (n + 1) = 0 :=
    square_eq_zero T fun h m hm => by
      change c h m + Steenrod.cobd (v h) m = 0
      rw [hd h m hm, hdv h m hm, add_zero]
  rw [cobd_tot θ hG hT _ _ h₁, famDiff_squareHtpy hG hc, tot_add,
    tot_succ_of_eq_zero θ (n + 1) _ h₂, tot_succ_of_eq_zero θ (n + 1) _ (square_eq_zero T hd)]

end Cochains

end TopComb.CechBorel
