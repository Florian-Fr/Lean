module

public import TopComb.PosetProducts.ReesProduct
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.SubgroupComplexes.ConnectedComplexes
public import TopComb.AcyclicCat.HallTheorem
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The Rees product of a Boolean lattice and a chain

Let `V` be a finite set with `n + 1` elements, `B` the poset of the nonempty subsets of `V` and `C`
a chain with `n + 1` elements. The elements of the Rees product `B * C` are the pairs `(S, j)` with
`∅ ≠ S ⊆ V` and `0 ≤ j < |S|`, and `(S, j) ≤ (S', j')` if `S ⊆ S'` and `0 ≤ j' - j ≤ |S'| - |S|`.

* `TopComb.PosetProducts.BooleanRees V`: the Rees product.
* `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_booleanRees` (Björner, Welker): it is
  homotopy Cohen–Macaulay.
* `TopComb.PosetProducts.reducedEulerChar_booleanRees`: its reduced Euler characteristic is
  `(-1) ^ n D_{n + 1}`, where `D_{n + 1}` is the number of the permutations of `n + 1` elements
  without fixed points.
* `TopComb.PosetProducts.nonempty_homotopyEquiv_sphereBouquet_booleanRees`: the order complex is
  homotopy equivalent to a wedge of `D_{n + 1}` spheres of dimension `n`.
* `TopComb.PosetProducts.finrank_simplicialRedHom_booleanRees`: the dimension of the homology.

The number of the spheres was conjectured by Björner and Welker and determined by Jonsson. For the
proof here let `f(S, j) = μ(⊥, (S, j))` in the poset with an additional least element, and let
`F(S) = ∑_j f(S, j)`. The sum of the defining equations of `f(S, 0), …, f(S, |S| - 1)` is
`|S| + ∑_{∅ ≠ T ⊆ S} (|S| - |T| + 1) F(T) = 0`. Hence `F(S) = (-1) ^ |S| |S|!`, and the Euler
characteristic is an alternating sum of the numbers `(n + 1)! / k!`.

## References

* A. Björner, V. Welker, *Segre and Rees products of posets, with ring-theoretic applications*,
  J. Pure Appl. Algebra 198 (2005), 43–55, arXiv:math/0312516.
* J. Jonsson, *The Rees product of a Boolean algebra and a chain*, preprint, 2005.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike
  TopologicalSpace
open scoped ContinuousMap

universe u w

namespace TopComb.PosetProducts

section Moebius

/-- **The recursion for the Möbius function.** For every finite poset `X` there is a function `f`
with `1 + ∑_{y ≤ x} f y = 0` for all `x`, and the reduced Euler characteristic of the order complex
of `X` is `-(1 + ∑_y f y)`. Here `f x` is the value `μ(⊥, x)` in the poset `X` with an additional
least element. -/
theorem exists_reducedEulerChar_orderComplex_eq (X : Type u) [PartialOrder X] [Fintype X]
    [DecidableLE X] : ∃ f : X → ℤ, (∀ x, 1 + ∑ y, (if y ≤ x then f y else 0) = 0) ∧
      (orderComplex X).reducedEulerChar = -(1 + ∑ y, f y) := by
  classical
  let _ : Fintype (WithTop X) := inferInstanceAs (Fintype (Option X))
  let _ : Fintype (WithBot (WithTop X)) := inferInstanceAs (Fintype (Option (WithTop X)))
  let _ : LocallyFiniteOrder (WithBot (WithTop X)) := Fintype.toLocallyFiniteOrder
  have hsum (g : WithBot (WithTop X) → ℤ) :
      ∑ b, g b = g ⊥ + (g ⊤ + ∑ x : X, g ((x : WithTop X) : WithBot (WithTop X))) := by
    refine (Fintype.sum_option (α := WithTop X) g).trans (congrArg (g ⊥ + ·) ?_)
    exact Fintype.sum_option (α := X) fun b => g (some b)
  let m (b : WithBot (WithTop X)) : ℤ := IncidenceAlgebra.mu ℤ ⊥ b
  have hm (b : WithBot (WithTop X)) (hb : ⊥ ≠ b) : ∑ c, (if c ≤ b then m c else 0) = 0 := by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (a := (⊥ : WithBot (WithTop X))) (b := b)
    rw [ite_eq_right hb] at h
    refine Eq.trans ?_ h
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext c; simp) fun _ _ => rfl
  have hbot : m ⊥ = 1 := IncidenceAlgebra.mu_self _
  refine ⟨fun x => m ((x : WithTop X) : WithBot (WithTop X)), fun x => ?_, ?_⟩
  · have h := hm ((x : WithTop X) : WithBot (WithTop X)) (WithBot.bot_ne_coe)
    rw [hsum, ite_eq_left bot_le, hbot, ite_eq_right (by
      rw [top_le_iff]
      exact fun h => WithTop.coe_ne_top (WithBot.coe_injective h)), zero_add] at h
    simpa only [WithBot.coe_le_coe, WithTop.coe_le_coe] using h
  · have h := hm ⊤ WithBot.bot_ne_coe
    simp only [_root_.le_top, ite_true] at h
    rw [hsum, hbot] at h
    have h' : m ⊤ = (orderComplex {x : WithBot (WithTop X) // x ≠ ⊥ ∧ x ≠ ⊤}).reducedEulerChar :=
      (AcyclicCat.mu_bot_top_eq_reducedEulerChar ℤ).trans (Int.cast_id)
    let e : X ≃o {x : WithBot (WithTop X) // x ≠ ⊥ ∧ x ≠ ⊤} :=
      { toFun := fun x => ⟨((x : WithTop X) : WithBot (WithTop X)), WithBot.coe_ne_bot,
          fun h => WithTop.coe_ne_top (WithBot.coe_injective h)⟩
        invFun := fun y => (y.1.unbot y.2.1).untop fun h => y.2.2 (by
          rw [← WithBot.coe_unbot y.1 y.2.1, h]
          rfl)
        left_inv := fun _ => rfl
        right_inv := fun y => Subtype.ext (by simp)
        map_rel_iff' := by
          intro x y
          exact WithBot.coe_le_coe.trans WithTop.coe_le_coe }
    rw [AcyclicCat.reducedEulerChar_orderComplex_congr e, ← h']
    linarith

end Moebius

/-! ### Alternating sums of factorials -/

section Sums

theorem choose_succ_mul_factorial (a k : ℕ) :
    ((a + 1).choose (k + 1) : ℤ) * (k + 1).factorial = (a + 1) * (a.choose k * k.factorial) := by
  have h := Nat.add_one_mul_choose_eq a k
  rw [Nat.factorial_succ]
  have h' : ((a : ℤ) + 1) * a.choose k = (a + 1).choose (k + 1) * (k + 1) := by exact_mod_cast h
  push_cast
  linear_combination (-(k.factorial : ℤ)) * h'

theorem sum_choose_mul_factorial_eq_one (a : ℕ) : ∑ k ∈ Finset.range (a + 1),
    (a.choose k : ℤ) * ((a - k + 1 : ℤ) * ((-1) ^ k * k.factorial)) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have : ∀ k ∈ Finset.range (a + 1), ((a + 1).choose (k + 1) : ℤ) *
        (((a + 1 : ℕ) - (k + 1 : ℕ) + 1 : ℤ) * ((-1) ^ (k + 1) * (k + 1).factorial)) =
          -(a + 1) * (a.choose k * ((a - k + 1 : ℤ) * ((-1) ^ k * k.factorial))) := by
      intro k _
      have h := choose_succ_mul_factorial a k
      push_cast at h ⊢
      rw [pow_succ]
      linear_combination (-(a - k + 1 : ℤ) * (-1) ^ k) * h
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih]
    push_cast
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero]
    ring

theorem sum_choose_mul_factorial_eq_numDerangements (a : ℕ) : ∑ k ∈ Finset.range (a + 1),
    (a.choose k : ℤ) * ((-1) ^ k * k.factorial) = (-1) ^ a * numDerangements a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have : ∀ k ∈ Finset.range (a + 1), ((a + 1).choose (k + 1) : ℤ) *
        ((-1) ^ (k + 1) * (k + 1).factorial) =
          -(a + 1) * (a.choose k * ((-1) ^ k * k.factorial)) := by
      intro k _
      have h := choose_succ_mul_factorial a k
      rw [pow_succ]
      linear_combination (-(-1) ^ k) * h
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih, numDerangements_succ, pow_succ]
    have h : ((-1 : ℤ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; simp
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.factorial_zero, one_mul]
    linear_combination (-1 : ℤ) * h

end Sums

/-! ### The Euler characteristic -/

section Boolean

variable (V : Type) [Fintype V] [DecidableEq V]

/-- **The Rees product of the nonempty subsets of `V` and a chain** with as many elements as `V`.
Its elements are the pairs `(S, j)` with `S ≠ ∅` and `j < |S|`. -/
abbrev BooleanRees : Type :=
  ReesProduct (fun S : {S : Finset V // S.Nonempty} => S.1.card - 1)
    fun j : Fin (Fintype.card V) => j.1

variable {V}

noncomputable instance : Fintype (BooleanRees V) := Fintype.ofFinite _

omit [DecidableEq V] in
theorem booleanRees_le_iff {x y : BooleanRees V} : x ≤ y ↔ x.1.1.1 ⊆ y.1.1.1 ∧
    x.1.2.1 ≤ y.1.2.1 ∧ x.1.1.1.card - 1 + y.1.2.1 ≤ y.1.1.1.card - 1 + x.1.2.1 :=
  Iff.rfl

/-- The element `(S, j)`. -/
def booleanReesMk (S : Finset V) (j : Fin S.card) : BooleanRees V :=
  ⟨(⟨S, Finset.card_pos.1 (j.1.zero_le.trans_lt j.2)⟩, ⟨j.1, j.2.trans_le S.card_le_univ⟩),
    Nat.le_sub_one_of_lt j.2⟩

/-- For an element `(T, i)` there are `|S| - |T| + 1` elements of the form `(S, j)` that are larger
or equal, if `T ⊆ S`. -/
theorem sum_booleanReesMk (S : Finset V) (y : BooleanRees V) (c : ℤ) [DecidableLE (BooleanRees V)] :
    ∑ j : Fin S.card, (if y ≤ booleanReesMk S j then c else 0) =
      if y.1.1.1 ⊆ S then (S.card - y.1.1.1.card + 1 : ℤ) * c else 0 := by
  have hT : 0 < y.1.1.1.card := Finset.card_pos.2 y.1.1.2
  have hi : y.1.2.1 ≤ y.1.1.1.card - 1 := y.2
  split_ifs with h
  · have hle := Finset.card_le_card h
    let g (j : ℕ) : ℤ :=
      if y.1.2.1 ≤ j ∧ y.1.1.1.card - 1 + j ≤ S.card - 1 + y.1.2.1 then c else 0
    have h₁ (j : Fin S.card) : (if y ≤ booleanReesMk S j then c else 0) = g j.1 := by
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact booleanRees_le_iff.trans (and_iff_right h)
    rw [Finset.sum_congr rfl fun j _ => h₁ j, Fin.sum_univ_eq_sum_range g, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    have h₂ : (Finset.range S.card).filter (fun j => y.1.2.1 ≤ j ∧
        y.1.1.1.card - 1 + j ≤ S.card - 1 + y.1.2.1) =
          Finset.Icc y.1.2.1 (y.1.2.1 + (S.card - y.1.1.1.card)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [h₂, Nat.card_Icc]
    congr 1
    omega
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => h (booleanRees_le_iff.1 h').1

/-- **The Euler characteristic of the Rees product of a Boolean lattice and a chain.** -/
theorem reducedEulerChar_booleanRees : (orderComplex (BooleanRees V)).reducedEulerChar =
    -((-1) ^ Fintype.card V * numDerangements (Fintype.card V)) := by
  classical
  obtain ⟨f, hf, hχ⟩ := exists_reducedEulerChar_orderComplex_eq (BooleanRees V)
  let F (T : Finset V) : ℤ := ∑ y : BooleanRees V with y.1.1.1 = T, f y
  let G (T : Finset V) : ℤ := (-1) ^ T.card * T.card.factorial
  have hF (g : Finset V → ℤ) : ∑ y : BooleanRees V, g y.1.1.1 * f y = ∑ T, g T * F T := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun y : BooleanRees V => y.1.1.1)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  have hF₀ : F ∅ = 0 := Finset.sum_eq_zero fun y hy =>
    absurd (Finset.mem_filter.1 hy).2 y.1.1.2.ne_empty
  have hrec (S : Finset V) :
      ∑ T ∈ S.powerset, (S.card - T.card + 1 : ℤ) * F T = -S.card := by
    have h : ∑ j : Fin S.card, (1 + ∑ y, (if y ≤ booleanReesMk S j then f y else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => hf _
    rw [Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_congr rfl fun y _ => sum_booleanReesMk S y (f y)] at h
    have h' := hF fun T => if T ⊆ S then (S.card - T.card + 1 : ℤ) else 0
    simp only [ite_mul, zero_mul] at h'
    rw [h', ← Finset.sum_filter] at h
    have hS : Finset.univ.filter (· ⊆ S) = S.powerset := by ext; simp
    rw [hS] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  have hG (S : Finset V) : ∑ T ∈ S.powerset, (S.card - T.card + 1 : ℤ) * G T = 1 := by
    refine (Finset.sum_powerset_apply_card
      (fun k => (S.card - k + 1 : ℤ) * ((-1) ^ k * k.factorial))).trans ?_
    simp only [nsmul_eq_mul]
    exact sum_choose_mul_factorial_eq_one S.card
  have hFG (S : Finset V) : S.Nonempty → F S = G S := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      have hne : ∅ ∈ S.powerset.erase S :=
        Finset.mem_erase.2 ⟨hS.ne_empty.symm, Finset.empty_mem_powerset S⟩
      have h₁ := hrec S
      have h₂ := hG S
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S),
        ← Finset.add_sum_erase _ _ hne] at h₁ h₂
      have h₃ : ∑ T ∈ (S.powerset.erase S).erase ∅, (S.card - T.card + 1 : ℤ) * F T =
          ∑ T ∈ (S.powerset.erase S).erase ∅, (S.card - T.card + 1 : ℤ) * G T := by
        refine Finset.sum_congr rfl fun T hT => ?_
        obtain ⟨hT₀, hT⟩ := Finset.mem_erase.1 hT
        obtain ⟨hT₁, hT⟩ := Finset.mem_erase.1 hT
        rw [ih T (lt_of_le_of_ne (Finset.mem_powerset.1 hT) hT₁)
          (Finset.nonempty_iff_ne_empty.2 hT₀)]
      have hG₀ : G ∅ = 1 := by simp [G]
      rw [h₃, hF₀] at h₁
      rw [hG₀] at h₂
      simp only [Finset.card_empty, Nat.cast_zero] at h₁ h₂
      linarith
  have hsum : 1 + ∑ y, f y = ∑ T : Finset V, G T := by
    have h := hF fun _ => 1
    simp only [one_mul] at h
    rw [h, ← Finset.add_sum_erase _ F (Finset.mem_univ ∅),
      ← Finset.add_sum_erase _ G (Finset.mem_univ ∅), hF₀, zero_add]
    refine congrArg₂ _ (by simp [G]) (Finset.sum_congr rfl fun T hT => ?_)
    exact hFG T (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hT).1)
  rw [hχ, hsum, ← Finset.powerset_univ]
  refine congrArg _ ((Finset.sum_powerset_apply_card
    (fun k => ((-1) ^ k * k.factorial : ℤ))).trans ?_)
  simp only [nsmul_eq_mul]
  rw [Finset.card_univ, sum_choose_mul_factorial_eq_numDerangements]

/-! ### The homotopy type -/

/-- The poset of the nonempty subsets of a finite set is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_nonempty_finset :
    IsHomotopyCohenMacaulay
      (orderComplex {S : Finset V // S.Nonempty}).toPreAbstractSimplicialComplex := by
  have htop (A : Set {S : Finset V // S.Nonempty}) (hA : ∀ S ∈ A, ∀ T, S ≤ T → T ∈ A) :
      IsConnBelowDim (orderComplex A).toPreAbstractSimplicialComplex := by
    rcases isEmpty_or_nonempty A with h | ⟨⟨S, hS⟩⟩
    · exact fun τ hτ => h.elim (mem_orderComplex_iff.1 hτ).1.choose
    · have := contractibleSpace_realization_orderComplex_of_forall_le
        (⟨⟨Finset.univ, S.2.mono S.1.subset_univ⟩, hA S hS _ S.1.subset_univ⟩ : A)
        fun T => T.1.1.subset_univ
      have := (realizationHomeomorph (orderComplex A)).symm.contractibleSpace
      exact fun τ _ => IsConnBelow.of_contractibleSpace _
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals
    ((isConnBelowDim_orderComplex_congr OrderIso.Set.univ).1 (htop Set.univ fun _ _ _ _ => trivial))
    (fun S => ?_) (fun S => htop _ fun T hT U hU => lt_of_lt_of_le hT hU) fun S T _ => ?_
  · let e : Set.Iio S ≃o Set.Ioo (∅ : Finset V) S.1 :=
      { toFun := fun T => ⟨T.1.1, Finset.empty_ssubset.2 T.1.2, T.2⟩
        invFun := fun T => ⟨⟨T.1, Finset.empty_ssubset.1 T.2.1⟩, T.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (isConnBelowDim_orderComplex_congr e).2 (isConnBelowDim_Ioo_finset _ _)
  · let e : Set.Ioo S T ≃o Set.Ioo S.1 T.1 :=
      { toFun := fun U => ⟨U.1.1, U.2⟩
        invFun := fun U => ⟨⟨U.1, S.2.mono U.2.1.le⟩, U.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (isConnBelowDim_orderComplex_congr e).2 (isConnBelowDim_Ioo_finset _ _)

/-- If `r` is strictly monotone with values at most `n`, chains have at most `n + 1` elements. -/
theorem card_le_of_strictMono {X : Type*} [PartialOrder X] {r : X → ℕ} (hr : StrictMono r) {n : ℕ}
    (hn : ∀ x, r x ≤ n) {τ : Finset X} (hτ : τ ∈ (orderComplex X).toPreAbstractSimplicialComplex) :
    τ.card ≤ n + 1 := by
  rw [← Finset.card_range (n + 1), ← Finset.card_image_of_injOn (f := r) (s := τ) ?_]
  · exact Finset.card_le_card (Finset.image_subset_iff.2 fun x _ =>
      Finset.mem_range_succ_iff.2 (hn x))
  · intro x hx y hy hxy
    by_contra hne
    exact ((mem_orderComplex_iff.1 hτ).2 hx hy hne).elim
      (fun h => (hr (lt_of_le_of_ne h hne)).ne hxy)
      fun h => (hr (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy

/-- A homotopy Cohen–Macaulay poset with a strictly monotone function with values at most `n`
and a chain with `n + 1` elements is pure of dimension `n`. -/
theorem isPure_orderComplex_of_exists_card {X : Type} [PartialOrder X] [DecidableEq X]
    (h : IsHomotopyCohenMacaulay (orderComplex X).toPreAbstractSimplicialComplex) {r : X → ℕ}
    (hr : StrictMono r) {n : ℕ} (hn : ∀ x, r x ≤ n)
    (hτ : ∃ τ ∈ (orderComplex X).toPreAbstractSimplicialComplex, τ.card = n + 1) :
    IsPure (orderComplex X).toPreAbstractSimplicialComplex n := by
  obtain ⟨d, hd⟩ := (h.isCohenMacaulay (R := ℤ)).exists_isPure fun τ => card_le_of_strictMono hr hn
  obtain ⟨τ, hτ, hc⟩ := hτ
  obtain ⟨ρ, hρ, hτρ, hρd⟩ := hd.exists_coface hτ
  have h₁ := Finset.card_le_card hτρ
  have h₂ := card_le_of_strictMono hr hn hρ
  obtain rfl : d = n := by omega
  exact hd

omit [Fintype V] [DecidableEq V] in
theorem strictMono_card_sub_one : StrictMono fun S : {S : Finset V // S.Nonempty} => S.1.card - 1 :=
  fun S _ h => Nat.sub_lt_sub_right (Finset.card_pos.2 S.2) (Finset.card_lt_card h)

omit [DecidableEq V] in
theorem strictMono_booleanRees : StrictMono fun x : BooleanRees V => x.1.1.1.card - 1 := by
  intro x y h
  obtain ⟨h₁, h₂, h₃⟩ := booleanRees_le_iff.1 h.le
  refine lt_of_le_of_ne (Nat.sub_le_sub_right (Finset.card_le_card h₁) 1) fun he => h.ne ?_
  have hx := Finset.card_pos.2 x.1.1.2
  have hy := Finset.card_pos.2 y.1.1.2
  have he' : x.1.1.1.card - 1 = y.1.1.1.card - 1 := he
  exact Subtype.ext (Prod.ext (Subtype.ext (Finset.eq_of_subset_of_card_le h₁ (by omega)))
    (Fin.ext (by omega)))

variable {n : ℕ}

omit [DecidableEq V] in
theorem exists_card_eq_nonempty_finset (hV : Fintype.card V = n + 1) :
    ∃ τ ∈ (orderComplex {S : Finset V // S.Nonempty}).toPreAbstractSimplicialComplex,
      τ.card = n + 1 := by
  classical
  have hu : (Finset.univ : Finset V).card = n + 1 := Finset.card_univ.trans hV
  obtain ⟨C, h₁, h₂, h₃⟩ := exists_chain_finset (Finset.univ : Finset V)
    (Finset.card_pos.1 (by omega))
  obtain ⟨D, hD⟩ : ∃ D : Finset {S : Finset V // S.Nonempty},
      D = C.subtype fun S : Finset V => S.Nonempty := ⟨_, rfl⟩
  have hc : D.card = n + 1 := by
    rw [hD, Finset.card_subtype, Finset.filter_true_of_mem fun S hS => (h₂ S hS).1, h₃, hu]
  refine ⟨D, mem_orderComplex_iff.2 ⟨Finset.card_pos.1 (by omega), ?_⟩, hc⟩
  rw [hD]
  exact fun S hS T hT h => h₁ (Finset.mem_subtype.1 hS) (Finset.mem_subtype.1 hT)
    fun h' => h (Subtype.ext h')

omit [DecidableEq V] in
theorem exists_card_eq_booleanRees (hV : Fintype.card V = n + 1) :
    ∃ τ ∈ (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex, τ.card = n + 1 := by
  classical
  obtain ⟨τ, hτ, hc⟩ := exists_card_eq_nonempty_finset hV
  let e (S : {S : Finset V // S.Nonempty}) : BooleanRees V := ⟨(S, ⟨0, by omega⟩), Nat.zero_le _⟩
  have he (S T) (h : S ≤ T) : e S ≤ e T :=
    booleanRees_le_iff.2 ⟨h, le_rfl, Nat.sub_le_sub_right (Finset.card_le_card h) 1⟩
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hτ
  refine ⟨τ.image e, mem_orderComplex_iff'.2 ⟨hne.image e, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hy
    exact (hch S hS T hT).imp (he S T) (he T S)
  · have hinj : Function.Injective e := fun S T h =>
      congrArg (fun x : BooleanRees V => x.1.1) h
    exact (Finset.card_image_of_injective τ hinj).trans hc

/-- **The Rees product of the nonempty subsets of a set with `n + 1` elements and a chain with
`n + 1` elements is homotopy Cohen–Macaulay** (Björner, Welker). -/
theorem isHomotopyCohenMacaulay_orderComplex_booleanRees (hV : Fintype.card V = n + 1) :
    IsHomotopyCohenMacaulay (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex := by
  have hle (S : {S : Finset V // S.Nonempty}) : S.1.card - 1 ≤ n := by
    have := S.1.card_le_univ
    omega
  have hQ : IsHomotopyCohenMacaulay
      (orderComplex (Fin (Fintype.card V))).toPreAbstractSimplicialComplex :=
    isHomotopyCohenMacaulay_orderComplex_of_total le_total
  have hjn (j : Fin (Fintype.card V)) : j.1 ≤ n := by
    have := j.2
    omega
  have := contractibleSpace_realization_orderComplex_of_forall_le
    (⟨n, by omega⟩ : Fin (Fintype.card V)) fun j => hjn j
  refine isHomotopyCohenMacaulay_orderComplex_reesProduct
    isHomotopyCohenMacaulay_orderComplex_nonempty_finset hQ
    (isPure_orderComplex_of_exists_card isHomotopyCohenMacaulay_orderComplex_nonempty_finset
      strictMono_card_sub_one hle (exists_card_eq_nonempty_finset hV))
    strictMono_card_sub_one hle
    (isPure_orderComplex_of_exists_card hQ (fun _ _ h => h) hjn ⟨Finset.univ, ?_, ?_⟩)
    (fun _ _ h => h) hjn
  · exact mem_orderComplex_iff'.2 ⟨⟨⟨n, by omega⟩, Finset.mem_univ _⟩, fun x _ y _ => le_total x y⟩
  · rw [Finset.card_univ, Fintype.card_fin, hV]

/-- **The homotopy type of the Rees product of a Boolean lattice and a chain** (Jonsson). For a set
`V` with `n + 1` elements, the order complex of the Rees product of the nonempty subsets of `V` and
a chain with `n + 1` elements is homotopy equivalent to a wedge of `D_{n + 1}` spheres of dimension
`n`, where `D_{n + 1}` is the number of the permutations of `n + 1` elements without fixed
points. -/
theorem nonempty_homotopyEquiv_sphereBouquet_booleanRees (hV : Fintype.card V = n + 1) :
    Nonempty ((orderComplex (BooleanRees V)).Realization ≃ₕ
      TopCat.sphereBouquet (numDerangements (n + 1)) n) := by
  obtain ⟨τ, hτ, hc⟩ := exists_card_eq_booleanRees hV
  have h := (isHomotopyCohenMacaulay_orderComplex_booleanRees hV).isConnBelowDim τ hτ
  rw [hc, Nat.add_sub_cancel] at h
  have hle (x : BooleanRees V) : x.1.1.1.card - 1 ≤ n := by
    have := x.1.1.1.card_le_univ
    omega
  have : Finite (Face (orderComplex (BooleanRees V))) :=
    Finite.of_injective (fun σ => σ.1) Subtype.val_injective
  have key := (nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow (orderComplex (BooleanRees V))
    (fun σ hσ => card_le_of_strictMono strictMono_booleanRees hle hσ)
    ((IsConnBelow.homotopyEquiv_iff (realizationHomeomorph _).toHomotopyEquiv n).2 h)).2
  have habs : (orderComplex (BooleanRees V)).reducedEulerChar.natAbs = numDerangements (n + 1) := by
    rw [reducedEulerChar_booleanRees, hV, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]
  rwa [habs] at key

/-- **The homology of the Rees product of a Boolean lattice and a chain.** For a set `V` with
`n + 1` elements and every field `k`, the reduced homology in degree `n` has dimension `D_{n + 1}`,
the number of the permutations of `n + 1` elements without fixed points. In the lower degrees the
homology vanishes. -/
theorem finrank_simplicialRedHom_booleanRees (k : Type w) [Field k]
    (hV : Fintype.card V = n + 1) :
    IsAcyclicBelow k (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex (n + 1) ∧
      Module.finrank k (simplicialRedHom k
        (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex n) =
          numDerangements (n + 1) := by
  classical
  obtain ⟨τ, hτ, hc⟩ := exists_card_eq_booleanRees hV
  have hac : IsAcyclicBelow k (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex
      (n + 1) :=
    hc ▸ ((isHomotopyCohenMacaulay_orderComplex_booleanRees hV).isCohenMacaulay
      (R := k)).isAcyclicBelow hτ
  refine ⟨hac, ?_⟩
  have hle (x : BooleanRees V) : x.1.1.1.card - 1 ≤ n := by
    have := x.1.1.1.card_le_univ
    omega
  let _ := Classical.choice (exists_linearOrder (BooleanRees V))
  obtain ⟨e⟩ := nonempty_simplicialRedHom_equiv (R := k)
    (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex n
  have h := finrank_redHom_of_isAcyclicBelow (k := k) (Set.toFinite _)
    (fun σ hσ => card_le_of_strictMono strictMono_booleanRees hle hσ) hac
  have hχ : (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex.reducedEulerChar =
      -((-1) ^ (n + 1) * numDerangements (n + 1)) := by
    rw [← hV]
    exact (toPreAbstractSimplicialComplex_reducedEulerChar _).trans reducedEulerChar_booleanRees
  rw [hχ] at h
  have hs : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have h' : (Module.finrank k (simplicialRedHom k
      (orderComplex (BooleanRees V)).toPreAbstractSimplicialComplex n) : ℤ) =
        numDerangements (n + 1) := by
    rw [e.finrank_eq]
    refine h.trans ?_
    rw [pow_succ]
    linear_combination (numDerangements (n + 1) : ℤ) * hs
  exact_mod_cast h'

end Boolean

end TopComb.PosetProducts
