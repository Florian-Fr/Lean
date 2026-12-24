module

public import TopComb.CechBorel.PowerCech
public import TopComb.CechBorel.ProjectiveFixedSet

/-!
# Reduced powers on the cohomology rings

Let `p` be an odd prime. The reduced powers define linear maps `Pⁱ` of the graded rings
`Ȟ_G^*(X; ℤ_p)` (`CechBorel.ringPower`) and `Ȟ^*(X; ℤ_p)` (`Cech.ringPower`), with
`Pⁱ(x) ∈ Ȟ^{n + 2 i (p - 1)}` for `x` of even degree `n`. On odd degrees the maps are zero by
construction.

Let `G` have order `p` and act trivially on `F`, and let `D : Ȟ_G^*(F; ℤ_p) → Ȟ^*(F; ℤ_p)` be the
map "set `t = 1`". If `Ȟ^*(F; ℤ_p)` vanishes in odd degrees and `n` is even, then
`D(P¹ z) = P¹ D(z) + ∑ⱼ ((n - j) / 2) D(z)ⱼ` for `z ∈ Ȟⁿ_G(F; ℤ_p)`
(`CechBorel.dehomogenize_ringPower_one`).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset TopComb.Smith

universe u

namespace TopComb.CechBorel

section Ring

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- **The reduced power** `Pⁱ` on the ring `Ȟ_G^*(X; ℤ_p)`. -/
def ringPower (i : ℕ) : BorelRing p G X →ₗ[ZMod p] BorelRing p G X :=
  DirectSum.toModule (ZMod p) ℕ _ fun n => DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) _ ∘ₗ
    (reducedPower Set.univ ∅ i n (n + 2 * i * (p - 1)) rfl).hom

theorem ringPower_of (i n : ℕ) (x : BorelGroup p G X n) :
    ringPower i (DirectSum.of (BorelGroup p G X) n x) = DirectSum.of (BorelGroup p G X) _
      ((reducedPower Set.univ ∅ i n (n + 2 * i * (p - 1)) rfl).hom x) :=
  DirectSum.toModule_lof (ZMod p) n x

theorem ringPower_eq_zero {i n : ℕ} (h : n < 2 * i) (x : BorelGroup p G X n) :
    ringPower i (DirectSum.of (BorelGroup p G X) n x) = 0 := by
  rw [ringPower_of, reducedPower_eq_zero rfl h]
  exact map_zero _

/-- `Pⁱ x = xᵖ` for `x` of degree `2 i`. -/
theorem ringPower_top (i : ℕ) (x : BorelGroup p G X (2 * i)) :
    ringPower i (DirectSum.of (BorelGroup p G X) (2 * i) x) =
      DirectSum.of (BorelGroup p G X) (2 * i) x ^ p := by
  rw [ringPower_of]
  exact of_reducedPower_top rfl rfl x

/-- `P⁰ x = x` in the ring `Ȟ_G^*(X; ℤ_p)`, for `x` of even degree. -/
theorem of_reducedPower_zero (hp : p ≠ 2) {i n m : ℕ} (hi : i = 0) (hn : Even n)
    (h : n + 2 * i * (p - 1) = m) (x : BorelGroup p G X n) :
    DirectSum.of (BorelGroup p G X) m ((reducedPower Set.univ ∅ i n m h).hom x) =
      DirectSum.of (BorelGroup p G X) n x := by
  subst hi
  obtain rfl : n = m := by rw [← h, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  rw [reducedPower_zero hp hn]

/-- **`P¹` is a derivation** on the classes of even degrees. -/
theorem ringPower_one_mul (hp : p ≠ 2) {k l : ℕ} (hk : Even k) (hl : Even l)
    (x : BorelGroup p G X k) (y : BorelGroup p G X l) :
    ringPower 1 (DirectSum.of (BorelGroup p G X) k x * DirectSum.of (BorelGroup p G X) l y) =
      ringPower 1 (DirectSum.of (BorelGroup p G X) k x) * DirectSum.of (BorelGroup p G X) l y +
        DirectSum.of (BorelGroup p G X) k x *
          ringPower 1 (DirectSum.of (BorelGroup p G X) l y) := by
  have hd : ∀ i : Fin (1 + 1), (k + 2 * i * (p - 1)) + (l + 2 * (1 - i) * (p - 1)) =
      k + l + 2 * 1 * (p - 1) := fun i => by
    have : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases this with h | h <;> rw [h] <;> ring
  rw [borelOf_mul_of_eq rfl, ringPower_of, borelCup, reducedPower_cup hp _ rfl rfl hk hl hd,
    map_sum, Fin.sum_univ_two, ← borelOf_mul_of_eq (hd 0), ← borelOf_mul_of_eq (hd 1), add_comm,
    ringPower_of, ringPower_of]
  refine congrArg₂ (· + ·) 
    (congrArg₂ (· * ·) rfl (of_reducedPower_zero hp rfl hl _ y))
    (congrArg₂ (· * ·) (of_reducedPower_zero hp rfl hk _ x) rfl)

/-- The reduced powers are natural for the ring maps of equivariant maps. -/
theorem borelRingMap_ringPower {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (i : ℕ) (z : BorelRing p G Y) :
    borelRingMap hf hfe (ringPower i z) = ringPower i (borelRingMap hf hfe z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of n x =>
    rw [ringPower_of, borelRingMap_of, borelRingMap_of, ringPower_of]
    exact congrArg _ (cohomologyInMap_reducedPower (α := MonoidHom.id G) hf hfe _ _ _ x)

end Ring

section Classes

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- The class `w_a` as a homogeneous class. -/
theorem exists_pull_eq_of (a : ℕ) :
    ∃ x : BorelGroup p G X a, W.pull X a = DirectSum.of (BorelGroup p G X) a x :=
  ⟨_, rfl⟩

/-- **`P¹ tʲ = j tʲ⁺ᵖ⁻¹`** for the class `t` of degree two of `BG`. -/
theorem ringPower_one_pull (hp : p ≠ 2) (j : ℕ) : ringPower 1 (W.pull X (2 * j)) =
    (j : ZMod p) • W.pull X (2 * j + 2 * (p - 1)) := by
  induction j with
  | zero =>
    obtain ⟨x, hx⟩ := exists_pull_eq_of W X (2 * 0)
    rw [hx, ringPower_eq_zero (by omega), Nat.cast_zero, zero_smul]
  | succ j ih =>
    have h₂ : ringPower 1 (W.pull X 2) = W.pull X (2 * p) := by
      obtain ⟨x, hx⟩ := exists_pull_eq_of W X 2
      rw [hx, ringPower_top 1 x, ← hx]
      have : ∀ N, W.pull X 2 ^ N = W.pull X (2 * N) := fun N => by
        induction N with
        | zero => rw [pow_zero, Nat.mul_zero, pull_zero]
        | succ N ih => rw [pow_succ, ih, pull_mul W (Or.inr (Or.inr even_two)), Nat.mul_succ]
      exact this p
    have hm : W.pull X (2 * (j + 1)) = W.pull X (2 * j) * W.pull X 2 := by
      rw [pull_mul W (Or.inr (Or.inr even_two)), Nat.mul_succ]
    have hd : ringPower 1 (W.pull X (2 * j) * W.pull X 2) = ringPower 1 (W.pull X (2 * j)) *
        W.pull X 2 + W.pull X (2 * j) * ringPower 1 (W.pull X 2) := by
      obtain ⟨x, hx⟩ := exists_pull_eq_of W X (2 * j)
      obtain ⟨y, hy⟩ := exists_pull_eq_of W X 2
      rw [hx, hy]
      exact ringPower_one_mul hp (even_two_mul j) even_two x y
    have hP := (Fact.out : p.Prime).pos
    rw [hm, hd, ih, h₂, smul_mul_assoc, pull_mul W (Or.inr (Or.inr even_two)),
      pull_mul W (Or.inr (Or.inl (even_two_mul j))), Nat.cast_succ, add_smul, one_smul,
      show 2 * j + 2 * (p - 1) + 2 = 2 * (j + 1) + 2 * (p - 1) by ring,
      show 2 * j + 2 * p = 2 * (j + 1) + 2 * (p - 1) by omega]

end Classes

end TopComb.CechBorel

namespace TopComb.Cech

open TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The reduced power** `Pⁱ` on the ring `Ȟ^*(X; ℤ_p)`. -/
def ringPower (i : ℕ) : CohomologyRing (ZMod p) X →ₗ[ZMod p] CohomologyRing (ZMod p) X :=
  DirectSum.toModule (ZMod p) ℕ _ fun n =>
    DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) X) _ ∘ₗ
      (reducedPower ∅ i n (n + 2 * i * (p - 1)) rfl).hom

theorem ringPower_of (i n : ℕ) (x : CohomologyGroup (ZMod p) X n) :
    ringPower i (DirectSum.of (CohomologyGroup (ZMod p) X) n x) =
      DirectSum.of (CohomologyGroup (ZMod p) X) _
        ((reducedPower ∅ i n (n + 2 * i * (p - 1)) rfl).hom x) :=
  DirectSum.toModule_lof (ZMod p) n x

/-- The reduced powers are natural for the ring maps of continuous maps. -/
theorem cohomologyRingMap_ringPower {f : X → Y} (hf : Continuous f) (i : ℕ)
    (z : CohomologyRing (ZMod p) Y) :
    cohomologyRingMap hf (ringPower i z) = ringPower i (cohomologyRingMap hf z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of n x =>
    rw [ringPower_of, cohomologyRingMap_of, cohomologyRingMap_of, ringPower_of]
    exact congrArg _ (cohomologyMap_reducedPower hf _ _ _ _ _ x)

/-- `Pⁱ` raises the degree by `2 i (p - 1)`. -/
theorem degreePart_ringPower_of_ne {i n m : ℕ} (h : m ≠ n + 2 * i * (p - 1))
    (x : CohomologyGroup (ZMod p) X n) : degreePart (ZMod p) (CohomologyGroup (ZMod p) X) m
      (ringPower i (DirectSum.of (CohomologyGroup (ZMod p) X) n x)) = 0 := by
  rw [ringPower_of, degreePart_of_ne h]

theorem ringPower_eq_zero {i n : ℕ} (h : n < 2 * i) (x : CohomologyGroup (ZMod p) X n) :
    ringPower i (DirectSum.of (CohomologyGroup (ZMod p) X) n x) = 0 := by
  rw [ringPower_of, reducedPower_eq_zero rfl h]
  exact map_zero _

end TopComb.Cech

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- The reduced powers commute with the restriction to the fibre. -/
theorem fibreRingMap_ringPower (i : ℕ) (z : BorelRing p G X) :
    fibreRingMap p G X (ringPower i z) = Cech.ringPower i (fibreRingMap p G X z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of n x =>
    rw [ringPower_of, fibreRingMap_of, fibreRingMap_of, Cech.ringPower_of]
    exact congrArg _ (toCech_reducedPower _ _ _ _ x)

/-- For a trivial action the reduced powers commute with the pullback from `Ȟ^*(X; ℤ_p)`. -/
theorem baseRingMap_ringPower (hX : ∀ (g : G) (x : X), g • x = x) (i : ℕ)
    (z : Cech.CohomologyRing (ZMod p) X) :
    baseRingMap hX (Cech.ringPower i z) = ringPower i (baseRingMap hX z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of n x =>
    rw [Cech.ringPower_of, baseRingMap_of, baseRingMap_of, ringPower_of]
    exact congrArg _ (fromBase_reducedPower hX _ _ _ _ x)

end TopComb.CechBorel

namespace TopComb.Cech

open TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X]

/-- **`Pⁱ x = xᵖ`** for `x` of degree `2 i` in Čech cohomology. -/
theorem ringPower_top (i : ℕ) (x : CohomologyGroup (ZMod p) X (2 * i)) :
    ringPower i (DirectSum.of (CohomologyGroup (ZMod p) X) (2 * i) x) =
      DirectSum.of (CohomologyGroup (ZMod p) X) (2 * i) x ^ p := by
  have hX : ∀ (g : PUnit.{1}) (x : X), g • x = x := fun _ _ => rfl
  rw [← fibreRingMap_baseRingMap hX (ringPower i _), baseRingMap_ringPower, baseRingMap_of,
    CechBorel.ringPower_top, map_pow, ← baseRingMap_of, fibreRingMap_baseRingMap]

/-- **`P¹` is a derivation** on the classes of even degrees in Čech cohomology. -/
theorem ringPower_one_mul (hp : p ≠ 2) {k l : ℕ} (hk : Even k) (hl : Even l)
    (x : CohomologyGroup (ZMod p) X k) (y : CohomologyGroup (ZMod p) X l) :
    ringPower 1 (DirectSum.of (CohomologyGroup (ZMod p) X) k x *
      DirectSum.of (CohomologyGroup (ZMod p) X) l y) =
        ringPower 1 (DirectSum.of (CohomologyGroup (ZMod p) X) k x) *
          DirectSum.of (CohomologyGroup (ZMod p) X) l y +
            DirectSum.of (CohomologyGroup (ZMod p) X) k x *
              ringPower 1 (DirectSum.of (CohomologyGroup (ZMod p) X) l y) := by
  have hX : ∀ (g : PUnit.{1}) (x : X), g • x = x := fun _ _ => rfl
  have h := congrArg (fibreRingMap p PUnit.{1} X) (CechBorel.ringPower_one_mul hp hk hl
    ((fromBase (G := PUnit.{1}) p (∅ : Set X) hX k).hom x)
    ((fromBase (G := PUnit.{1}) p (∅ : Set X) hX l).hom y))
  rwa [← baseRingMap_of hX, ← baseRingMap_of hX, ← map_mul (baseRingMap hX),
    ← baseRingMap_ringPower, ← baseRingMap_ringPower, ← baseRingMap_ringPower, map_add,
    map_mul (fibreRingMap p PUnit.{1} X), map_mul (fibreRingMap p PUnit.{1} X),
    fibreRingMap_baseRingMap, fibreRingMap_baseRingMap, fibreRingMap_baseRingMap,
    fibreRingMap_baseRingMap, fibreRingMap_baseRingMap] at h

end TopComb.Cech

namespace TopComb.CechBorel

section Trivial

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F] (hG : Nat.card G = p)
  (hF : ∀ (g : G) (x : F), g • x = x)

/-- **The reduced power `P¹` at `t = 1`**: if `Ȟ^*(F; ℤ_p)` vanishes in odd degrees and `n` is even,
then `D(P¹ z) = P¹ D(z) + ∑ⱼ ((n - j) / 2) D(z)ⱼ` for `z ∈ Ȟⁿ_G(F; ℤ_p)`, where `D` is the map
"set `t = 1`". -/
theorem dehomogenize_ringPower_one (hp : p ≠ 2) {n : ℕ} (hn : Even n)
    (hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) F i))
    (z : BorelGroup p G F n) :
    dehomogenize W hG hF (ringPower 1 (DirectSum.of (BorelGroup p G F) n z)) =
      Cech.ringPower 1 (dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n z)) +
        ∑ j ∈ range (n + 1), (((n - j) / 2 : ℕ) : ZMod p) •
          degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) F) j
            (dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n z)) := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  have h1 : ∀ j ∈ range (n + 1), (((n - j) / 2 : ℕ) : ZMod p) •
      degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) F) j
        (∑ i : Fin (n + 1), DirectSum.of (Cech.CohomologyGroup (ZMod p) F) i (y i)) =
      ∑ i : Fin (n + 1), (((n - i) / 2 : ℕ) : ZMod p) •
        degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) F) j
          (DirectSum.of (Cech.CohomologyGroup (ZMod p) F) i (y i)) := fun j _ => by
    rw [map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j = i
    · rw [h]
    · rw [degreePart_of_ne h, smul_zero, smul_zero]
  rw [dehomogenize_of_trivialEquiv, sum_congr rfl h1, sum_comm, of_trivialEquiv, map_sum, map_sum,
    map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sum, sum_eq_single (i : ℕ) (fun j _ hj => degreePart_of_ne hj _)
      fun h => absurd (mem_range.2 i.2) h, degreePart_of_same]
  rcases Nat.even_or_odd (i : ℕ) with hi | hi
  · obtain ⟨j, hj⟩ : ∃ j, n - i = 2 * j := by
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hi
      exact ⟨a - b, by omega⟩
    rw [hj, Nat.mul_div_cancel_left _ two_pos, baseRingMap_of]
    have hd : ringPower 1 (W.pull F (2 * j) * DirectSum.of (BorelGroup p G F) i
        ((fromBase p ∅ hF i).hom (y i))) = ringPower 1 (W.pull F (2 * j)) *
          DirectSum.of (BorelGroup p G F) i ((fromBase p ∅ hF i).hom (y i)) + W.pull F (2 * j) *
            ringPower 1 (DirectSum.of (BorelGroup p G F) i ((fromBase p ∅ hF i).hom (y i))) := by
      obtain ⟨x, hx⟩ := exists_pull_eq_of W F (2 * j)
      rw [hx]
      exact ringPower_one_mul hp (even_two_mul j) hi x _
    rw [hd, ringPower_one_pull W F hp, ← baseRingMap_of hF, ← baseRingMap_ringPower, map_add,
      smul_mul_assoc, map_smul, dehomogenize_pull_mul_base, dehomogenize_pull_mul_base, add_comm]
  · have := hodd i hi
    rw [Subsingleton.elim (y i) 0, map_zero, map_zero, mul_zero, map_zero, map_zero, map_zero,
      smul_zero, add_zero]

end Trivial

end TopComb.CechBorel
