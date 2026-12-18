module

public import TopComb.Cech.SmithGysinVanishing
public import TopComb.Cech.FloydEuler

/-!
# Ranks in the Smith–Gysin sequence: the rational Floyd theorems, semifree case

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.9 (p. 163) and
Corollary III.10.11 (p. 164) for a semifree action of the circle `T` on a paracompact Hausdorff
space `X` with finitistic orbit space `X*`, `A ⊆ X` closed and invariant, and coefficients in a
module `M` over a field `k`. Write `O^j = Ȟʲ(X*, A* ∪ X^T)`, `F^j = Ȟʲ(X^T, A^T)` and
`H^j = Ȟʲ(X, A)`; the Smith–Gysin sequence (10.6) is
`⋯ → O^{j−1} × F^j → O^{j+1} → H^{j+1} → O^j × F^{j+1} → ⋯`, starting with
`0 → O⁰ → H⁰ → F⁰ → O¹ → H¹`.

* **The algebra** (`TopComb.floyd_engine_two`, `TopComb.tsum_eq_tsum_of_rank_triangle`,
  `TopComb.gradedEulerChar_eq_of_smithGysin`): Floyd's descending induction in steps of two
  degrees; the sums `∑ hᵢ = ∑ fᵢ` from short exact sequences `0 → Hᵢ → Vᵢ × Fᵢ → Vᵢ₊₁ → 0` in
  `ℕ∞`, given that the `Vᵢ` vanish in large degrees once the `Hᵢ` do; and `χ(H) = χ(F)` for an
  exact sequence of the shape of (10.6).
* **Vanishing in one parity** (`TopComb.Cech.subsingleton_cohomology_orbit_of_parity`): if
  `Ȟʲ⁺¹(X, A) = 0` for all `j ≥ n` with `j ≡ n (mod 2)`, then `O^j = 0` for all these `j`: `μ^*`
  is injective there and the powers of the Euler class vanish on the finitistic `B_N` (the
  argument of Proposition III.10.7 restricted to one parity).
* **Theorem III.10.9, semifree case** (`TopComb.Cech.shiftRank_add_tsum_fixed_le`): for every `n`,
  `rk O^{n−1} + ∑ᵢ rk F^{n+2i} ≤ ∑ᵢ rk H^{n+2i}` in `ℕ∞`, with `O^{−1} = 0`
  (`TopComb.shiftRank`); and `χ(X, A) = χ(X^T, A^T)` when `Ȟ*(X, A)` is finitely generated
  (`TopComb.Cech.gradedEulerChar_eq_of_semifree`).
* **Corollary III.10.11, semifree case** (`TopComb.Cech.fixed_odd_of_semifree`,
  `TopComb.Cech.fixed_even_of_semifree`): if `H^j = 0` for all odd (even) `j`, then `F^j = 0`
  for all odd (even) `j` and `∑ rk F^j = ∑ rk H^j` in `ℕ∞`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v w

namespace TopComb

section Algebra

/-- **The shifted ranks** `f (m − 1)`, with value `0` at `m = 0` (the book's `Ȟ⁻¹ = 0`). -/
def shiftRank (f : ℕ → ℕ∞) : ℕ → ℕ∞
  | 0 => 0
  | m + 1 => f m

@[simp] theorem shiftRank_zero (f : ℕ → ℕ∞) : shiftRank f 0 = 0 :=
  rfl

@[simp] theorem shiftRank_succ (f : ℕ → ℕ∞) (m : ℕ) : shiftRank f (m + 1) = f m :=
  rfl

/-- A sum over `j ≥ 0` is the sum over `ℕ`. -/
theorem tsum_Ici_zero (f : ℕ → ℕ∞) : ∑' j : Set.Ici 0, f j = ∑' j, f j :=
  (Equiv.subtypeUnivEquiv fun j => Set.mem_Ici.2 (Nat.zero_le j)).tsum_eq f

/-- **A finite sum in `ℕ∞` over `ℕ` has finitely many nonzero terms.** -/
theorem exists_forall_ge_eq_zero_of_tsum_lt_top {f : ℕ → ℕ∞} (h : ∑' j, f j < ⊤) :
    ∃ N, ∀ j, N ≤ j → f j = 0 :=
  exists_forall_ge_eq_zero_of_tsum_Ici_lt_top (n := 0) (by rwa [tsum_Ici_zero])

/-- **Floyd's descending induction in steps of two** (Bredon, the argument of Theorem III.4.1
applied to (10.6), p. 163): if `a m + b m ≤ a (m + 2) + c m` for `m = n + 2i` and
`a (n + 2i) = 0` for large `i`, then `a n + ∑ᵢ b (n + 2i) ≤ ∑ᵢ c (n + 2i)` in `ℕ∞`. -/
theorem floyd_engine_two {a b c : ℕ → ℕ∞} {n : ℕ}
    (step : ∀ i, a (n + 2 * i) + b (n + 2 * i) ≤ a (n + 2 * i + 2) + c (n + 2 * i))
    (van : ∃ N, ∀ i, N ≤ i → a (n + 2 * i) = 0) :
    a n + ∑' i, b (n + 2 * i) ≤ ∑' i, c (n + 2 * i) := by
  have h := floyd_engine (p := 2) (a := fun _ m => a (n + 2 * m)) (b := fun m => b (n + 2 * m))
    (c := fun m => c (n + 2 * m)) (fun _ _ _ m => step m)
    (van.imp fun _ hN _ _ _ j hj => hN j hj) (i := 1) le_rfl le_rfl 0
  rwa [tsum_Ici_zero (fun j => b (n + 2 * j)), tsum_Ici_zero (fun j => c (n + 2 * j)), mul_zero,
    add_zero] at h

/-- **Cancellation of a finite term**: `x + a = a` with `a` finite forces `x = 0`. -/
theorem eq_zero_of_add_eq_self {x a : ℕ∞} (ha : a ≠ ⊤) (h : x + a = a) : x = 0 := by
  obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  induction x using ENat.recTopCoe with
  | top => simp at h
  | coe x =>
    rw [← Nat.cast_add, Nat.cast_inj] at h
    exact_mod_cast (by omega : x = 0)

/-- **The partial sums of a triangle of ranks**: if `h i + v (i + 1) = v i + f i` and `v 0 = 0`,
then `∑_{i < n} h i + v n = ∑_{i < n} f i`. -/
theorem sum_add_eq_sum_of_rank_triangle {h f v : ℕ → ℕ∞} (hv0 : v 0 = 0)
    (E : ∀ i, h i + v (i + 1) = v i + f i) (n : ℕ) :
    ∑ i ∈ Finset.range n, h i + v n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [hv0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, E, ← add_assoc, ih]

/-- **Eventual vanishing from a finite sum of the cokernels** (Bredon, proof of
Corollary III.10.11, p. 164): if `h i + v (i + 1) = v i + f i`, `v 0 = 0` and `∑ f i < ∞`, then
the `v i` are finite and eventually constant, so that `h i = 0` for large `i`. -/
theorem exists_forall_ge_eq_zero_of_rank_triangle {h f v : ℕ → ℕ∞} (hv0 : v 0 = 0)
    (E : ∀ i, h i + v (i + 1) = v i + f i) (hf : ∑' i, f i < ⊤) :
    ∃ L, ∀ i, L ≤ i → h i = 0 := by
  obtain ⟨K, hK⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hf
  have hvf : ∀ i, v i ≠ ⊤ := by
    intro i
    induction i with
    | zero => rw [hv0]; exact ENat.zero_ne_top
    | succ i ih =>
      refine ne_top_of_le_ne_top ?_ (le_add_self.trans (E i).le)
      exact (ENat.add_lt_top.mpr ⟨ih.lt_top, (le_tsum f i).trans_lt hf⟩).ne
  let w : ℕ → ℕ := fun i => (v (K + i)).toNat
  have hw : Antitone w := antitone_nat_of_succ_le fun i => by
    have e := E (K + i)
    rw [hK (K + i) (by omega), add_zero] at e
    exact ENat.toNat_le_toNat (le_add_self.trans e.le) (hvf _)
  classical
  let m := Nat.find (⟨w 0, 0, rfl⟩ : ∃ x, ∃ i, w i = x)
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec (⟨w 0, 0, rfl⟩ : ∃ x, ∃ i, w i = x)
  have hconst : ∀ j, i₀ ≤ j → w j = m := fun j hj =>
    le_antisymm ((hw hj).trans_eq hi₀) (Nat.find_min' _ ⟨j, rfl⟩)
  refine ⟨K + i₀, fun i hi => ?_⟩
  have e := E i
  rw [hK i (by omega), add_zero] at e
  have hvi : v (i + 1) = v i := by
    rw [← ENat.natCast_toNat (hvf (i + 1)), ← ENat.natCast_toNat (hvf i)]
    have h1 := hconst (i + 1 - K) (by omega)
    have h2 := hconst (i - K) (by omega)
    simp only [w, show K + (i + 1 - K) = i + 1 by omega, show K + (i - K) = i by omega] at h1 h2
    rw [h1, h2]
  rw [hvi] at e
  exact eq_zero_of_add_eq_self (hvf i) e

/-- **Equal sums from short exact sequences** (Bredon, proof of Corollary III.10.11, p. 164, "upon
adding and canceling"): if `h i + v (i + 1) = v i + f i` in `ℕ∞` (the ranks of short exact
sequences `0 → Hᵢ → Vᵢ × Fᵢ → Vᵢ₊₁ → 0`), `v 0 = 0`, and the `v i` vanish in large degrees as soon
as the `h i` do, then `∑ h i = ∑ f i`. -/
theorem tsum_eq_tsum_of_rank_triangle {h f v : ℕ → ℕ∞} (hv0 : v 0 = 0)
    (E : ∀ i, h i + v (i + 1) = v i + f i)
    (T : (∃ L, ∀ i, L ≤ i → h i = 0) → ∃ L, ∀ i, L ≤ i → v i = 0) :
    ∑' i, h i = ∑' i, f i := by
  have key : (∃ L, ∀ i, L ≤ i → h i = 0) → ∑' i, h i = ∑' i, f i := by
    intro hh
    obtain ⟨L₁, hL₁⟩ := hh
    obtain ⟨L₂, hL₂⟩ := T ⟨L₁, hL₁⟩
    set L := max L₁ L₂
    have hfL : ∀ i, L ≤ i → f i = 0 := fun i hi => by
      have e := E i
      rw [hL₁ i (by omega), hL₂ (i + 1) (by omega), hL₂ i (by omega), zero_add,
        zero_add] at e
      exact e.symm
    rw [tsum_eq_sum (s := Finset.range L) fun i hi => hL₁ i (by simp at hi; omega),
      tsum_eq_sum (s := Finset.range L) fun i hi => hfL i (by simpa using hi)]
    have := sum_add_eq_sum_of_rank_triangle hv0 E L
    rwa [hL₂ L (le_max_right _ _), add_zero] at this
  rcases (le_top (a := ∑' i, h i)).lt_or_eq with hh | hh
  · exact key (exists_forall_ge_eq_zero_of_tsum_lt_top hh)
  rcases (le_top (a := ∑' i, f i)).lt_or_eq with hf | hf
  · exact key (exists_forall_ge_eq_zero_of_rank_triangle hv0 E hf)
  · rw [hh, hf]

variable {k : Type v} [DivisionRing k]

/-- **Ranks in a short exact sequence**: if `0 → A → B → C → 0` is exact,
`rk B = rk A + rk C`. -/
theorem rankENat_eq_add_of_shortExact {A B C : Type w} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] {f : A →ₗ[k] B} {g : B →ₗ[k] C}
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Function.Surjective g) :
    rankENat k B = rankENat k A + rankENat k C := by
  have h1 := LinearMap.rank_range_add_rank_ker g
  rw [h.linearMap_ker_eq, LinearMap.range_eq_top.mpr hg, rank_top,
    rank_range_of_injective f hf] at h1
  rw [rankENat, ← h1, map_add, add_comm]

end Algebra

section EulerAlgebra

variable {k : Type v} [Field k] {O H F : ℕ → Type w} [∀ n, AddCommGroup (O n)]
  [∀ n, Module k (O n)] [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  [∀ n, AddCommGroup (F n)] [∀ n, Module k (F n)] [∀ n, FiniteDimensional k (O n)]
  [∀ n, FiniteDimensional k (H n)] [∀ n, FiniteDimensional k (F n)]

/-- **Euler characteristics in a sequence of the shape of (10.6)** (Bredon, Theorem III.10.9,
p. 163): for an exact sequence
`0 → O⁰ → H⁰ → F⁰ → O¹ → H¹ → O⁰ × F¹ → O² → H² → O¹ × F² → O³ → ⋯` of finite-dimensional
vector spaces vanishing in degrees `≥ N`, `χ(H) = χ(F)`. -/
theorem gradedEulerChar_eq_of_smithGysin (p : ∀ n, O n →ₗ[k] H n) (r : H 0 →ₗ[k] F 0)
    (δ : F 0 →ₗ[k] O 1) (g : ∀ i, H (i + 1) →ₗ[k] O i × F (i + 1))
    (d : ∀ i, O i × F (i + 1) →ₗ[k] O (i + 2)) (hp0 : Function.Injective (p 0))
    (hpr : Function.Exact (p 0) r) (hrδ : Function.Exact r δ) (hδp : Function.Exact δ (p 1))
    (hpg : ∀ i, Function.Exact (p (i + 1)) (g i)) (hgd : ∀ i, Function.Exact (g i) (d i))
    (hdp : ∀ i, Function.Exact (d i) (p (i + 2))) (N : ℕ)
    (hO : ∀ n, N ≤ n → Subsingleton (O n)) (hH : ∀ n, N ≤ n → Subsingleton (H n))
    (hF : ∀ n, N ≤ n → Subsingleton (F n)) :
    gradedEulerChar k H = gradedEulerChar k F := by
  rw [gradedEulerChar_eq_sum (N + 1) fun n hn => hH n (by omega),
    gradedEulerChar_eq_sum (N + 1) fun n hn => hF n (by omega)]
  let o : ℕ → ℤ := fun n => Module.finrank k (O n)
  let f : ℕ → ℤ := fun n => Module.finrank k (F n)
  let c : ℕ → ℤ := fun
    | 0 => f 0
    | i + 1 => o i + f (i + 1)
  let x : ℕ → ℤ := fun
    | 0 => 0
    | 1 => Module.finrank k (LinearMap.range δ)
    | i + 2 => Module.finrank k (LinearMap.range (d i))
  let z : ℕ → ℤ := fun
    | 0 => Module.finrank k (LinearMap.range r)
    | i + 1 => Module.finrank k (LinearMap.range (g i))
  have hzero : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [FiniteDimensional k W] [Subsingleton W] (e : V →ₗ[k] W),
      (Module.finrank k (LinearMap.range e) : ℤ) = 0 := fun e => by
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have key := sum_alternating_eq_of_triangle (a := o)
    (b := fun n => (Module.finrank k (H n) : ℤ)) (c := c) (x := x)
    (y := fun n => Module.finrank k (LinearMap.range (p n))) (z := z) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) rfl (N + 1) ?_
  · have hc : ∀ M, ∑ n ∈ Finset.range (M + 1), (-1 : ℤ) ^ n * c n +
        ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * o n =
          ∑ n ∈ Finset.range (M + 1), (-1 : ℤ) ^ n * f n := by
      intro M
      induction M with
      | zero => simp [c]
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => (-1 : ℤ) ^ n * o n),
          Finset.sum_range_succ (fun n => (-1 : ℤ) ^ n * f n)]
        simp only [c]
        linear_combination ih
    have ho : ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * o n =
        ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * o n := by
      rw [Finset.sum_range_succ]
      have := hO N le_rfl
      simp [o, Module.finrank_zero_of_subsingleton]
    have := hc N
    simp only [f] at this
    rw [key, ho]
    linarith
  · rcases n with _ | _ | i
    · have h1 := LinearMap.finrank_range_add_finrank_ker (p 0)
      rw [LinearMap.ker_eq_bot.mpr hp0, finrank_bot] at h1
      simp only [o, x]
      omega
    · exact finrank_eq_of_exact hδp
    · exact finrank_eq_of_exact (hdp i)
  · rcases n with _ | i
    · exact finrank_eq_of_exact hpr
    · exact finrank_eq_of_exact (hpg i)
  · rcases n with _ | i
    · exact finrank_eq_of_exact hrδ
    · show (o i + f (i + 1) : ℤ) = _
      rw [← finrank_eq_of_exact (hgd i), Module.finrank_prod]
      push_cast
      rfl
  · rcases N with _ | N
    · have := hO 1 (by omega)
      exact hzero δ
    · have := hO (N + 2) (by omega)
      exact hzero (d N)

end EulerAlgebra

namespace Cech

section Parity

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

/-- **The descent along `μ^*` in one parity** (Bredon, p. 163): if `μ^*` is injective on
`Ȟʲ(X*, A* ∪ X^T; M)` for `j ≥ n`, `j ≡ n (mod 2)`, `N*` is a closed neighbourhood of `X^T` and
`x ∈ Ȟʲ(X*, A* ∪ N*; M)`, `j ≥ n`, `j ≡ n (mod 2)`, has an image `x|` in
`Ȟʲ(B_N, (A* ∪ N*) ∩ B_N; M)` with `eᵏ ∪ x| = 0`, then `x` restricts to `0` in
`Ȟʲ(X*, A* ∪ X^T; M)`. -/
theorem restrictMap_eq_zero_of_cup_eq_zero_of_parity {n : ℕ}
    (hinj : ∀ j, n ≤ j → j % 2 = n % 2 →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (k : ℕ) :
    ∀ (j : ℕ), n ≤ j → j % 2 = n % 2 →
      ∀ (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M j)
        (m : ℕ) (hm : 2 * k + j = m),
      cup (Smith.smulPairing R M) subset_union_right hm
          (cupPow (eulerClass (thomClass R (outsidePart_free hfree hFN)
            (finitistic_outsidePart hB N))) k)
          ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
            (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) = 0 →
        (restrictMap M j (union_subset_union_right _ (hFN.trans interior_subset))).hom x =
          0 := by
  induction k with
  | zero =>
    intro j _ _ x m hm h
    obtain rfl : j = m := by omega
    have h' := (one_cup ((cohomologyMap .rel M j (outsideBase N).continuous
      (punit_equivariant _)
      (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x)).symm.trans h
    have hx : x = 0 := (bijective_outsideBase M j hN (isClosed_orbitMk_image_union hA hAc hN)
      subset_union_right).1 (h'.trans (map_zero _).symm)
    rw [hx, map_zero]
  | succ k ih =>
    intro j hj hjp x m hm h
    set e := eulerClass (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N))
    obtain ⟨y, hy⟩ := (bijective_outsideBase M (j + 2) hN
      (isClosed_orbitMk_image_union hA hAc hN) subset_union_right).2
      (gysinCup e M _ j ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
        (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x))
    have hm' : 2 * k + (j + 2) = m := by omega
    rw [cup_cupPow_succ e k j m hm hm', ← hy] at h
    have hy0 := ih (j + 2) (by omega) (by omega) y m hm' h
    have hμ := smithGysinEuler_restrictMap M hfree hB hA hAc hN hFN j x y hy
    rw [hy0] at hμ
    exact hinj j hj hjp (hμ.trans (map_zero _).symm)

include hfree hB hA hAc in
/-- **Vanishing of `Ȟ(X*, A* ∪ X^T)` in one parity from the injectivity of `μ^*`** (Bredon,
p. 163): if `μ^*` is injective on `Ȟʲ(X*, A* ∪ X^T; M)` for all `j ≥ n` with `j ≡ n (mod 2)`,
then `Ȟʲ(X*, A* ∪ X^T; M) = 0` for these `j`. -/
theorem subsingleton_cohomology_orbit_of_injective_of_parity {n : ℕ}
    (hinj : ∀ j, n ≤ j → j % 2 = n % 2 →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    (j : ℕ) (hj : n ≤ j) (hjp : j % 2 = n % 2) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) := by
  suffices h : ∀ x : cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j, x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_union (orbitMk Circle X '' A)
    (orbitMk Circle X '' fixedPoints Circle X)).exists_restrictMap_eq M j x
  have hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N :=
    subset_interior_iff_mem_nhdsSet.2 hN.2
  obtain ⟨K, hK⟩ := cupPow_cup_eq_zero (finitistic_outsidePart hB N) two_pos
    (eulerClass (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N)))
    ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
      (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y)
  exact restrictMap_eq_zero_of_cup_eq_zero_of_parity M hfree hB hA hAc hinj hN.1 hFN K j hj hjp
    y _ rfl (hK K le_rfl)

include hfree hB hA hAc in
/-- **Vanishing of `Ȟ(X*, A* ∪ X^T)` in one parity** (Bredon, proof of Proposition III.10.7,
p. 163, in one parity): if `Ȟʲ⁺¹(X, A; M) = 0` for all `j ≥ n` with `j ≡ n (mod 2)`, then
`Ȟʲ(X*, A* ∪ X^T; M) = 0` for these `j`. -/
theorem subsingleton_cohomology_orbit_of_parity {n : ℕ}
    (hX : ∀ j, n ≤ j → j % 2 = n % 2 → Subsingleton (cohomology PUnit.{1} X A M (j + 1)))
    (j : ℕ) (hj : n ≤ j) (hjp : j % 2 = n % 2) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) :=
  subsingleton_cohomology_orbit_of_injective_of_parity M hfree hB hA hAc
    (fun j hj hjp => injective_smithGysinEuler M hA hAc _ (hX j hj hjp)) j hj hjp

end Parity

section Rank

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {k : Type v} [Field k]
  (M : ModuleCat.{max u v} k)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

/-- `rk Ȟʲ(X*, A* ∪ X^T; M)`. -/
abbrev orbitUnionRank (j : ℕ) : ℕ∞ :=
  rankENat k (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
    (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j)

/-- `rk Ȟʲ(X^T, A^T; M)`. -/
abbrev fixedRank (j : ℕ) : ℕ∞ :=
  rankENat k (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j)

/-- `rk Ȟʲ(X, A; M)`. -/
abbrev pairRank (j : ℕ) : ℕ∞ :=
  rankENat k (cohomology PUnit.{1} X A M j)

include hfree hB hA hAc in
/-- **The inequality of the Smith–Gysin sequence** (Bredon, (10.6) and the argument of 4.1,
p. 163): `rk O^{m−1} + rk F^m ≤ rk O^{m+1} + rk H^m`, with `O^{−1} = 0`. -/
theorem shiftRank_add_fixedRank_le (m : ℕ) :
    shiftRank (orbitUnionRank M (A := A)) m + fixedRank M (A := A) m ≤
      shiftRank (orbitUnionRank M (A := A)) (m + 2) + pairRank M (A := A) m := by
  rcases m with _ | i
  · have h := rankENat_le_of_exact (exact_smithGysinRestrict_fixedConnecting_zero M hA hAc
      (subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1) (by norm_num)))
    rw [shiftRank_zero, zero_add, shiftRank_succ, add_comm]
    exact h
  · have h := rankENat_le_of_exact (exact_smithGysin₂ M hA hAc
      (semifreeThomIso M hfree hB hA hAc) i)
    rw [rankENat_prod] at h
    exact h.trans_eq (add_comm _ _)

include hfree hB hA hAc in
/-- **Theorem III.10.9, semifree case, the inequality** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.9, p. 163): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients `M` over a field `k`,
`rk Ȟⁿ⁻¹(X*, A* ∪ X^T) + ∑ᵢ rk Ȟⁿ⁺²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟⁿ⁺²ⁱ(X, A)` in `ℕ∞`, where
`Ȟ⁻¹ = 0`. -/
theorem shiftRank_add_tsum_fixed_le (n : ℕ) :
    shiftRank (orbitUnionRank M (A := A)) n + ∑' i, fixedRank M (A := A) (n + 2 * i) ≤
      ∑' i, pairRank M (A := A) (n + 2 * i) := by
  rcases (le_top (a := ∑' i, pairRank M (A := A) (n + 2 * i))).lt_or_eq with hfin | htop
  · obtain ⟨I, hI⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hfin
    refine floyd_engine_two (fun i => shiftRank_add_fixedRank_le M hfree hB hA hAc _)
      ⟨I + 1, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, n + 2 * i = j + 1 := ⟨n + 2 * i - 1, by omega⟩
    rw [hj, shiftRank_succ]
    have := subsingleton_cohomology_orbit_of_parity M hfree hB hA hAc (n := n + 2 * I + 1)
      (fun j' hj' hjp' => by
        obtain ⟨i', hi'⟩ : ∃ i', j' + 1 = n + 2 * i' := ⟨(j' + 1 - n) / 2, by omega⟩
        rw [hi']
        exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hI i' (by omega))))
      j (by omega) (by omega)
    exact rankENat_eq_zero
  · rw [htop]
    exact le_top

include hfree hB hA hAc in
/-- **The ranks of `Ȟ*(X^T, A^T)` in degrees `≡ 0 (mod 2)`**: Theorem III.10.9 for `n = 0`. -/
theorem tsum_fixed_even_le :
    ∑' i, fixedRank M (A := A) (2 * i) ≤ ∑' i, pairRank M (A := A) (2 * i) := by
  have h := shiftRank_add_tsum_fixed_le M hfree hB hA hAc 0
  simp only [shiftRank_zero, zero_add] at h
  exact h

include hfree hB hA hAc in
/-- **Theorem III.10.9, semifree case, the Euler characteristic** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem III.10.9, p. 163): if `Ȟ*(X, A; M)` is finitely generated
over the field `k`, then `χ(X, A) = χ(X^T, A^T)`. -/
theorem gradedEulerChar_eq_of_semifree (h : CohomologyFG X A M) :
    gradedEulerChar k (fun i => cohomology PUnit.{1} X A M i) =
      gradedEulerChar k (fun i =>
        cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i) := by
  obtain ⟨hFf, nF, hnF⟩ := cohomologyFG_fixed_of_semifree M hfree hB hA hAc h
  obtain ⟨hOf, nO, hnO⟩ := cohomologyFG_orbit_union_of_semifree M hfree hB hA hAc h
  obtain ⟨hHf, nH, hnH⟩ := h
  have hS₁ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1)
    (by norm_num)
  let ψ := semifreeThomIso M hfree hB hA hAc
  exact gradedEulerChar_eq_of_smithGysin (smithGysinPullback M (A := A))
    (smithGysinRestrict M (A := A) 0) (smithGysinFixedConnecting M hA hAc 0)
    (smithGysinMap₂ M hA hAc ψ) (smithGysinMap₃ M hA hAc ψ)
    (injective_smithGysinPullback_zero M hA hAc
      (subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 0) (by norm_num)))
    (exact_smithGysinPullback_restrict_zero M hA hAc hS₁)
    (exact_smithGysinRestrict_fixedConnecting_zero M hA hAc hS₁)
    (exact_smithGysinFixedConnecting_pullback_zero M hA hAc hS₁)
    (exact_smithGysin₁ M hA hAc ψ) (exact_smithGysin₂ M hA hAc ψ) (exact_smithGysin₃ M hA hAc ψ)
    (max nO (max nH nF) + 1) (fun n hn => hnO n (by omega)) (fun n hn => hnH n (by omega))
    (fun n hn => hnF n (by omega))

include hfree hB hA hAc in
/-- **Corollary III.10.11, semifree case, odd degrees** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.11, p. 164): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients `M` over a field `k`, if `Ȟʲ(X, A; M) = 0` for all odd `j`, then
`Ȟʲ(X^T, A^T; M) = 0` for all odd `j` and `∑ rk Ȟⁱ(X^T, A^T; M) = ∑ rk Ȟⁱ(X, A; M)` in `ℕ∞`. -/
theorem fixed_odd_of_semifree
    (hX : ∀ j, Odd j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Odd j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, fixedRank M (A := A) j = ∑' j, pairRank M (A := A) j := by
  let ψ := semifreeThomIso M hfree hB hA hAc
  have hS₁ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1) (by norm_num)
  have hO : ∀ j, j % 2 = 0 → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) := fun j hj =>
    subsingleton_cohomology_orbit_of_parity M hfree hB hA hAc (n := 0)
      (fun j _ hjp => hX (j + 1) (Nat.odd_iff.2 (by omega))) j (Nat.zero_le _) hj
  have hF : ∀ j, Odd j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := hj.pos; omega⟩
    have := hO (i + 2) (by have := Nat.odd_iff.1 hj; omega)
    refine ⟨fun x y => ?_⟩
    have := injective_smithGysinMap₃ M hA hAc ψ (hX (i + 1) hj) (a₁ := (0, x)) (a₂ := (0, y))
      (Subsingleton.elim _ _)
    exact congrArg Prod.snd this
  refine ⟨hF, ?_⟩
  have E : ∀ i, pairRank M (A := A) (2 * i) +
      shiftRank (fun i => orbitUnionRank M (A := A) (2 * i + 1)) (i + 1) =
        shiftRank (fun i => orbitUnionRank M (A := A) (2 * i + 1)) i +
          fixedRank M (A := A) (2 * i) := by
    intro i
    rcases i with _ | i
    · have := hO 0 rfl
      have : Subsingleton (cohomology PUnit.{1} X A M (0 + 1)) := hX 1 odd_one
      have hinj : Function.Injective (smithGysinRestrict M (A := A) 0) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨y, rfl⟩ := ((exact_smithGysinPullback_restrict_zero M hA hAc hS₁) x).1 hx
        rw [Subsingleton.elim y 0, map_zero]
      have hsurj : Function.Surjective (smithGysinFixedConnecting M hA hAc 0) := fun y =>
        ((exact_smithGysinFixedConnecting_pullback_zero M hA hAc hS₁) y).1
          (Subsingleton.elim _ _)
      have h := rankENat_eq_add_of_shortExact hinj
        (exact_smithGysinRestrict_fixedConnecting_zero M hA hAc hS₁) hsurj
      rw [shiftRank_zero, shiftRank_succ, zero_add, mul_zero, zero_add]
      exact h.symm
    · have := hO (2 * i + 1 + 1) (by omega)
      have : Subsingleton (cohomology PUnit.{1} X A M (2 * i + 1 + 2)) :=
        hX _ (Nat.odd_iff.2 (by omega))
      have hinj : Function.Injective (smithGysinMap₂ M hA hAc ψ (2 * i + 1)) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨y, rfl⟩ := ((exact_smithGysin₁ M hA hAc ψ (2 * i + 1)) x).1 hx
        rw [Subsingleton.elim y 0, map_zero]
      have hsurj : Function.Surjective (smithGysinMap₃ M hA hAc ψ (2 * i + 1)) := fun y =>
        ((exact_smithGysin₃ M hA hAc ψ (2 * i + 1)) y).1 (Subsingleton.elim _ _)
      have h := rankENat_eq_add_of_shortExact hinj (exact_smithGysin₂ M hA hAc ψ (2 * i + 1))
        hsurj
      rw [rankENat_prod] at h
      rw [shiftRank_succ, shiftRank_succ, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring,
        show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      exact h.symm
  have T : (∃ L, ∀ i, L ≤ i → pairRank M (A := A) (2 * i) = 0) →
      ∃ L, ∀ i, L ≤ i → shiftRank (fun i => orbitUnionRank M (A := A) (2 * i + 1)) i = 0 := by
    rintro ⟨L, hL⟩
    refine ⟨L + 1, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [shiftRank_succ]
    have := subsingleton_cohomology_orbit_of_parity M hfree hB hA hAc (n := 2 * L + 1)
      (fun j hj hjp => by
        obtain ⟨i', hi'⟩ : ∃ i', j + 1 = 2 * i' := ⟨(j + 1) / 2, by omega⟩
        rw [hi']
        exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hL i' (by omega))))
      (2 * i + 1) (by omega) (by omega)
    exact rankENat_eq_zero
  have hsum := tsum_eq_tsum_of_rank_triangle (h := fun i => pairRank M (A := A) (2 * i))
    (f := fun i => fixedRank M (A := A) (2 * i))
    (v := shiftRank (fun i => orbitUnionRank M (A := A) (2 * i + 1))) rfl E T
  have hFo : ∀ i, fixedRank M (A := A) (2 * i + 1) = 0 := fun i => by
    have := hF (2 * i + 1) (odd_two_mul_add_one i)
    exact rankENat_eq_zero
  have hHo : ∀ i, pairRank M (A := A) (2 * i + 1) = 0 := fun i => by
    have := hX (2 * i + 1) (odd_two_mul_add_one i)
    exact rankENat_eq_zero
  rw [← tsum_even_add_odd (f := fixedRank M (A := A)) CompleteLattice.summable
      CompleteLattice.summable,
    ← tsum_even_add_odd (f := pairRank M (A := A)) CompleteLattice.summable
      CompleteLattice.summable]
  simp only [hFo, hHo, tsum_zero, add_zero]
  exact hsum.symm

include hfree hB hA hAc in
/-- **Corollary III.10.11, semifree case, even degrees** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.11, p. 164): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients `M` over a field `k`, if `Ȟʲ(X, A; M) = 0` for all even `j`, then
`Ȟʲ(X^T, A^T; M) = 0` for all even `j` and `∑ rk Ȟⁱ(X^T, A^T; M) = ∑ rk Ȟⁱ(X, A; M)` in `ℕ∞`. -/
theorem fixed_even_of_semifree
    (hX : ∀ j, Even j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Even j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, fixedRank M (A := A) j = ∑' j, pairRank M (A := A) j := by
  let ψ := semifreeThomIso M hfree hB hA hAc
  have hS₀ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 0) (by norm_num)
  have hS₁ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1) (by norm_num)
  have hO : ∀ j, j % 2 = 1 → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) := fun j hj =>
    subsingleton_cohomology_orbit_of_parity M hfree hB hA hAc (n := 1)
      (fun j _ hjp => hX (j + 1) (Nat.even_iff.2 (by omega))) j (by omega) hj
  have hO0 : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M 0) := by
    have := hX 0 ⟨0, rfl⟩
    exact ⟨fun x y => injective_smithGysinPullback_zero M hA hAc hS₀ (Subsingleton.elim _ _)⟩
  have hF : ∀ j, Even j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j) := by
    intro j hj
    rcases j with _ | j
    · have := hX 0 ⟨0, rfl⟩
      have := hO (0 + 1) rfl
      have hx : ∀ x : cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M 0,
          x = 0 := fun x => by
        obtain ⟨z, rfl⟩ := ((exact_smithGysinRestrict_fixedConnecting_zero M hA hAc hS₁) x).1
          (Subsingleton.elim _ _)
        rw [Subsingleton.elim z 0, map_zero]
      exact ⟨fun x y => (hx x).trans (hx y).symm⟩
    · have := hO (j + 2) (by have := Nat.even_iff.1 hj; omega)
      refine ⟨fun x y => ?_⟩
      have := injective_smithGysinMap₃ M hA hAc ψ (hX (j + 1) hj) (a₁ := (0, x)) (a₂ := (0, y))
        (Subsingleton.elim _ _)
      exact congrArg Prod.snd this
  refine ⟨hF, ?_⟩
  have E : ∀ i, pairRank M (A := A) (2 * i + 1) + orbitUnionRank M (A := A) (2 * (i + 1)) =
      orbitUnionRank M (A := A) (2 * i) + fixedRank M (A := A) (2 * i + 1) := by
    intro i
    have := hO (2 * i + 1) (by omega)
    have : Subsingleton (cohomology PUnit.{1} X A M (2 * i + 2)) :=
      hX _ (Nat.even_iff.2 (by omega))
    have hinj : Function.Injective (smithGysinMap₂ M hA hAc ψ (2 * i)) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := ((exact_smithGysin₁ M hA hAc ψ (2 * i)) x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    have hsurj : Function.Surjective (smithGysinMap₃ M hA hAc ψ (2 * i)) := fun y =>
      ((exact_smithGysin₃ M hA hAc ψ (2 * i)) y).1 (Subsingleton.elim _ _)
    have h := rankENat_eq_add_of_shortExact hinj (exact_smithGysin₂ M hA hAc ψ (2 * i)) hsurj
    rw [rankENat_prod] at h
    rw [show 2 * (i + 1) = 2 * i + 2 by ring]
    exact h.symm
  have T : (∃ L, ∀ i, L ≤ i → pairRank M (A := A) (2 * i + 1) = 0) →
      ∃ L, ∀ i, L ≤ i → orbitUnionRank M (A := A) (2 * i) = 0 := by
    rintro ⟨L, hL⟩
    refine ⟨L, fun i hi => ?_⟩
    have := subsingleton_cohomology_orbit_of_parity M hfree hB hA hAc (n := 2 * L)
      (fun j hj hjp => by
        obtain ⟨i', hi'⟩ : ∃ i', j + 1 = 2 * i' + 1 := ⟨j / 2, by omega⟩
        rw [hi']
        exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hL i' (by omega))))
      (2 * i) (by omega) (by omega)
    exact rankENat_eq_zero
  have hv0 : orbitUnionRank M (A := A) (2 * 0) = 0 := by
    rw [mul_zero]
    exact rankENat_eq_zero
  have hsum := tsum_eq_tsum_of_rank_triangle (h := fun i => pairRank M (A := A) (2 * i + 1))
    (f := fun i => fixedRank M (A := A) (2 * i + 1))
    (v := fun i => orbitUnionRank M (A := A) (2 * i)) hv0 E T
  have hFe : ∀ i, fixedRank M (A := A) (2 * i) = 0 := fun i => by
    have := hF (2 * i) (even_two_mul i)
    exact rankENat_eq_zero
  have hHe : ∀ i, pairRank M (A := A) (2 * i) = 0 := fun i => by
    have := hX (2 * i) (even_two_mul i)
    exact rankENat_eq_zero
  rw [← tsum_even_add_odd (f := fixedRank M (A := A)) CompleteLattice.summable
      CompleteLattice.summable,
    ← tsum_even_add_odd (f := pairRank M (A := A)) CompleteLattice.summable
      CompleteLattice.summable]
  simp only [hFe, hHe, tsum_zero, zero_add]
  exact hsum.symm

end Rank

end Cech

end TopComb
