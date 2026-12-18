module

public import TopComb.Smith.HomologyRank
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Floyd's descending induction and Euler characteristics of exact triangles

The algebra behind Bredon, *Introduction to Compact Transformation Groups*, Section III.4
(pp. 126–129), for abstract graded data, so that one statement serves homology and cohomology,
simplicial and Čech theories.

* **Floyd's descending induction** (`TopComb.floyd_engine`, the proof of Theorem III.4.1,
  inequalities (4.2)): if `a i m + b m ≤ a (p − i) (m + 1) + c m` for `1 ≤ i ≤ p − 1` and all `m`
  (in `ℕ∞`), and `a i m = 0` for large `m`, then `a i n + ∑_{j ≥ n} b j ≤ ∑_{j ≥ n} c j`. No
  cancellation in `ℕ∞` is needed. The homology Smith sequence (3.3) gives the step with
  `a i m = rk H^{τ^i}_m`, `b m = rk H_m(K^G, L^G)`, `c m = rk H_m(K, L)`; the cohomology Smith
  sequence (3.9) gives it with the cohomology groups in the same places.
* **Euler characteristics of exact triangles** (p. 128): for an exact triangle
  `A → B → C → A` of graded vector spaces of finite dimension, vanishing in large degrees, with
  the third map of degree `+1` (`TopComb.gradedEulerChar_of_exact_up`) or `−1`
  (`TopComb.gradedEulerChar_of_exact_down`) and the others of degree `0`, `χ(B) = χ(A) + χ(C)`.
* **The algebra of Theorem III.4.3** (`TopComb.floyd_euler_algebra`): the identities (1), (2),
  (3) of p. 128 and `χ(σ) = χ(K*, L* ∪ K^G)` give `χ(K, L) + (p − 1) χ(K^G, L^G) = p χ(K*, L*)`.
-/

noncomputable section

open Finset

namespace TopComb

universe v w

section Floyd

/-- A sum over `j ≥ n` in `ℕ∞` is the supremum of the sums over `n ≤ j < M`. -/
theorem tsum_Ici_eq_iSup_sum_Ico (f : ℕ → ℕ∞) (n : ℕ) :
    ∑' j : Set.Ici n, f j = ⨆ M : ℕ, ∑ j ∈ Finset.Ico n M, f j := by
  let s : ℕ → Finset (Set.Ici n) := fun M =>
    (Finset.Ico n M).attach.map ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).1⟩, fun x y h =>
      Subtype.ext (Subtype.mk.inj h)⟩
  have hs : ∀ M, ∑ j ∈ s M, f j = ∑ j ∈ Finset.Ico n M, f j := fun M => by
    rw [Finset.sum_map]
    exact Finset.sum_attach (Finset.Ico n M) f
  rw [tsum_eq_iSup_sum' s fun t => ⟨t.sup (fun x => x.1) + 1, fun x hx => ?_⟩]
  · exact iSup_congr hs
  · refine Finset.mem_map.mpr ⟨⟨x.1, Finset.mem_Ico.mpr ⟨x.2, ?_⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun x : Set.Ici n => x.1) hx)

variable {p : ℕ} {a : ℕ → ℕ → ℕ∞} {b c : ℕ → ℕ∞}

/-- **Floyd's descending induction, finite form** (Bredon, (4.2)): if
`a i m + b m ≤ a (p − i) (m + 1) + c m` for `1 ≤ i ≤ p − 1` and `a i j = 0` for `j ≥ M`, then
`a i m + ∑_{m ≤ j < M} b j ≤ ∑_{m ≤ j < M} c j` for every `m`. -/
theorem floyd_engine_sum_Ico
    (step : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ m, a i m + b m ≤ a (p - i) (m + 1) + c m) {M : ℕ}
    (van : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, M ≤ j → a i j = 0) (m : ℕ) :
    ∀ i, 1 ≤ i → i ≤ p - 1 →
      a i m + ∑ j ∈ Finset.Ico m M, b j ≤ ∑ j ∈ Finset.Ico m M, c j := by
  induction h : M - m generalizing m with
  | zero =>
    intro i hi hip
    have hm : M ≤ m := by omega
    rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty, Finset.sum_empty, add_zero,
      van i hi hip m hm]
  | succ k ih =>
    intro i hi hip
    have hm : m < M := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hm, Finset.sum_eq_sum_Ico_succ_bot hm]
    have h1 := step i hi hip m
    have h2 := ih (m + 1) (by omega) (p - i) (by omega) (by omega)
    calc a i m + (b m + ∑ j ∈ Finset.Ico (m + 1) M, b j)
        = (a i m + b m) + ∑ j ∈ Finset.Ico (m + 1) M, b j := by rw [add_assoc]
      _ ≤ (a (p - i) (m + 1) + c m) + ∑ j ∈ Finset.Ico (m + 1) M, b j := by gcongr
      _ = c m + (a (p - i) (m + 1) + ∑ j ∈ Finset.Ico (m + 1) M, b j) := by
          rw [add_comm (a (p - i) (m + 1)), add_assoc]
      _ ≤ c m + ∑ j ∈ Finset.Ico (m + 1) M, c j := by gcongr

/-- **Floyd's descending induction** (Bredon, proof of Theorem III.4.1, p. 127): if
`a i m + b m ≤ a (p − i) (m + 1) + c m` in `ℕ∞` for `1 ≤ i ≤ p − 1` and all `m`, and the `a i`
vanish in large degrees, then `a i n + ∑_{j ≥ n} b j ≤ ∑_{j ≥ n} c j` for `1 ≤ i ≤ p − 1`. -/
theorem floyd_engine
    (step : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ m, a i m + b m ≤ a (p - i) (m + 1) + c m)
    (van : ∃ N, ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, N ≤ j → a i j = 0) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (n : ℕ) :
    a i n + ∑' j : Set.Ici n, b j ≤ ∑' j : Set.Ici n, c j := by
  obtain ⟨N, hN⟩ := van
  rw [tsum_Ici_eq_iSup_sum_Ico, tsum_Ici_eq_iSup_sum_Ico, ENat.add_iSup]
  refine iSup_le fun M => le_iSup_of_le (max M N) ?_
  calc a i n + ∑ j ∈ Finset.Ico n M, b j ≤ a i n + ∑ j ∈ Finset.Ico n (max M N), b j := by
        gcongr
        exact le_max_left M N
    _ ≤ ∑ j ∈ Finset.Ico n (max M N), c j :=
        floyd_engine_sum_Ico step (fun i hi hip j hj => hN i hi hip j (le_of_max_le_right hj))
          n i hi hip

/-- The first term is bounded by the sum of the `c j`, `j ≥ n`. -/
theorem floyd_engine_le
    (step : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ m, a i m + b m ≤ a (p - i) (m + 1) + c m)
    (van : ∃ N, ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, N ≤ j → a i j = 0) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (n : ℕ) :
    a i n ≤ ∑' j : Set.Ici n, c j :=
  le_trans le_self_add (floyd_engine step van hi hip n)

/-- **Finiteness** (Bredon, p. 127): if `∑_{j ≥ n} c j < ∞`, then `a i n < ∞` and
`∑_{j ≥ n} b j < ∞`. -/
theorem floyd_engine_lt_top
    (step : ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ m, a i m + b m ≤ a (p - i) (m + 1) + c m)
    (van : ∃ N, ∀ i, 1 ≤ i → i ≤ p - 1 → ∀ j, N ≤ j → a i j = 0) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) {n : ℕ} (hc : ∑' j : Set.Ici n, c j < ⊤) :
    a i n < ⊤ ∧ ∑' j : Set.Ici n, b j < ⊤ := by
  have h := lt_of_le_of_lt (floyd_engine step van hi hip n) hc
  exact ENat.add_lt_top.mp h

end Floyd

section Euler

variable (k : Type v) [Field k]

/-- **The Euler characteristic** `∑ (−1)^j dim V_j` of a graded vector space (a `finsum`;
meaningful when the `V_j` are finite-dimensional and vanish in large degrees). -/
def gradedEulerChar (V : ℕ → Type w) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] : ℤ :=
  ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank k (V j) : ℤ)

/-- The Euler characteristic of the homology of a chain complex is the Euler characteristic of
the graded homology. -/
theorem homologyEulerChar_eq_gradedEulerChar (X : ChainComplex (ModuleCat.{w} k) ℕ) :
    homologyEulerChar X = gradedEulerChar k (fun j => X.homology j) :=
  rfl

variable {k}

/-- The Euler characteristic as a finite sum, when `V_j = 0` for `j ≥ N`. -/
theorem gradedEulerChar_eq_sum {V : ℕ → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (N : ℕ) (hN : ∀ j, N ≤ j → Subsingleton (V j)) :
    gradedEulerChar k V = ∑ j ∈ Finset.range N, (-1) ^ j * (Module.finrank k (V j) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have := hN j (not_lt.mp h)
  exact hj (by simp only [Module.finrank_zero_of_subsingleton]; simp)

/-- **The alternating sums of a triangle of ranks**: if `a n = x n + y n`, `b n = y n + z n`,
`c n = z n + x (n + 1)`, and `x 0 = x N = 0`, then
`∑_{n < N} (−1)^n b n = ∑_{n < N} (−1)^n a n + ∑_{n < N} (−1)^n c n`. -/
theorem sum_alternating_eq_of_triangle {a b c x y z : ℕ → ℤ} (ha : ∀ n, a n = x n + y n)
    (hb : ∀ n, b n = y n + z n) (hc : ∀ n, c n = z n + x (n + 1)) (hx0 : x 0 = 0) (N : ℕ)
    (hxN : x N = 0) :
    ∑ n ∈ Finset.range N, (-1) ^ n * b n =
      ∑ n ∈ Finset.range N, (-1) ^ n * a n + ∑ n ∈ Finset.range N, (-1) ^ n * c n := by
  have htel : ∀ M, ∑ n ∈ Finset.range M, (-1) ^ n * (a n + c n - b n) =
      x 0 - (-1) ^ M * x M := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ha, hb, hc, pow_succ]
      ring
  have h := htel N
  rw [hx0, hxN, mul_zero, sub_zero] at h
  have h' : ∑ n ∈ Finset.range N, (-1) ^ n * a n + ∑ n ∈ Finset.range N, (-1) ^ n * c n -
      ∑ n ∈ Finset.range N, (-1) ^ n * b n = 0 := by
    rw [← h, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  linarith

variable {A B C : ℕ → Type w} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)] [∀ n, AddCommGroup (C n)]
  [∀ n, Module k (C n)] [∀ n, FiniteDimensional k (A n)] [∀ n, FiniteDimensional k (B n)]
  [∀ n, FiniteDimensional k (C n)]

/-- `dim V = rk(range f) + rk(range g)` at the middle of an exact sequence `U → V → W`. -/
theorem finrank_eq_of_exact {U V W : Type w} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V] {f : U →ₗ[k] V}
    {g : V →ₗ[k] W} (h : Function.Exact f g) :
    (Module.finrank k V : ℤ) = Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [h.linearMap_ker_eq] at h1
  omega

/-- **Euler characteristics of an exact triangle, cohomological degree** (Bredon, p. 128): for
an exact triangle `A^n → B^n → C^n → A^{n+1}` of finite-dimensional graded vector spaces,
starting with `0 → A^0` and vanishing in degrees `≥ N`, `χ(B) = χ(A) + χ(C)`. -/
theorem gradedEulerChar_of_exact_up (f : ∀ n, A n →ₗ[k] B n) (g : ∀ n, B n →ₗ[k] C n)
    (d : ∀ n, C n →ₗ[k] A (n + 1)) (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgd : ∀ n, Function.Exact (g n) (d n)) (hdf : ∀ n, Function.Exact (d n) (f (n + 1)))
    (hf0 : Function.Injective (f 0)) (N : ℕ) (hA : ∀ n, N ≤ n → Subsingleton (A n))
    (hB : ∀ n, N ≤ n → Subsingleton (B n)) (hC : ∀ n, N ≤ n → Subsingleton (C n)) :
    gradedEulerChar k B = gradedEulerChar k A + gradedEulerChar k C := by
  rw [gradedEulerChar_eq_sum N hA, gradedEulerChar_eq_sum N hB, gradedEulerChar_eq_sum N hC]
  let x : ℕ → ℤ := fun
    | 0 => 0
    | n + 1 => Module.finrank k (LinearMap.range (d n))
  refine sum_alternating_eq_of_triangle (x := x)
    (y := fun n => Module.finrank k (LinearMap.range (f n)))
    (z := fun n => Module.finrank k (LinearMap.range (g n))) (fun n => ?_)
    (fun n => finrank_eq_of_exact (hfg n)) (fun n => finrank_eq_of_exact (hgd n)) rfl N ?_
  · cases n with
    | zero =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (f 0)
      rw [LinearMap.ker_eq_bot.mpr hf0, finrank_bot] at h1
      simp only [x]
      omega
    | succ n => exact (finrank_eq_of_exact (hdf n)).trans (by rfl)
  · cases N with
    | zero => rfl
    | succ N =>
      have := hA (N + 1) le_rfl
      simp only [x, Nat.cast_eq_zero]
      exact Module.finrank_zero_of_subsingleton

/-- **Euler characteristics of an exact triangle, homological degree** (Bredon, p. 128): for an
exact triangle `A_n → B_n → C_n → A_{n−1}` of finite-dimensional graded vector spaces, ending
with `C_0 → 0` and vanishing in degrees `≥ N`, `χ(B) = χ(A) + χ(C)`. -/
theorem gradedEulerChar_of_exact_down (f : ∀ n, A n →ₗ[k] B n) (g : ∀ n, B n →ₗ[k] C n)
    (d : ∀ n, C (n + 1) →ₗ[k] A n) (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgd : ∀ n, Function.Exact (g (n + 1)) (d n)) (hdf : ∀ n, Function.Exact (d n) (f n))
    (hg0 : Function.Surjective (g 0)) (N : ℕ) (hA : ∀ n, N ≤ n → Subsingleton (A n))
    (hB : ∀ n, N ≤ n → Subsingleton (B n)) (hC : ∀ n, N ≤ n → Subsingleton (C n)) :
    gradedEulerChar k B = gradedEulerChar k A + gradedEulerChar k C := by
  rw [gradedEulerChar_eq_sum N hA, gradedEulerChar_eq_sum N hB, gradedEulerChar_eq_sum N hC,
    add_comm]
  let x : ℕ → ℤ := fun
    | 0 => 0
    | n + 1 => Module.finrank k (LinearMap.range (d n))
  refine sum_alternating_eq_of_triangle (x := x)
    (y := fun n => Module.finrank k (LinearMap.range (g n)))
    (z := fun n => Module.finrank k (LinearMap.range (f n))) (fun n => ?_)
    (fun n => (finrank_eq_of_exact (hfg n)).trans (add_comm _ _))
    (fun n => (finrank_eq_of_exact (hdf n)).trans (add_comm _ _)) rfl N ?_
  · cases n with
    | zero =>
      show (Module.finrank k (C 0) : ℤ) = 0 + Module.finrank k (LinearMap.range (g 0))
      rw [LinearMap.range_eq_top.mpr hg0, finrank_top, zero_add]
    | succ n => exact (finrank_eq_of_exact (hgd n)).trans (add_comm _ _)
  · cases N with
    | zero => rfl
    | succ N =>
      have := hC (N + 1) le_rfl
      simp only [x, Nat.cast_eq_zero]
      refine Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr ?_)
      exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]

end Euler

section FloydEuler

/-- **The algebra of Theorem III.4.3** (Bredon, pp. 128–129): write `e j = χ(τ^j)` for
`1 ≤ j ≤ p − 1` (so that `e (p − 1) = χ(σ)`), `χK = χ(K, L)`, `χF = χ(K^G, L^G)`,
`χQ = χ(K*, L*)` and `χS = χ(K*, L* ∪ K^G)`. The triangle of the triple gives (1)
`χQ = χS + χF`, the Smith sequence for `σ` gives (2) `χK = e (p − 1) + e 1 + χF`, the
sequences (3.8) give (3) `e j = e (j + 1) + e (p − 1)` for `1 ≤ j < p − 1`, and (3.4) gives
`e (p − 1) = χS`. Then `χK + (p − 1) χF = p χQ`. -/
theorem floyd_euler_algebra {p : ℕ} (hp : 2 ≤ p) {χK χF χQ χS : ℤ} {e : ℕ → ℤ}
    (h1 : χQ = χS + χF) (h2 : χK = e (p - 1) + e 1 + χF)
    (h3 : ∀ j, 1 ≤ j → j < p - 1 → e j = e (j + 1) + e (p - 1)) (h4 : e (p - 1) = χS) :
    χK + ((p : ℤ) - 1) * χF = p * χQ := by
  have he : ∀ d j, 1 ≤ j → j + d = p - 1 → e j = ((d : ℤ) + 1) * e (p - 1) := by
    intro d
    induction d with
    | zero => intro j _ hj; rw [add_zero] at hj; subst hj; ring
    | succ d ih =>
      intro j hj hjd
      rw [h3 j hj (by omega), ih (j + 1) (by omega) (by omega)]
      push_cast; ring
  have he1 := he (p - 2) 1 le_rfl (by omega)
  have hcast : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by push_cast [Nat.cast_sub hp]; ring
  rw [hcast] at he1
  rw [h2, he1, h1, ← h4]
  ring

end FloydEuler

end TopComb
