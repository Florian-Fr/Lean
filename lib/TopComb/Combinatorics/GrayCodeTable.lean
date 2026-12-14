module

public import TopComb.Combinatorics.GrayCodeEnum

/-!
# The number of equiparting matrices as a convolution

For arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass
partitions via relative equivariant obstruction theory*), Section 4. By
`numEquiparting_mul_factorial`, `k! · N(j, k, d)` counts the `j`-tuples of Gray codes from `0`
whose transition counts add up to a vector with one entry `d − ℓ` and all others `d`. This count
is a coefficient of the `j`-th power of the generating function of the transition counts of the
Gray codes from `0`, which this module evaluates by a verified computation.

A transition count vector `v` is encoded as the number `∑ r, v_r B^r` (`encodeVec B v`); for
entries below `B` the encoding is injective (`encodeVec_injOn`). A finitely supported function
`ℕ → ℕ` is a list of (key, coefficient) pairs, integrated against `F` by `tableSum T F`.

* `tableSum_powT`: if `H` integrates like the keys of the elements of a finite type `C`, then the
  `j`-th convolution power `powT H j` integrates like the sums of the keys of `j`-tuples.
* `tableSum_grayHistogram`: `grayHistogram k B` integrates like the encoded transition counts of
  the Gray codes from `0`.
* `numEquiparting_mul_factorial_eq_tableSum`: for `j ≥ 1`, `j 2^k < B` and `d < B`,
  `k! · N(j, k, d) = tableSum (powT (grayHistogram k B) j) (eqIndicator k B d ℓ)`; the right side
  is evaluated by `decide +kernel` (`numEquiparting_eq_of_tableSum`).
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {j k n : ℕ}

/-! ### Finitely supported functions as lists -/

/-- `∑ (key, coefficient) ∈ T, coefficient · F key`. -/
def tableSum (T : List (ℕ × ℕ)) (F : ℕ → ℕ) : ℕ := (T.map fun p => p.2 * F p.1).sum

@[simp] theorem tableSum_nil (F : ℕ → ℕ) : tableSum [] F = 0 := rfl

@[simp] theorem tableSum_cons (p : ℕ × ℕ) (T : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (p :: T) F = p.2 * F p.1 + tableSum T F := by
  simp [tableSum]

theorem tableSum_append (A B : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (A ++ B) F = tableSum A F + tableSum B F := by
  simp [tableSum]

theorem tableSum_add (T : List (ℕ × ℕ)) (F G : ℕ → ℕ) :
    tableSum T (fun u => F u + G u) = tableSum T F + tableSum T G := by
  induction T with
  | nil => simp
  | cons p T ih => simp only [tableSum_cons, ih]; ring

theorem tableSum_mul_left (T : List (ℕ × ℕ)) (c : ℕ) (F : ℕ → ℕ) :
    tableSum T (fun u => c * F u) = c * tableSum T F := by
  induction T with
  | nil => simp
  | cons p T ih => simp only [tableSum_cons, ih]; ring

/-- Merging two lists sorted by key, adding the coefficients of equal keys (with `n` steps). -/
def mergeT : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, A, B => A ++ B
  | _ + 1, [], B => B
  | _ + 1, A, [] => A
  | n + 1, (u, a) :: A, (v, b) :: B =>
    if u < v then (u, a) :: mergeT n A ((v, b) :: B)
    else if v < u then (v, b) :: mergeT n ((u, a) :: A) B
    else (u, a + b) :: mergeT n A B

theorem tableSum_mergeT (F : ℕ → ℕ) :
    ∀ (n : ℕ) (A B : List (ℕ × ℕ)), tableSum (mergeT n A B) F = tableSum A F + tableSum B F
  | 0, A, B => tableSum_append A B F
  | _ + 1, [], B => by simp [mergeT]
  | _ + 1, _ :: _, [] => by simp [mergeT]
  | n + 1, (u, a) :: A, (v, b) :: B => by
    rw [mergeT]
    split_ifs with h1 h2
    · simp only [tableSum_cons, tableSum_mergeT F n]; ring
    · simp only [tableSum_cons, tableSum_mergeT F n]; ring
    · have : u = v := by omega
      subst this
      simp only [tableSum_cons, tableSum_mergeT F n]; ring

/-- The sum of two finitely supported functions. -/
def mergeL (A B : List (ℕ × ℕ)) : List (ℕ × ℕ) := mergeT (A.length + B.length) A B

theorem tableSum_mergeL (A B : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (mergeL A B) F = tableSum A F + tableSum B F := tableSum_mergeT F _ A B

/-- Translating the keys by `w` and multiplying the coefficients by `b`. -/
def shiftT (w b : ℕ) (T : List (ℕ × ℕ)) : List (ℕ × ℕ) := T.map fun p => (p.1 + w, b * p.2)

theorem tableSum_shiftT (w b : ℕ) (T : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (shiftT w b T) F = b * tableSum T (fun u => F (u + w)) := by
  induction T with
  | nil => simp [shiftT]
  | cons p T ih =>
    simp only [shiftT, List.map_cons, tableSum_cons] at ih ⊢
    rw [ih]; ring

/-- The convolution of `H` and `T`. -/
def mulT (H T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  H.foldr (fun q acc => mergeL (shiftT q.1 q.2 T) acc) []

theorem tableSum_mulT (H T : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (mulT H T) F = tableSum H (fun w => tableSum T (fun u => F (u + w))) := by
  induction H with
  | nil => simp [mulT]
  | cons q H ih =>
    simp only [mulT, List.foldr_cons, tableSum_mergeL, tableSum_shiftT, tableSum_cons] at ih ⊢
    rw [ih]

/-- The `n`-th convolution power of `H`. -/
def powT (H : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1)]
  | n + 1 => mulT H (powT H n)

/-- If `H` integrates like the keys of the elements of `C`, then `powT H n` integrates like the
sums of the keys of `n`-tuples of elements of `C`. -/
theorem tableSum_powT {C : Type*} [Fintype C] (key : C → ℕ) {H : List (ℕ × ℕ)}
    (hH : ∀ G, tableSum H G = ∑ c, G (key c)) :
    ∀ (n : ℕ) (F : ℕ → ℕ), tableSum (powT H n) F = ∑ t : Fin n → C, F (∑ i, key (t i))
  | 0, F => by simp [powT]
  | n + 1, F => by
    rw [powT, tableSum_mulT, hH]
    simp_rw [tableSum_powT key hH n]
    rw [← (Fin.consEquiv fun _ => C).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.consEquiv, Fin.sum_univ_succ, add_comm]

/-- A list of keys as a function with coefficients `1`, merged by halves (with `n` steps). -/
def histDC : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, l => l.map fun v => (v, 1)
  | n + 1, l =>
    if l.length ≤ 1 then l.map fun v => (v, 1)
    else mergeL (histDC n (l.take (l.length / 2))) (histDC n (l.drop (l.length / 2)))

theorem tableSum_histDC (F : ℕ → ℕ) :
    ∀ (n : ℕ) (l : List ℕ), tableSum (histDC n l) F = (l.map F).sum
  | 0, l => by
    induction l with
    | nil => simp [histDC]
    | cons a l ih => simpa [histDC] using ih
  | n + 1, l => by
    rw [histDC]
    split_ifs
    · exact tableSum_histDC F 0 l
    · rw [tableSum_mergeL, tableSum_histDC F n, tableSum_histDC F n, ← List.sum_append,
        ← List.map_append, List.take_append_drop]

/-! ### Encoding transition count vectors -/

/-- The vector `v` as the number `∑ r, v_r B^r`. -/
def encodeVec (B : ℕ) (v : Fin k → ℕ) : ℕ := (List.ofFn fun r : Fin k => v r * B ^ (r : ℕ)).sum

theorem encodeVec_eq_sum (B : ℕ) (v : Fin k → ℕ) :
    encodeVec B v = ∑ r : Fin k, v r * B ^ (r : ℕ) := by
  rw [encodeVec, List.sum_ofFn]

theorem encodeVec_sum {ι : Type*} (s : Finset ι) (B : ℕ) (v : ι → Fin k → ℕ) :
    encodeVec B (∑ i ∈ s, v i) = ∑ i ∈ s, encodeVec B (v i) := by
  simp_rw [encodeVec_eq_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem encodeVec_injOn {B : ℕ} {u v : Fin k → ℕ} (hu : ∀ r, u r < B) (hv : ∀ r, v r < B)
    (h : encodeVec B u = encodeVec B v) : u = v := by
  have key : ∀ (w : Fin k → ℕ) (hw : ∀ r, w r < B),
      encodeVec B w = (finFunctionFinEquiv (fun r => (⟨w r, hw r⟩ : Fin B)) : ℕ) := by
    intro w hw
    rw [encodeVec_eq_sum, finFunctionFinEquiv_apply]
  rw [key u hu, key v hv] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext r
  exact congrArg Fin.val (congrFun this r)

/-- The keys of the vectors with one entry `d − ℓ` and all others `d`. -/
def targetKeys (k B d ℓ : ℕ) : List ℕ :=
  List.ofFn fun r : Fin k => encodeVec B (update (fun _ => d) r (d - ℓ))

/-- The indicator function of `targetKeys k B d ℓ`. -/
def eqIndicator (k B d ℓ : ℕ) (n : ℕ) : ℕ := if (targetKeys k B d ℓ).contains n then 1 else 0

theorem eqIndicator_encodeVec {B d ℓ : ℕ} {v : Fin k → ℕ} (hv : ∀ r, v r < B) (hd : d < B) :
    eqIndicator k B d ℓ (encodeVec B v) = if IsEquipartingCount d ℓ v then 1 else 0 := by
  have ht : ∀ r r', update (fun _ : Fin k => d) r (d - ℓ) r' < B := by
    intro r r'
    by_cases h : r' = r
    · subst h; simp; omega
    · simp [h, hd]
  have hiff : (targetKeys k B d ℓ).contains (encodeVec B v) = true ↔ IsEquipartingCount d ℓ v := by
    simp only [targetKeys, List.contains_iff_mem, List.mem_ofFn]
    constructor
    · rintro ⟨r, hr⟩
      have := encodeVec_injOn (ht r) hv hr
      subst this
      exact ⟨r, by simp, fun r' h => by simp [h]⟩
    · rintro ⟨r, hr, hr'⟩
      refine ⟨r, congrArg _ (funext fun r' => ?_)⟩
      by_cases h : r' = r
      · subst h; simp [hr]
      · simp [h, hr' r' h]
  unfold eqIndicator
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-! ### The histogram of the Gray codes from `0` -/

/-- The encoded transition counts of a path. -/
def codeKey (k B : ℕ) (L : List ℕ) : ℕ := encodeVec B fun r : Fin k => pathTransitions L r

/-- The encoded transition counts of the Gray codes from `0`, with multiplicities. -/
def grayHistogram (k B : ℕ) : List (ℕ × ℕ) :=
  let l := (grayPaths k).map (codeKey k B)
  histDC l.length l

theorem tableSum_grayHistogram (k B : ℕ) (G : ℕ → ℕ) :
    tableSum (grayHistogram k B) G =
      ∑ g : GrayCodeFromZero k, G (encodeVec B fun r => transitions g.1 r) := by
  rw [grayHistogram, tableSum_histDC,
    sum_grayCodeFromZero (fun g => G (encodeVec B fun r => transitions g r)), List.map_map]
  congr 1
  refine List.map_congr_left fun L hL => ?_
  have hlen := ((mem_grayPaths_iff L).1 hL).1
  simp only [comp_apply, codeKey]
  congr 2
  funext r
  rw [transitions_codeOfPath hlen]

theorem transitions_le (s : Fin n → Fin k → ZMod 2) (r : Fin k) : transitions s r ≤ n := by
  unfold transitions
  exact (Finset.card_le_univ _).trans (by simp)

/-- `k! · N(j, k, d)` as an tableSum against the `j`-th convolution power of the histogram of the
Gray codes from `0`. -/
theorem numEquiparting_mul_factorial_eq_tableSum (hj : 0 < j) {B d : ℕ} (ℓ : ℕ)
    (hB : j * 2 ^ k < B) (hd : d < B) :
    numEquiparting j k d ℓ * k ! = tableSum (powT (grayHistogram k B) j) (eqIndicator k B d ℓ) := by
  rw [numEquiparting_mul_factorial hj, Fintype.card_subtype, Finset.card_filter,
    tableSum_powT (fun g : GrayCodeFromZero k => encodeVec B fun r => transitions g.1 r)
      (tableSum_grayHistogram k B)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hv : ∀ r, (∑ i, transitions (t i).1 r) < B := by
    intro r
    calc (∑ i, transitions (t i).1 r) ≤ ∑ _i : Fin j, 2 ^ k :=
          Finset.sum_le_sum fun i _ => transitions_le _ r
      _ = j * 2 ^ k := by simp
      _ < B := hB
  have hsum : (∑ i, encodeVec B fun r => transitions (t i).1 r) =
      encodeVec B fun r => ∑ i, transitions (t i).1 r := by
    rw [← encodeVec_sum]; congr 1; funext r; simp [Finset.sum_apply]
  rw [hsum, eqIndicator_encodeVec hv hd]

/-- Reading off `N(j, k, d)` from the value of the tableSum. -/
theorem numEquiparting_eq_of_tableSum (hj : 0 < j) {B d : ℕ} (ℓ : ℕ) (hB : j * 2 ^ k < B)
    (hd : d < B) {N : ℕ}
    (h : tableSum (powT (grayHistogram k B) j) (eqIndicator k B d ℓ) = N * k !) :
    numEquiparting j k d ℓ = N := by
  rw [← numEquiparting_mul_factorial_eq_tableSum hj ℓ hB hd] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h

end TopComb.GrayCode
