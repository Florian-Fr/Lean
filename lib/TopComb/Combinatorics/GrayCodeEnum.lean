module

public import TopComb.Combinatorics.GrayCodeCount

/-!
# Enumerating the Gray codes from the zero vector

A computable, verified enumeration of the `k`-bit Gray codes whose first column is the zero
vector (Hamiltonian paths of the graph of the `k`-cube starting at a vertex), used for the counts
of Section 4 of arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler,
*Hyperplane mass partitions via relative equivariant obstruction theory*).

Bit vectors are encoded as numbers below `2^k` (`bitsOf k n`, bit `r` of `n`; `bitsEquiv k`,
inverse to it), and flipping bit `r` is `flipBit n r`. `grayPaths k` is a depth-first search
(`extendPaths`) for the paths from `0`, each a list of `2^k` numbers.

* `mem_grayPaths_iff`: `grayPaths k` lists the paths of `2^k` vertices of the `k`-cube from `0`
  without repeated vertices (`IsCubePath`), each once (`nodup_grayPaths`).
* `grayCodeEquivPaths`: the Gray codes from `0` are in bijection with the paths of `grayPaths k`
  (`codeOfPath`, reading the bits of the numbers; `card_grayCodeFromZero`).
* `transitions_codeOfPath`: the transition counts of `codeOfPath L` are computed on the list
  (`pathTransitions`).
* `sum_grayCodeFromZero`: a sum over the Gray codes from `0` is a sum over `grayPaths k`.
-/

@[expose] public section

open Finset Function

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {k : ℕ}

/-! ### Bit vectors as numbers -/

/-- Bit vectors of length `k` as the numbers below `2^k`: `v ↦ ∑ r, v_r 2^r`. -/
def bitsEquiv (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) := finFunctionFinEquiv

/-- Bit `r` of `n`, for `r < k`. -/
def bitsOf (k n : ℕ) : Fin k → ZMod 2 := fun r => ((n / 2 ^ (r : ℕ) % 2 : ℕ) : ZMod 2)

theorem bitsEquiv_apply (v : Fin k → ZMod 2) :
    (bitsEquiv k v : ℕ) = ∑ r : Fin k, (v r).val * 2 ^ (r : ℕ) := rfl

theorem bitsOf_eq_symm {n : ℕ} (hn : n < 2 ^ k) : bitsOf k n = (bitsEquiv k).symm ⟨n, hn⟩ := by
  funext r
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := k) ⟨n, hn⟩ r
  rw [bitsOf]
  have : ((bitsEquiv k).symm ⟨n, hn⟩ r : ZMod 2) =
      (((bitsEquiv k).symm ⟨n, hn⟩ r : Fin 2).val : ZMod 2) := (ZMod.natCast_zmod_val _).symm
  rw [this]
  congr 1

theorem bitsOf_bitsEquiv (v : Fin k → ZMod 2) : bitsOf k (bitsEquiv k v) = v := by
  rw [bitsOf_eq_symm (bitsEquiv k v).2]
  simp

theorem bitsEquiv_bitsOf {n : ℕ} (hn : n < 2 ^ k) : (bitsEquiv k (bitsOf k n) : ℕ) = n := by
  rw [bitsOf_eq_symm hn]; simp

theorem bitsOf_injOn {m n : ℕ} (hm : m < 2 ^ k) (hn : n < 2 ^ k) (h : bitsOf k m = bitsOf k n) :
    m = n := by
  rw [← bitsEquiv_bitsOf hm, ← bitsEquiv_bitsOf hn, h]

theorem bitsOf_zero : bitsOf k 0 = 0 := by
  funext r; simp [bitsOf]

/-- Flip bit `r` of `n`. -/
def flipBit (n r : ℕ) : ℕ := if n / 2 ^ r % 2 = 0 then n + 2 ^ r else n - 2 ^ r

theorem bit_bitsEquiv (v : Fin k → ZMod 2) (r : Fin k) :
    (bitsEquiv k v : ℕ) / 2 ^ (r : ℕ) % 2 = (v r).val := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := k) (bitsEquiv k v) r
  change ((bitsEquiv k).symm (bitsEquiv k v) r : Fin 2).val = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

theorem bitsEquiv_add_single (v : Fin k → ZMod 2) (r : Fin k) :
    (bitsEquiv k (v + Pi.single r 1) : ℕ) = flipBit (bitsEquiv k v) r := by
  have hsplit : ∀ w : Fin k → ZMod 2, (bitsEquiv k w : ℕ) =
      (w r).val * 2 ^ (r : ℕ) + ∑ i ∈ {r}ᶜ, (w i).val * 2 ^ (i : ℕ) := fun w => by
    rw [bitsEquiv_apply, Fintype.sum_eq_add_sum_compl r]
  have hrest : ∑ i ∈ {r}ᶜ, ((v + Pi.single r 1 : Fin k → ZMod 2) i).val * 2 ^ (i : ℕ) =
      ∑ i ∈ {r}ᶜ, (v i).val * 2 ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≠ r := by simpa using hi
    simp [hi]
  rw [flipBit, bit_bitsEquiv, hsplit (v + Pi.single r 1), hsplit v, hrest]
  rcases zmod2_cases (v r) with h | h <;> simp [h]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1, one_mul, add_comm]
  · have : ((1 : ZMod 2) + 1).val = 0 := by decide
    rw [this, zero_mul, zero_add]
    have : (1 : ZMod 2).val = 1 := by decide
    rw [this, one_mul]
    omega

theorem flipBit_lt {n : ℕ} (hn : n < 2 ^ k) {r : ℕ} (hr : r < k) : flipBit n r < 2 ^ k := by
  have := bitsEquiv_add_single (bitsOf k n) ⟨r, hr⟩
  rw [bitsEquiv_bitsOf hn] at this
  rw [← this]; exact Fin.isLt _

theorem bitsOf_flipBit {n : ℕ} (hn : n < 2 ^ k) (r : Fin k) :
    bitsOf k (flipBit n r) = bitsOf k n + Pi.single r 1 := by
  have := bitsEquiv_add_single (bitsOf k n) r
  rw [bitsEquiv_bitsOf hn] at this
  rw [← this, bitsOf_bitsEquiv]

theorem hammingDist_eq_one_iff (a b : Fin k → ZMod 2) :
    hammingDist a b = 1 ↔ ∃ r, b = a + Pi.single r 1 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h
    refine ⟨r, funext fun i => ?_⟩
    have hi : i ∈ ({r} : Finset (Fin k)) ↔ a i ≠ b i := by
      rw [← hr]; simp
    by_cases hir : i = r
    · subst hir
      have hne : a i ≠ b i := hi.1 (by simp)
      simp only [Pi.add_apply, Pi.single_eq_same]
      rcases zmod2_cases (a i) with h1 | h1 <;> rcases zmod2_cases (b i) with h2 | h2 <;>
        simp_all
      rfl
    · have : ¬ a i ≠ b i := fun h' => hir (by simpa using hi.2 h')
      simp only [ne_eq, not_not] at this
      simp [hir, this]
  · rintro ⟨r, rfl⟩
    unfold hammingDist
    rw [Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext i
    by_cases hir : i = r
    · subst hir; simp
    · simp [hir]

/-! ### Depth-first search -/

/-- All extensions of `p` by `n` steps, each step appending an element of `next` of the current
list. -/
def extendPaths {α : Type*} (next : List α → List α) : ℕ → List α → List (List α)
  | 0, p => [p]
  | n + 1, p => (next p).flatMap fun a => extendPaths next n (p ++ [a])

/-- `s` is a valid sequence of steps from `p`. -/
def GoodExt {α : Type*} (next : List α → List α) : List α → List α → Prop
  | [], _ => True
  | a :: s, p => a ∈ next p ∧ GoodExt next s (p ++ [a])

theorem mem_extendPaths {α : Type*} (next : List α → List α) :
    ∀ (n : ℕ) (p q : List α),
      q ∈ extendPaths next n p ↔ ∃ s, s.length = n ∧ GoodExt next s p ∧ q = p ++ s
  | 0, p, q => by
    simp only [extendPaths, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, trivial, by simp⟩
    · rintro ⟨s, hs, -, rfl⟩
      rw [List.length_eq_zero_iff] at hs; simp [hs]
  | n + 1, p, q => by
    simp only [extendPaths, List.mem_flatMap, mem_extendPaths next n]
    constructor
    · rintro ⟨a, ha, s, hs, hg, rfl⟩
      exact ⟨a :: s, by simp [hs], ⟨ha, hg⟩, by simp⟩
    · rintro ⟨s, hs, hg, rfl⟩
      match s, hs, hg with
      | a :: s, hs, ⟨ha, hg⟩ => exact ⟨a, ha, s, by simpa using hs, hg, by simp⟩

theorem length_of_mem_extendPaths {α : Type*} {next : List α → List α} {n : ℕ} {p q : List α}
    (h : q ∈ extendPaths next n p) : q.length = p.length + n := by
  obtain ⟨s, hs, -, rfl⟩ := (mem_extendPaths next n p q).1 h
  simp [hs]

theorem nodup_extendPaths {α : Type*} {next : List α → List α} (hnext : ∀ p, (next p).Nodup) :
    ∀ (n : ℕ) (p : List α), (extendPaths next n p).Nodup
  | 0, p => by simp [extendPaths]
  | n + 1, p => by
    rw [extendPaths, List.nodup_flatMap]
    refine ⟨fun a _ => nodup_extendPaths hnext n _, ?_⟩
    refine (hnext p).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro q hqa hqb
    obtain ⟨s, hs, -, rfl⟩ := (mem_extendPaths next n _ q).1 hqa
    obtain ⟨s', hs', -, hq⟩ := (mem_extendPaths next n _ _).1 hqb
    have := List.append_inj' hq (by rw [hs, hs'])
    have h2 := (List.append_inj' this.1 rfl).2
    simp only [List.cons.injEq, and_true] at h2
    exact hab h2

/-! ### Paths in the `k`-cube from `0` -/

/-- The numbers that can extend the path `p`: flips of its last entry not yet visited. -/
def nextVerts (k : ℕ) (p : List ℕ) : List ℕ :=
  match p.getLast? with
  | none => []
  | some v => ((List.range k).map (flipBit v)).filter fun w => !p.contains w

/-- The Hamiltonian paths of the `k`-cube from `0`, as lists of `2^k` numbers below `2^k`. -/
def grayPaths (k : ℕ) : List (List ℕ) := extendPaths (nextVerts k) (2 ^ k - 1) [0]

/-- A path in the `k`-cube from `0` without repeated vertices. -/
def IsCubePath (k : ℕ) (L : List ℕ) : Prop :=
  L.head? = some 0 ∧ L.Nodup ∧ ∀ i (h : i + 1 < L.length), ∃ r < k, L[i + 1] = flipBit L[i] r

theorem IsCubePath.lt {L : List ℕ} (hL : IsCubePath k L) : ∀ x ∈ L, x < 2 ^ k := by
  suffices ∀ i (h : i < L.length), L[i] < 2 ^ k by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact this i hi
  intro i
  induction i with
  | zero =>
    intro h
    have := hL.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at this
    simp only [Option.some.injEq] at this
    rw [this]; exact Nat.two_pow_pos k
  | succ i ih =>
    intro h
    obtain ⟨r, hr, he⟩ := hL.2.2 i h
    rw [he]; exact flipBit_lt (ih (by omega)) hr

theorem flipBit_injective (v : ℕ) {r s : ℕ} (h : flipBit v r = flipBit v s) : r = s := by
  have hv : v < 2 ^ (v + r + s + 1) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := congrArg (bitsOf (v + r + s + 1)) h
  rw [bitsOf_flipBit hv ⟨r, by omega⟩, bitsOf_flipBit hv ⟨s, by omega⟩] at this
  have := congrFun (add_left_cancel this) ⟨r, by omega⟩
  by_contra hne
  have hne' : (⟨r, by omega⟩ : Fin (v + r + s + 1)) ≠ ⟨s, by omega⟩ :=
    fun h => hne (congrArg Fin.val h)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at this
  exact one_ne_zero this

theorem nodup_nextVerts (k : ℕ) (p : List ℕ) : (nextVerts k p).Nodup := by
  unfold nextVerts
  split
  · simp
  · exact ((List.nodup_range).map_on fun r _ s _ h => flipBit_injective _ h).filter _

theorem nodup_grayPaths (k : ℕ) : (grayPaths k).Nodup :=
  nodup_extendPaths (nodup_nextVerts k) _ _

theorem IsCubePath.ne_nil {L : List ℕ} (hL : IsCubePath k L) : L ≠ [] := by
  rintro rfl; simp [IsCubePath] at hL

theorem isCubePath_singleton_zero (k : ℕ) : IsCubePath k [0] :=
  ⟨rfl, List.nodup_singleton 0, fun i h => by simp at h⟩

theorem IsCubePath.of_append {L M : List ℕ} (h : IsCubePath k (L ++ M)) (hL : L ≠ []) :
    IsCubePath k L := by
  obtain ⟨h0, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.sublist_append_left L M), fun i hi => ?_⟩
  · rw [List.head?_append, Option.or_eq_left_of_isSome] at h0
    · exact h0
    · rw [Option.isSome_iff_ne_none, ne_eq, List.head?_eq_none_iff]; exact hL
  · obtain ⟨r, hr, he⟩ := hadj i (by simp; omega)
    refine ⟨r, hr, ?_⟩
    rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at he

theorem mem_nextVerts_iff {p : List ℕ} (hp : IsCubePath k p) (a : ℕ) :
    a ∈ nextVerts k p ↔ IsCubePath k (p ++ [a]) := by
  obtain ⟨h0, hnd, hadj⟩ := hp
  have hne : p ≠ [] := by rintro rfl; simp at h0
  have hlast : p.getLast? = some (p.getLast hne) := List.getLast?_eq_some_getLast hne
  have hlast' : p.getLast hne = p[p.length - 1]'(by
      have := List.length_pos_iff.2 hne; omega) := List.getLast_eq_getElem hne
  unfold nextVerts
  rw [hlast]
  simp only [List.mem_filter, List.mem_map, List.mem_range, List.contains_eq_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hnot⟩
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [List.head?_append, h0]; rfl
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => hnot ?_⟩
      rw [List.mem_singleton] at hy
      rw [← hy, ← hxy]; exact hx
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i + 1 < p.length
      · obtain ⟨s, hs, he⟩ := hadj i hi'
        exact ⟨s, hs, by
          rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]⟩
      · have hi2 : i + 1 = p.length := by omega
        refine ⟨r, hr, ?_⟩
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp only [hi2, Nat.sub_self, List.getElem_singleton]
        rw [hlast']
        congr 2
        omega
  · rintro ⟨-, hnd', hadj'⟩
    rw [List.nodup_append] at hnd'
    refine ⟨?_, fun hmem => by simpa using hnd'.2.2 _ hmem _ (List.mem_singleton_self a)⟩
    have hpos := List.length_pos_iff.2 hne
    obtain ⟨r, hr, he⟩ := hadj' (p.length - 1) (by simp; omega)
    refine ⟨r, hr, ?_⟩
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at he
    simp only [show p.length - 1 + 1 - p.length = 0 by omega, List.getElem_singleton] at he
    rw [he, hlast']

theorem goodExt_nextVerts_iff : ∀ (s : List ℕ) {p : List ℕ}, IsCubePath k p →
    (GoodExt (nextVerts k) s p ↔ IsCubePath k (p ++ s))
  | [], p, hp => by simp [GoodExt, hp]
  | a :: s, p, hp => by
    simp only [GoodExt]
    constructor
    · rintro ⟨ha, hs⟩
      have := (goodExt_nextVerts_iff s ((mem_nextVerts_iff hp a).1 ha)).1 hs
      simpa using this
    · intro h
      have hpa : IsCubePath k (p ++ [a]) :=
        IsCubePath.of_append (L := p ++ [a]) (M := s) (by simpa using h) (by simp)
      exact ⟨(mem_nextVerts_iff hp a).2 hpa,
        (goodExt_nextVerts_iff s hpa).2 (by simpa using h)⟩

theorem mem_grayPaths_iff (L : List ℕ) :
    L ∈ grayPaths k ↔ L.length = 2 ^ k ∧ IsCubePath k L := by
  rw [grayPaths, mem_extendPaths]
  have h1 := Nat.two_pow_pos k
  constructor
  · rintro ⟨s, hs, hg, rfl⟩
    exact ⟨by simp [hs]; omega,
      (goodExt_nextVerts_iff s (isCubePath_singleton_zero k)).1 hg⟩
  · rintro ⟨hlen, hL⟩
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hL.ne_nil
    have ha : a = 0 := by simpa using hL.1
    subst ha
    refine ⟨s, by simp at hlen; omega, ?_, rfl⟩
    exact (goodExt_nextVerts_iff s (isCubePath_singleton_zero k)).2 hL

/-! ### Paths and codes -/

/-- The binary matrix whose column `i` is the bit vector of the `i`-th entry of `L`. -/
def codeOfPath (k : ℕ) (L : List ℕ) : Fin (2 ^ k) → Fin k → ZMod 2 :=
  fun i => bitsOf k (L.getD i 0)

theorem isGrayCode_codeOfPath {L : List ℕ} (hlen : L.length = 2 ^ k) (hL : IsCubePath k L) :
    IsGrayCode (codeOfPath k L) ∧ codeOfPath k L ⟨0, Nat.two_pow_pos k⟩ = 0 := by
  have hlt := hL.lt
  have hpos := Nat.two_pow_pos k
  have hget : ∀ i (h : i < L.length), L.getD i 0 = L[i] := fun i h => by
    rw [List.getD_eq_getElem _ _ h]
  refine ⟨⟨?_, fun i h => ?_⟩, ?_⟩
  · have hinj : Injective (codeOfPath k L) := by
      intro i i' hii
      simp only [codeOfPath] at hii
      rw [hget i (by rw [hlen]; exact i.2), hget i' (by rw [hlen]; exact i'.2)] at hii
      have := bitsOf_injOn (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _)) hii
      exact Fin.ext ((hL.2.1.getElem_inj_iff).1 this)
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  · obtain ⟨r, hr, he⟩ := hL.2.2 i (by omega)
    rw [hammingDist_eq_one_iff]
    refine ⟨⟨r, hr⟩, ?_⟩
    simp only [codeOfPath]
    rw [hget _ (by omega), hget _ (by omega), he,
      bitsOf_flipBit (hlt _ (List.getElem_mem _)) ⟨r, hr⟩]
  · have h0 := hL.1
    show bitsOf k (L.getD 0 0) = 0
    rw [hget 0 (by rw [hlen]; exact Nat.two_pow_pos k)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h0
    simp only [Option.some.injEq] at h0
    rw [h0, bitsOf_zero]

/-- The list of the numbers encoding the columns of `g`. -/
def pathOfCode (g : Fin (2 ^ k) → Fin k → ZMod 2) : List ℕ :=
  List.ofFn fun i => (bitsEquiv k (g i) : ℕ)

theorem codeOfPath_pathOfCode (g : Fin (2 ^ k) → Fin k → ZMod 2) :
    codeOfPath k (pathOfCode g) = g := by
  funext i
  simp [codeOfPath, pathOfCode, List.getD_eq_getElem?_getD, bitsOf_bitsEquiv]

theorem bitsEquiv_zero : bitsEquiv k 0 = ⟨0, Nat.two_pow_pos k⟩ := by
  ext; simp [bitsEquiv_apply]

theorem isCubePath_pathOfCode {g : Fin (2 ^ k) → Fin k → ZMod 2} (hg : IsGrayCode g)
    (h0 : g ⟨0, Nat.two_pow_pos k⟩ = 0) : IsCubePath k (pathOfCode g) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [List.head?_eq_getElem?, pathOfCode, List.getElem?_ofFn, dite_eq_left (Nat.two_pow_pos k),
      h0, bitsEquiv_zero]
  · rw [pathOfCode, List.nodup_ofFn]
    exact fun i i' h => hg.1.1 ((bitsEquiv k).injective (Fin.ext h))
  · simp only [pathOfCode, List.length_ofFn] at hi
    obtain ⟨r, hr⟩ := (hammingDist_eq_one_iff _ _).1 (hg.2 ⟨i, by omega⟩ hi)
    refine ⟨r, r.2, ?_⟩
    simp only [pathOfCode, List.getElem_ofFn]
    rw [hr, bitsEquiv_add_single]

theorem eq_of_codeOfPath_eq {L L' : List ℕ} (hlen : L.length = 2 ^ k) (hlen' : L'.length = 2 ^ k)
    (hL : IsCubePath k L) (hL' : IsCubePath k L') (h : codeOfPath k L = codeOfPath k L') :
    L = L' := by
  refine List.ext_getElem (by rw [hlen, hlen']) fun i hi hi' => ?_
  have := congrFun h ⟨i, by omega⟩
  simp only [codeOfPath, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
  exact bitsOf_injOn (hL.lt _ (List.getElem_mem _)) (hL'.lt _ (List.getElem_mem _)) this

/-- The Gray codes from `0` are the codes of the paths of `grayPaths k`. -/
def grayCodeEquivPaths (k : ℕ) : GrayCodeFromZero k ≃ (grayPaths k).toFinset where
  toFun g := ⟨pathOfCode g.1, by
    rw [List.mem_toFinset, mem_grayPaths_iff]
    exact ⟨by simp [pathOfCode], isCubePath_pathOfCode g.2.1 g.2.2⟩⟩
  invFun L := ⟨codeOfPath k L.1, by
    have := (mem_grayPaths_iff L.1).1 (List.mem_toFinset.1 L.2)
    exact isGrayCode_codeOfPath this.1 this.2⟩
  left_inv g := Subtype.ext (codeOfPath_pathOfCode g.1)
  right_inv L := by
    have h := (mem_grayPaths_iff L.1).1 (List.mem_toFinset.1 L.2)
    apply Subtype.ext
    apply eq_of_codeOfPath_eq _ h.1 _ h.2
    · exact codeOfPath_pathOfCode _
    · simp [pathOfCode]
    · exact isCubePath_pathOfCode (isGrayCode_codeOfPath h.1 h.2).1
        (isGrayCode_codeOfPath h.1 h.2).2

/-- A sum over the Gray codes from `0` is a sum over `grayPaths k`. -/
theorem sum_grayCodeFromZero {M : Type*} [AddCommMonoid M]
    (F : (Fin (2 ^ k) → Fin k → ZMod 2) → M) :
    ∑ g : GrayCodeFromZero k, F g.1 = ((grayPaths k).map fun L => F (codeOfPath k L)).sum := by
  rw [← List.sum_toFinset _ (nodup_grayPaths k), ← Finset.sum_coe_sort (grayPaths k).toFinset]
  exact Fintype.sum_equiv (grayCodeEquivPaths k) (fun g => F g.1)
    (fun L => F (codeOfPath k L.1)) fun g => by
      simp only [grayCodeEquivPaths, Equiv.coe_fn_mk, codeOfPath_pathOfCode]

theorem card_grayCodeFromZero (k : ℕ) :
    Fintype.card (GrayCodeFromZero k) = (grayPaths k).length := by
  rw [Fintype.card_congr (grayCodeEquivPaths k), Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_grayPaths k)]

/-! ### Transition counts on lists -/

/-- The number of consecutive pairs `(a, b)` of `L` with `f a ≠ f b`. -/
def chainChanges (f : ℕ → ℕ) : List ℕ → ℕ
  | a :: b :: L => (if f a = f b then 0 else 1) + chainChanges f (b :: L)
  | _ => 0

theorem card_changes_eq_chainChanges (f : ℕ → ℕ) :
    ∀ (L : List ℕ) (N : ℕ), L.length = N →
      #{i : Fin N | ∃ _ : i.1 + 1 < N, f (L.getD i 0) ≠ f (L.getD (i.1 + 1) 0)} =
        chainChanges f L
  | [], N, h => by subst h; simp [chainChanges]
  | a :: L, N, h => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨L.length, by simp at h; omega⟩
    have hM : L.length = M := by simp at h; omega
    have ih := card_changes_eq_chainChanges f L M hM
    rw [Finset.card_filter] at ih ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, List.getD_cons_succ,
      List.getD_cons_zero, Nat.add_lt_add_iff_right]
    cases L with
    | nil =>
      simp only [List.length_nil] at hM; subst hM; simp [chainChanges]
    | cons b L =>
      rw [chainChanges, ← ih]
      simp only [List.getD_cons_zero]
      congr 1
      have : 0 < M := by simp at hM; omega
      by_cases hab : f a = f b <;> simp [hab, this]

/-- The transition count of row `r` along a list of numbers: the number of consecutive entries
whose bits `r` differ. -/
def pathTransitions (L : List ℕ) (r : ℕ) : ℕ := chainChanges (fun n => n / 2 ^ r % 2) L

theorem transitions_codeOfPath {L : List ℕ} (hlen : L.length = 2 ^ k) (r : Fin k) :
    transitions (codeOfPath k L) r = pathTransitions L r := by
  rw [pathTransitions, ← card_changes_eq_chainChanges _ L _ hlen, transitions]
  congr 1
  refine Finset.filter_congr fun i _ => exists_congr fun _ => not_congr ?_
  simp only [codeOfPath, bitsOf]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod]

end TopComb.GrayCode
