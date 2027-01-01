module

public import TopComb.LogPath.Resolution

/-!
# Sparse supports and work counts

For Theorem 8 of arXiv:2512.08652v2, the cost of a sparse matrix product
counts the outer column traversal and all the entries of the inner columns
visited. Search and routing use binary digits. Filling uses two work-list
steps per edge as a fuel bound. Output size counts columns and nonzero entries.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I J L : Type}

/-- Sum over a finite set of labels. -/
def totalOf [Finite J] (f : J → ℕ) :=
  letI : Fintype J := Fintype.ofFinite J
  ∑ j, f j

theorem totalOf_le [Finite J] {f : J → ℕ} {n : ℕ} (h : ∀ j, f j ≤ n) :
    totalOf f ≤ Nat.card J * n := by
  let : Fintype J := Fintype.ofFinite J
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  simpa [Nat.card_eq_fintype_card,totalOf] using hh

/-- Number of nonzero matrix entries. -/
def entries [Finite J] (f : Vec J →ₗ[K] Vec L) := totalOf fun j => size (f (unit j))

theorem Sparse.entries_le [Finite J] {f : Vec J →ₗ[K] Vec L} {n : ℕ}
    (h : Sparse f n) : entries f ≤ Nat.card J * n := totalOf_le h

/-- Sparse product visits, with a mod-two accumulator for each column. -/
def visits [Finite I] (g : Vec J →ₗ[K] Vec L) (f : Vec I →ₗ[K] Vec J) : ℕ :=
  totalOf fun i => ∑ j ∈ (f (unit i)).support, (1 + size (g (unit j)))

theorem Sparse.visits_le [Finite I] {f : Vec I →ₗ[K] Vec J} {g : Vec J →ₗ[K] Vec L}
    {n m : ℕ} (hg : Sparse g m) (hf : Sparse f n) :
    visits g f ≤ Nat.card I * (n * (1+m)) := by
  refine totalOf_le fun i => ?_
  calc
    _ ≤ ∑ _ ∈ (f (unit i)).support, (1+m) :=
      Finset.sum_le_sum fun j _ => Nat.add_le_add_left (hg j) _
    _ = size (f (unit i)) * (1+m) := by simp [size]
    _ ≤ _ := Nat.mul_le_mul_right _ (hf i)

variable {B : Bifiltration I} (P : B.Selection) {k d : ℕ}

/-- The number of births per cell is at most `k`. -/
def Critical (B : Bifiltration I) (k : ℕ) := ∀ c, B.shape.last c + 1 ≤ k

/-- The number of boundary entries per input cell is at most `d`. -/
def Width (B : Bifiltration I) (d : ℕ) := ∀ c, (B.faces c).card ≤ d

theorem sparse_zeroth (hd : Width B d) : Sparse P.zeroth d := by
  intro g
  rw [P.zeroth_unit]
  exact (size_sum _ _).trans (by simpa [size_unit] using hd g.1)

theorem sparse_first (hd : Width B d) (hk : Critical B k) :
    Sparse (first P) (2*d*(2*levels k)) := by
  intro e
  rw [first,columns_unit]
  exact ((routes_sparse _ _ hk).apply _).trans (Nat.mul_le_mul_right _
    (((sparse_zeroth P hd).comp (sparse_p₁ _)) e))

theorem sparse_correct (hd : Width B d) (hk : Critical B k) :
    Sparse (correct P) (d*d*(2*levels k)) := by
  intro g
  rw [correct,columns_unit]
  have hf := sparse_zeroth P hd
  exact ((routes_sparse _ _ hk).apply _).trans (Nat.mul_le_mul_right _ ((hf.comp hf) g))

/-- Search for a facet copy per incidence of a generator column. -/
def searchWork (B : Bifiltration I) [Finite I] : ℕ :=
  totalOf fun g : B.shape.Gen =>
    ∑ c ∈ B.faces g.1, (1 + levels (B.shape.last c + 1))

theorem searchWork_le [Finite I] (hd : Width B d) (hk : Critical B k) :
    searchWork B ≤ Nat.card B.shape.Gen * (d * (1 + levels k)) := by
  refine totalOf_le fun g => ?_
  refine (Finset.sum_le_sum (s := B.faces g.1)
    (fun c _ => Nat.add_le_add_left (levels_mono (hk c)) 1)).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hd _)

/-- Each occurrence uses one search, one descent through the levels,
and up to two toggles per level. -/
def routeWork {A : Staircase I} [Finite J] (f : Vec J →ₗ[K] Vec A.Gen) : ℕ :=
  totalOf fun j => ∑ g ∈ (f (unit j)).support, (1 + 4*levels (A.last g.1 + 1))

theorem routeWork_le {A : Staircase I} [Finite J] {f : Vec J →ₗ[K] Vec A.Gen}
    {n : ℕ} (hf : Sparse f n) (hk : ∀ c, A.last c + 1 ≤ k) :
    routeWork f ≤ Nat.card J * (n * (1 + 4*levels k)) := by
  refine totalOf_le fun j => ?_
  refine (Finset.sum_le_sum (s := (f (unit j)).support) (fun g _ =>
    Nat.add_le_add_left (Nat.mul_le_mul_left 4 (levels_mono (hk g.1))) 1)).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hf _)

variable [Finite I]

/-- Description size of the represented free complex, with all three column types. -/
def outputSize :=
  Nat.card B.shape.Gen + Nat.card (Edge B.shape) + Nat.card (Tri B.shape) +
  entries P.zeroth + entries (p₁ B.shape) + entries (correct P) + entries (first P) +
  entries (p₂ B.shape) + entries (lift (onGen P)) + entries (lift (onEdge P)) +
  entries (lift (onTri P))

/-- Work count for Steps 1–4, including output writes. A pass per binary
digit and input generator suffices to enumerate all dyadic intervals.
The other terms count searches, sparse products, routing and filling. -/
def work (B : Bifiltration I) (k : ℕ) :=
  let P := selection B
  let a := p₁ B.shape
  let b := p₂ B.shape
  let f := P.zeroth
  let r := first P
  let h := correct P
  outputSize P + Nat.card B.shape.Gen * (1 + levels k) + searchWork B +
    visits f a + visits f f + routeWork (f.comp a) + routeWork (f.comp f) +
    visits r b + visits r r + visits h a + visits h f + visits r h +
    2 * (entries (onGen P) + entries (onEdge P) + entries (onTri P))

theorem outputSize_le (hd : Width B d) (hk : Critical B k) :
    outputSize P ≤ 200 * Nat.card B.shape.Gen * (d+1)^3 * levels k ^ 2 := by
  have f := sparse_zeroth P hd
  have a := sparse_p₁ B.shape
  have b := sparse_p₂ B.shape
  have r := sparse_first P hd hk
  have h := sparse_correct P hd hk
  have s := (tri_cycles P).sparse (r.comp b)
  have t := (edge_cycles P).sparse ((r.comp r).add (h.comp a))
  have u := (gen_cycles P).sparse ((h.comp f).add (r.comp h))
  have er := edge_count B.shape
  have tr := (triangle_count B.shape).trans er
  unfold outputSize
  have b₀ := Nat.add_le_add (Nat.add_le_add (le_refl (Nat.card B.shape.Gen)) er) tr
  have b₁ := Nat.add_le_add (Nat.add_le_add b₀ f.entries_le)
    (a.entries_le.trans (Nat.mul_le_mul_right _ er))
  have b₂ := Nat.add_le_add (Nat.add_le_add b₁ h.entries_le)
    (r.entries_le.trans (Nat.mul_le_mul_right _ er))
  have b₃ := Nat.add_le_add (Nat.add_le_add b₂
    (b.entries_le.trans (Nat.mul_le_mul_right _ tr))) u.entries_le
  refine (Nat.add_le_add (Nat.add_le_add b₃
    (t.entries_le.trans (Nat.mul_le_mul_right _ er)))
    (s.entries_le.trans (Nat.mul_le_mul_right _ tr))).trans ?_
  unfold levels
  ring_nf
  omega

theorem outputSize_le_work (B : Bifiltration I) (k : ℕ) :
    outputSize (selection B) ≤ work B k := by
  unfold work
  dsimp only
  omega

theorem work_le (hd : Width B d) (hk : Critical B k) :
    work B k ≤ 600 * Nat.card B.shape.Gen * (d+1)^3 * levels k ^ 2 := by
  let Q := selection B
  have f := sparse_zeroth Q hd
  have a := sparse_p₁ B.shape
  have b := sparse_p₂ B.shape
  have r := sparse_first Q hd hk
  have h := sparse_correct Q hd hk
  have er := edge_count B.shape
  have tr := (triangle_count B.shape).trans er
  have u₀ := Nat.add_le_add (Nat.add_le_add (outputSize_le Q hd hk)
    (le_refl (Nat.card B.shape.Gen * (1 + levels k)))) (searchWork_le hd hk)
  have u₁ := Nat.add_le_add (Nat.add_le_add u₀
    ((f.visits_le a).trans (Nat.mul_le_mul_right _ er))) (f.visits_le f)
  have u₂ := Nat.add_le_add (Nat.add_le_add u₁
    ((routeWork_le (f.comp a) hk).trans (Nat.mul_le_mul_right _ er)))
    (routeWork_le (f.comp f) hk)
  have u₃ := Nat.add_le_add (Nat.add_le_add u₂
    ((r.visits_le b).trans (Nat.mul_le_mul_right _ tr)))
    ((r.visits_le r).trans (Nat.mul_le_mul_right _ er))
  have u₄ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u₃
    ((h.visits_le a).trans (Nat.mul_le_mul_right _ er))) (h.visits_le f)) (r.visits_le h)
  have u₅ := Nat.add_le_add (Nat.add_le_add
    ((h.comp f).add (r.comp h)).entries_le
    (((r.comp r).add (h.comp a)).entries_le.trans (Nat.mul_le_mul_right _ er)))
    ((r.comp b).entries_le.trans (Nat.mul_le_mul_right _ tr))
  refine (Nat.add_le_add u₄ (Nat.mul_le_mul_left 2 u₅)).trans ?_
  unfold levels
  ring_nf
  omega

/-- **Theorem 8.** For a bounded number of facets per cell, the resolution
has size and sparse work bounded by `O(n (1 + log k)²)`. -/
theorem log_path_algorithm (B : Bifiltration I) (hd : Width B d) (hk : Critical B k) :
    (augmentation (selection B)).IsFreeResolution ∧
    outputSize (selection B) ≤ work B k ∧
    work B k ≤ 600 * Nat.card B.shape.Gen * (d+1)^3 * (Nat.log 2 k+1)^2 :=
  ⟨log_path_resolution B,outputSize_le_work B k,work_le hd hk⟩

end TopComb.LogPath
