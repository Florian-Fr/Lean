module

public import TopComb.Kneser.StableDefect
public import TopComb.Kneser.StableBounds
public import TopComb.Kneser.StableProduct
public import TopComb.Kneser.Restriction

/-!
# Chromatic numbers of `3`-stable Kneser hypergraphs

Theorem 3.8 of arXiv:1710.09434: for `r ≥ 4`, `r ∉ {6, 12}`, `k ≥ 1` and `n ≥ r k` (with `n`
even or `k ≢ 2 mod 3` when `r = 4`), `χ(KG^r(n, k)_{3-stab}) = ⌈(n - r(k - 1)) / (r - 1)⌉`.

For a prime power `r` the proof of Theorem 3.6 runs with three changes. The `n` vertices sit in
the middle of the stretched moment curve, after `⌊t/2⌋` and before `⌈t/2⌉` of the `t` extra
points. The `r` parts of a colorful partition use the first `r` and the last `r` points at most
once each, so no part contains the pairs `{0, 2}`, `{1, 3}`, `{n - 3, n - 1}`. The remaining pairs
at cyclic distance two, together with `{0, n - 1}`, are the edges of a disjoint union of paths
(`TopComb.threeStableGraph`), forbidden by Hell's theorem for paths. A part is almost `2`-stable,
so its vertices in `[n]` form a `3`-stable set. For `r = 4` and `k ≡ 2 (mod 3)` there are two
extra points and only `{0, 2}` and `{n - 3, n - 1}` fall in the windows; the edge `{1, 3}` joins
the graph, which stays a path when `n` is even. Every other `r` has a prime-power factor `q ≥ 5`,
and the product step `TopComb.stableKneserBound_mul` applies.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-! ### The windows of a colorful partition -/

/-- A part of a colorful tuple of the stretched moment curve on `M` points meets the first `r`
points at most once and the last `r` points at most once (the proof of Theorem 3.8 of
arXiv:1710.09434). -/
theorem IsColorfulTuple.eq_of_mem_window {r d M : ℕ} (hr : 2 ≤ r)
    {S : Fin r → Finset (Fin M)} (hS : IsColorfulTuple r d S) {q : Fin r} {u v : Fin M}
    (hu : u ∈ S q) (hv : v ∈ S q)
    (hwin : (u.val < r ∧ v.val < r) ∨ (M ≤ u.val + r ∧ M ≤ v.val + r)) : u = v := by
  obtain ⟨e, c, hc, hSj⟩ := hS
  rw [hSj q] at hu hv
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
  have hca := (mem_filter.mp ha).2
  have hcb := (mem_filter.mp hb).2
  have ea := orderEmbedding_endpoint_bounds e a
  have eb := orderEmbedding_endpoint_bounds e b
  change (e a).val < r ∧ (e b).val < r ∨ M ≤ (e a).val + r ∧ M ≤ (e b).val + r at hwin
  suffices hab : a = b by rw [hab]
  have hsucc : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := Nat.mul_succ _ _
  have ha' := a.isLt
  have hb' := b.isLt
  -- the window `k` containing both `a` and `b`
  obtain ⟨k, hk, hak, hbk⟩ : ∃ k : Fin (d + 1), (r - 1) * k.val ≤ a.val ∧
      (r - 1) * k.val ≤ b.val ∧ a.val < (r - 1) * k.val + r ∧ b.val < (r - 1) * k.val + r := by
    rcases hwin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨0, by omega⟩, by simp, by simp, by simp; omega, by simp; omega⟩
    · exact ⟨⟨d, by omega⟩, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega⟩
  let ja : Fin r := ⟨a.val - (r - 1) * k.val, by omega⟩
  let jb : Fin r := ⟨b.val - (r - 1) * k.val, by omega⟩
  have e1 : (⟨(r - 1) * k.val + ja.val, window_lt k.2 ja.2⟩ : Fin ((r - 1) * (d + 1) + 1)) = a :=
    Fin.ext (by simp only [ja]; omega)
  have e2 : (⟨(r - 1) * k.val + jb.val, window_lt k.2 jb.2⟩ : Fin ((r - 1) * (d + 1) + 1)) = b :=
    Fin.ext (by simp only [jb]; omega)
  have hj : ja = jb := (hc k).1 (by
    change c ⟨(r - 1) * k.val + ja.val, _⟩ = c ⟨(r - 1) * k.val + jb.val, _⟩
    rw [e1, e2, hca, hcb])
  rw [← e1, ← e2, hj]

/-! ### The path graph -/

/-- The forbidden pairs of offsets in `[n]` for Theorem 3.8 of arXiv:1710.09434: the pairs
`{i, i + 2}` with `2 ≤ i ≤ n - 4`, the pairs `{0, n - 1}`, `{1, n - 1}`, `{0, n - 2}`, and `{1, 3}`
when `β = 1`. -/
def tsEdge (n β i j : ℕ) : Prop :=
  (2 ≤ i ∧ j = i + 2 ∧ i + 4 ≤ n) ∨ (i = 0 ∧ j = n - 1) ∨ (i = 1 ∧ j = n - 1) ∨
    (i = 0 ∧ j = n - 2) ∨ (β = 1 ∧ i = 1 ∧ j = 3)

instance (n β i j : ℕ) : Decidable (tsEdge n β i j) := by unfold tsEdge; infer_instance

/-- The rank along the paths of `tsEdge`: `2, 3, …, n - 2`, then `0, n - 1, 1`; for `β = 1`
the odd offsets from `3` on come after `1`. -/
def tsRank (n β i : ℕ) : ℕ :=
  if i = 0 then n else if i = 1 then n + 2 else if i = n - 1 then n + 1
  else if β = 1 ∧ i % 2 = 1 then n + 2 + i else i

/-- Each offset has at most one `tsEdge`-neighbour of larger rank and at most one of smaller
rank (for `β = 1` when `n` is even). -/
theorem tsEdge_rank_unique {n β i j j' : ℕ} (hn : 6 ≤ n) (hβ : β = 1 → n % 2 = 0)
    (hi : i < n) (hj : j < n) (hj' : j' < n)
    (h : tsEdge n β i j ∨ tsEdge n β j i) (h' : tsEdge n β i j' ∨ tsEdge n β j' i)
    (hord : (tsRank n β i < tsRank n β j ∧ tsRank n β i < tsRank n β j') ∨
      (tsRank n β j < tsRank n β i ∧ tsRank n β j' < tsRank n β i)) : j = j' := by
  unfold tsEdge at h h'
  unfold tsRank at hord
  split_ifs at hord <;> omega

theorem tsRank_lt {n β i : ℕ} (hi : i < n) : tsRank n β i < 2 * n + 3 := by
  unfold tsRank
  split_ifs <;> omega

theorem tsRank_injOn {n β i j : ℕ} (hi : i < n) (hj : j < n)
    (h : tsRank n β i = tsRank n β j) : i = j := by
  unfold tsRank at h
  split_ifs at h <;> omega

/-- The path graph of Theorem 3.8 of arXiv:1710.09434 on the `N + 1` points of the stretched
curve, with the offsets of `tsEdge` read from position `p`, the first vertex of `[n]`. -/
def threeStableGraph (n β p N : ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj x y := x ≠ y ∧ p ≤ x.val ∧ p ≤ y.val ∧ x.val < p + n ∧ y.val < p + n ∧
    (tsEdge n β (x.val - p) (y.val - p) ∨ tsEdge n β (y.val - p) (x.val - p))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n β p N : ℕ) : DecidableRel (threeStableGraph n β p N).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ p ≤ x.val ∧ p ≤ y.val ∧ x.val < p + n ∧ y.val < p + n ∧
    (tsEdge n β (x.val - p) (y.val - p) ∨ tsEdge n β (y.val - p) (x.val - p))))

theorem threeStableGraph_adj {n β p N : ℕ} {x y : Fin (N + 1)} :
    (threeStableGraph n β p N).Adj x y ↔ x.val ≠ y.val ∧ p ≤ x.val ∧ p ≤ y.val ∧
      x.val < p + n ∧ y.val < p + n ∧
      (tsEdge n β (x.val - p) (y.val - p) ∨ tsEdge n β (y.val - p) (x.val - p)) :=
  ⟨fun h => ⟨fun e => h.1 (Fin.ext e), h.2⟩, fun h => ⟨fun e => h.1 (congrArg _ e), h.2⟩⟩

/-- The rank of a point of the stretched curve: `tsRank` on `[n]`, then the extra points. -/
def tsPointRank (n β p N : ℕ) (x : Fin (N + 1)) : ℕ :=
  if p ≤ x.val ∧ x.val < p + n then tsRank n β (x.val - p) else x.val + 2 * n + 3

/-- For a prime power `r ≥ 4`, forbidding the edges of `threeStableGraph` preserves the Tverberg
property of every simplex of dimension at least `(r - 1) * (D + 1)`. -/
theorem tverbergCx_threeStableGraph {r D n β p N : ℕ} (hpp : IsPrimePow r) (hr : 4 ≤ r)
    (hN : (r - 1) * (D + 1) ≤ N) (hn : 6 ≤ n) (hβ : β = 1 → n % 2 = 0) :
    TverbergCx r D (Cx.avoidEdges (threeStableGraph n β p N)) := by
  have hrank : ∀ x : Fin (N + 1), p ≤ x.val → x.val < p + n →
      tsPointRank n β p N x = tsRank n β (x.val - p) := fun x h1 h2 => by simp [tsPointRank, h1, h2]
  refine tverbergCx_avoidPaths_of_rank hpp hr hN _ (tsPointRank n β p N) ?_ ?_ ?_
  · intro x y h
    unfold tsPointRank at h
    apply Fin.ext
    split_ifs at h with h1 h2 h2
    · have := tsRank_injOn (show x.val - p < n by omega) (show y.val - p < n by omega) h
      omega
    · have := tsRank_lt (β := β) (show x.val - p < n by omega)
      omega
    · have := tsRank_lt (β := β) (show y.val - p < n by omega)
      omega
    · omega
  · intro x y z hy hz hxy hxz
    obtain ⟨-, hx1, hy1, hx2, hy2, hy⟩ := hy
    obtain ⟨-, -, hz1, -, hz2, hz⟩ := hz
    rw [hrank x hx1 hx2, hrank y hy1 hy2] at hxy
    rw [hrank x hx1 hx2, hrank z hz1 hz2] at hxz
    have := tsEdge_rank_unique hn hβ (by omega) (by omega) (by omega) hy hz (Or.inl ⟨hxy, hxz⟩)
    exact Fin.ext (by omega)
  · intro x y z hy hz hxy hxz
    obtain ⟨-, hx1, hy1, hx2, hy2, hy⟩ := hy
    obtain ⟨-, -, hz1, -, hz2, hz⟩ := hz
    rw [hrank x hx1 hx2, hrank y hy1 hy2] at hxy
    rw [hrank x hx1 hx2, hrank z hz1 hz2] at hxz
    have := tsEdge_rank_unique hn hβ (by omega) (by omega) (by omega) hy hz (Or.inr ⟨hxy, hxz⟩)
    exact Fin.ext (by omega)

/-- The case analysis of Theorem 3.8 of arXiv:1710.09434: two offsets in `[n]` at cyclic
distance at most two are consecutive, an edge of the path graph, or in one window. -/
theorem three_le_cycOff_of_window {n β p r M a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hn : 6 ≤ n) (hβ01 : β = 0 ∨ β = 1) (hw1 : β = 1 → p + 3 ≤ r) (hw0 : β ≠ 1 → p + 4 ≤ r)
    (hwb : M + 3 ≤ p + n + r) (hedge : ¬ (tsEdge n β a b ∨ tsEdge n β b a))
    (h1 : a + p + 1 ≠ b + p) (h2 : b + p + 1 ≠ a + p)
    (hw : ¬ ((a + p < r ∧ b + p < r) ∨ (M ≤ a + p + r ∧ M ≤ b + p + r))) :
    3 ≤ cycOff n a b := by
  by_contra hlt
  have hp2 : p + 3 ≤ r := by rcases hβ01 with h | h <;> [have := hw0 (by omega); have := hw1 h] <;>
    omega
  rcases cycOff_spec ha hb with ⟨hle, h⟩ | ⟨hlt', h⟩
  · rw [h] at hlt
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · exact h1 (by omega)
    · by_cases ha2 : 2 ≤ a ∧ a + 4 ≤ n
      · exact hedge (Or.inl (Or.inl ⟨ha2.1, rfl, ha2.2⟩))
      · rcases (show a = 0 ∨ a = 1 ∨ a + 3 = n by omega) with rfl | rfl | han
        · exact hw (Or.inl ⟨by omega, by omega⟩)
        · rcases hβ01 with hβ | hβ
          · have := hw0 (by omega)
            exact hw (Or.inl ⟨by omega, by omega⟩)
          · exact hedge (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hβ, rfl, rfl⟩)))))
        · exact hw (Or.inr ⟨by omega, by omega⟩)
  · rw [h] at hlt
    rcases (show (b = 0 ∧ a = n - 1) ∨ (b = 0 ∧ a = n - 2) ∨ (b = 1 ∧ a = n - 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact hedge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact hedge (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-! ### Prime powers -/

/-- **Theorem 3.8 of arXiv:1710.09434 for prime powers** in colorability form: for a prime power
`r ≥ 4`, `k ≥ 2` and `n ≥ r k` (with `n` even or `k ≢ 2 mod 3` when `r = 4`), the `3`-stable
`k`-subsets of `[n]` have no proper `r`-uniform coloring with `c` colors when
`(r - 1) c < n - r(k - 1)`. -/
theorem not_familyColorable_threeStable_primePow {r n k c : ℕ} (hpp : IsPrimePow r)
    (hr : 4 ≤ r) (hk : 2 ≤ k) (hn : r * k ≤ n) (h4 : r = 4 → n % 2 = 0 ∨ k % 3 ≠ 2)
    (hc : (r - 1) * c < n - r * (k - 1)) :
    ¬ FamilyColorable r c {σ ∈ kSets n k | IsStable 3 σ} := by
  classical
  intro hcol
  set m := r * (k - 1) with hm
  have hmr : r ≤ m := Nat.le_mul_of_pos_right r (by omega)
  have hmn : m + r ≤ n := by
    have : r * k = r * (k - 1) + r := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  -- the dimension `d` and the number `t ≤ r - 2` of extra points, `(r - 1)(d + 1) = m + t`
  obtain ⟨q, rem, hqr, hrem⟩ : ∃ q rem, m + r - 2 = (r - 1) * q + rem ∧ rem < r - 1 :=
    ⟨(m + r - 2) / (r - 1), (m + r - 2) % (r - 1), (Nat.div_add_mod _ _).symm,
      Nat.mod_lt _ (by omega)⟩
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hqr
      omega
    · exact h
  set d := q - 1 with hd
  set t := r - 2 - rem with ht
  have hdt : (r - 1) * (d + 1) = m + t := by
    rw [show d + 1 = q by omega]
    omega
  set p := t / 2 with hp
  -- the flag for `r = 4`, `k ≡ 2 (mod 3)`, and the window bounds
  set β : ℕ := if r = 4 ∧ k % 3 = 2 then 1 else 0 with hβdef
  have hwin : (β = 1 → p + 3 ≤ r ∧ n % 2 = 0) ∧ (β ≠ 1 → p + 4 ≤ r) ∧ t - p + 3 ≤ r := by
    by_cases hr4 : r = 4
    · subst hr4
      rw [show (4 : ℕ) - 1 = 3 from rfl] at hqr hrem
      by_cases hk3 : k % 3 = 2
      · have hβ : β = 1 := by simp [hβdef, hk3]
        have hn2 : n % 2 = 0 := by have := h4 rfl; omega
        refine ⟨fun _ => ⟨by omega, hn2⟩, fun h => (h hβ).elim, by omega⟩
      · have hβ : β = 0 := by simp [hβdef, hk3]
        have ht1 : t ≤ 1 := by
          by_contra h
          have hr0 : rem = 0 := by omega
          rw [hr0, hm] at hqr
          exact hk3 (by omega)
        refine ⟨fun h => by omega, fun _ => by omega, by omega⟩
    · have hβ : β = 0 := by simp [hβdef, hr4]
      refine ⟨fun h => by omega, fun _ => by omega, by omega⟩
  obtain ⟨hw1, hw0, hwb⟩ := hwin
  have hβ01 : β = 0 ∨ β = 1 := by rw [hβdef]; split_ifs <;> simp
  have hn6 : 6 ≤ n := by omega
  set N := n + t - 1 with hN
  have hN1 : N + 1 = n + t := by omega
  let e : Fin n ↪ Fin (N + 1) :=
    ⟨fun a => ⟨a.val + p, by have := a.isLt; omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h
      simp only at this
      omega)⟩
  have hev : ∀ a : Fin n, (e a).val = a.val + p := fun _ => rfl
  set G := threeStableGraph n β p N with hG
  set L := Cx.avoidEdges G with hL
  have hND : (r - 1) * (d + c + 1) ≤ N := by
    have e1 : (r - 1) * (d + c + 1) = (r - 1) * c + (r - 1) * (d + 1) := by ring
    omega
  have hTv : TverbergCx r (d + c) L :=
    tverbergCx_threeStableGraph hpp hr hND hn6 fun h => (hw1 h).2
  set Fe : Set (Finset (Fin (N + 1))) := (fun σ => σ.map e) '' {σ ∈ kSets n k | IsStable 3 σ}
  have hkg : KGColorable r c (L.avoid Fe) L :=
    familyColorable_minNonfaces_avoid (hcol.map e) (fun σ _ τ hτ hτσ => ⟨τ, hτ, hτσ⟩)
  obtain ⟨σ, hσK, hdisj, hmeet⟩ := exists_tverberg_of_kgColorable (Cx.avoid_faces_subset L Fe)
    hTv hkg (affMap (stretchedPts d (N + 1))) (continuous_affMap _).continuousOn
  obtain ⟨S, hsub, hS⟩ :=
    exists_isColorfulTuple_of_imagesMeet_affMap_stretched (by omega) hdisj hmeet
  have hcard := (isTverbergTuple_of_isColorfulTuple (by omega) hS).2
  have hSd : ∀ i j, i ≠ j → Disjoint (S i) (S j) :=
    fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)
  -- the points of `[n]` in a part form a `3`-stable set, of size at most `k - 1`
  have hA : ∀ i, ((S i).filter fun v => p ≤ v.val ∧ v.val < p + n).card ≤ k - 1 := by
    intro i
    by_contra hlt
    obtain ⟨τ, hτA, hτk⟩ := exists_subset_card_eq
      (show k ≤ ((S i).filter fun v => p ≤ v.val ∧ v.val < p + n).card by omega)
    set υ := univ.filter fun a : Fin n => e a ∈ τ with hυdef
    have hυ : υ.map e = τ := by
      ext v
      simp only [mem_map, hυdef, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hv
        have hvW := (mem_filter.1 (hτA hv)).2
        have hvv : e ⟨v.val - p, by omega⟩ = v := Fin.ext (by rw [hev]; simp only; omega)
        exact ⟨_, by rw [hvv]; exact hv, hvv⟩
    have hυk : υ.card = k := by rw [← hτk, ← hυ, card_map]
    have hstab : IsStable 3 υ := by
      intro a ha b hb hab
      have hea : e a ∈ S i := (mem_filter.1 (hτA (mem_filter.1 ha).2)).1
      have heb : e b ∈ S i := (mem_filter.1 (hτA (mem_filter.1 hb).2)).1
      have hnadj : ¬ G.Adj (e a) (e b) := by
        intro h
        refine (hσK i).1.2 {e a, e b} ⟨e a, e b, h, rfl⟩ ?_
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hsub i hea
        · exact hsub i heb
      have hedge : ¬ (tsEdge n β a.val b.val ∨ tsEdge n β b.val a.val) := by
        intro h
        apply hnadj
        rw [hG, threeStableGraph_adj, hev, hev, Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact ⟨by omega, by omega, by omega, by omega, by omega, h⟩
      have h1 := hS.isAlmostStable (by omega) i _ hea _ heb
      have h2 := hS.isAlmostStable (by omega) i _ heb _ hea
      rw [hev, hev] at h1 h2
      have hw : ¬ ((a.val + p < r ∧ b.val + p < r) ∨
          (N + 1 ≤ a.val + p + r ∧ N + 1 ≤ b.val + p + r)) := by
        intro h
        have := hS.eq_of_mem_window (by omega) hea heb (by rw [hev, hev]; exact h)
        exact hab (e.injective this)
      exact three_le_cycOff_of_window a.isLt b.isLt (fun h => hab (Fin.ext h)) hn6 hβ01
        (fun h => (hw1 h).1) hw0 (by omega) hedge h1 h2 hw
    refine (hσK i).2 τ ⟨υ, ⟨hυk, hstab⟩, hυ⟩ fun x hx => hsub i (mem_filter.1 (hτA hx)).1
  -- counting
  have hWc : (univ.filter fun v : Fin (N + 1) => p ≤ v.val ∧ v.val < p + n).card = n := by
    have : (univ.filter fun v : Fin (N + 1) => p ≤ v.val ∧ v.val < p + n) = univ.map e := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro h
        exact ⟨⟨v.val - p, by omega⟩, Fin.ext (by rw [hev]; simp only; omega)⟩
      · rintro ⟨a, rfl⟩
        rw [hev]
        exact ⟨by omega, by have := a.isLt; omega⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hout : ∑ i, ((S i).filter fun v => ¬ (p ≤ v.val ∧ v.val < p + n)).card ≤ t := by
    rw [← card_biUnion (fun i _ j _ hij => disjoint_filter_filter (hSd i j hij))]
    have hsub' : univ.biUnion (fun i => (S i).filter fun v => ¬ (p ≤ v.val ∧ v.val < p + n)) ⊆
        univ.filter fun v : Fin (N + 1) => ¬ (p ≤ v.val ∧ v.val < p + n) := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp hv
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.mp hvi).2⟩
    refine (card_le_card hsub').trans ?_
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (N + 1))))
      (fun v : Fin (N + 1) => p ≤ v.val ∧ v.val < p + n)
    rw [hWc, card_univ, Fintype.card_fin] at h
    omega
  have hin : ∑ i, ((S i).filter fun v => p ≤ v.val ∧ v.val < p + n).card ≤ r * (k - 1) := by
    calc _ ≤ ∑ _i : Fin r, (k - 1) := sum_le_sum fun i _ => hA i
      _ = r * (k - 1) := by simp
  rw [sum_congr rfl fun i _ => (card_filter_add_card_filter_not
    (s := S i) (fun v => p ≤ v.val ∧ v.val < p + n)).symm, sum_add_distrib] at hcard
  omega

/-! ### All `r` -/

/-- A number whose prime factors are `2` and `3` is divisible by `8` or `9`, or divides `12`. -/
theorem eight_dvd_or_nine_dvd_or_dvd_twelve {r : ℕ} (hr : 1 ≤ r)
    (h : ∀ p, p.Prime → p ∣ r → p = 2 ∨ p = 3) : 8 ∣ r ∨ 9 ∣ r ∨ r ∣ 12 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases h1 : r = 1
    · subst h1; decide
    have hmin := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd r
    have hp := h _ hmin (Nat.minFac_dvd r)
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    have hmr : m < r := by
      rw [hm]; rcases hp with h2 | h2 <;> rw [h2] <;> omega
    have := ih m hmr hm1 fun q hq hqm => h q hq (hm ▸ dvd_mul_of_dvd_right hqm _)
    rw [hm]
    rcases this with h8 | h9 | h12
    · exact Or.inl (dvd_mul_of_dvd_right h8 _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_right h9 _))
    · have hm12 : m ≤ 12 := Nat.le_of_dvd (by norm_num) h12
      interval_cases m <;> rcases hp with h2 | h2 <;> rw [h2] <;> omega

/-- A number `r ≥ 4` other than `6` and `12` that is not a prime power has a proper prime-power
divisor `q ≥ 5`. -/
theorem exists_primePow_dvd_of_not_isPrimePow {r : ℕ} (hr : 4 ≤ r) (h6 : r ≠ 6) (h12 : r ≠ 12)
    (hpp : ¬ IsPrimePow r) : ∃ q a, IsPrimePow q ∧ 5 ≤ q ∧ 2 ≤ a ∧ r = a * q := by
  have key : ∃ q, IsPrimePow q ∧ 5 ≤ q ∧ q ∣ r := by
    by_cases hp : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ r
    · obtain ⟨p, hp, h5, hd⟩ := hp
      exact ⟨p, hp.isPrimePow, h5, hd⟩
    · have h23 : ∀ p, p.Prime → p ∣ r → p = 2 ∨ p = 3 := by
        intro p hp' hd
        have h2 := hp'.two_le
        have : p < 5 := by
          by_contra h; exact hp ⟨p, hp', by omega, hd⟩
        interval_cases p
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hp' (by decide)
      rcases eight_dvd_or_nine_dvd_or_dvd_twelve (by omega) h23 with h8 | h9 | h
      · exact ⟨8, ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩, by norm_num, h8⟩
      · exact ⟨9, ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩, by norm_num, h9⟩
      · have : r ≤ 12 := Nat.le_of_dvd (by norm_num) h
        interval_cases r <;> first | omega |
          exact absurd ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩ hpp
  obtain ⟨q, hq, h5, a, ha⟩ := key
  refine ⟨q, a, hq, h5, ?_, by rw [ha, Nat.mul_comm]⟩
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h
  · omega
  · exact absurd (by rw [ha, Nat.mul_one]; exact hq) hpp
  · exact h

/-- The lower bound of Theorem 3.8 of arXiv:1710.09434. -/
theorem not_familyColorable_threeStable {r n k c : ℕ} (hr : 4 ≤ r) (h6 : r ≠ 6) (h12 : r ≠ 12)
    (hk : 1 ≤ k) (hn : r * k ≤ n) (h4 : r = 4 → n % 2 = 0 ∨ k % 3 ≠ 2)
    (hc : (r - 1) * c < n - r * (k - 1)) :
    ¬ FamilyColorable r c {σ ∈ kSets n k | IsStable 3 σ} := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · have hset : {σ ∈ kSets n 1 | IsStable 3 σ} = kSets n 1 := by
      refine Set.ext fun σ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (mem_kSets.1 h)
      intro i hi j hj hij
      rw [mem_singleton] at hi hj
      exact absurd (hi.trans hj.symm) hij
    rw [hset]
    have hF : ∅ ∉ kSets n 1 := by simp
    exact not_familyColorable_of_colorabilityDefect (by omega) hF
      (by rw [colorabilityDefect_kSets r n le_rfl]; exact hc)
  by_cases hpp : IsPrimePow r
  · exact not_familyColorable_threeStable_primePow hpp hr hk2 hn h4 hc
  obtain ⟨q, a, hq, h5, ha, rfl⟩ := exists_primePow_dvd_of_not_isPrimePow hr h6 h12 hpp
  have hQ : StableKneserBound q 3 k := fun n c hn hc =>
    not_familyColorable_threeStable_primePow hq (by omega) hk2 hn (by omega) hc
  exact stableKneserBound_mul ha (by omega) hk hQ n c hn hc

/-- **Theorem 3.8 of arXiv:1710.09434**: for `r ≥ 4`, `r ∉ {6, 12}`, `k ≥ 1` and `n ≥ r k`,
with `n` even or `k ≢ 2 (mod 3)` when `r = 4`, the `r`-uniform Kneser hypergraph of `3`-stable
`k`-subsets of `[n]` has chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem familyChromatic_threeStable_kSets {r n k : ℕ} (hr : 4 ≤ r) (h6 : r ≠ 6) (h12 : r ≠ 12)
    (hk : 1 ≤ k) (hn : r * k ≤ n) (h4 : r = 4 → n % 2 = 0 ∨ k % 3 ≠ 2) :
    familyChromatic r {σ ∈ kSets n k | IsStable 3 σ} = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_eq_of_subset_kSets (by omega) hk hn (fun _ h => h.1) fun _ hc =>
    not_familyColorable_threeStable hr h6 h12 hk hn h4 hc

end TopComb
