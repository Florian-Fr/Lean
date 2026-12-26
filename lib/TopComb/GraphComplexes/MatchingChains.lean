module

public import TopComb.GraphComplexes.ChainCoefficients
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Module

/-!
# Chains of matching complexes

A face of the matching complex of the complete graph on a finite set `W` is a set of pairwise
disjoint pairs of elements of `W`. Its simplicial chains (`TopComb.SetChain`) need a linear order
on the set of the pairs. In this file `E` is a linearly ordered type with a bijection
`ρ : E ≃ Finset V`, i.e. a copy of the type of finite subsets of `V` together with an arbitrary
linear order.

* `TopComb.GraphComplexes.matchingFaces ρ W`: the faces, including the empty one.
* `TopComb.GraphComplexes.pairEdge ρ a b`: the vertex `{a, b}` of the matching complex.
* `TopComb.GraphComplexes.sub_sum_cone_mem`: for a vertex `p ∈ W`, a chain `c` is the sum of the
  joins of the edges `{p, i}` with their coefficients and of a chain of the matching complex
  on `W \ {p}`.
* `TopComb.GraphComplexes.tripleCycle ρ R l`: the cycle
  `(ab - ac) * (de - df) * ⋯` of a list `l = [a, b, c, d, e, f, …]`. A remainder of one or two
  elements at the end of the list is ignored.
* `TopComb.GraphComplexes.exists_bd_eq_tripleCycle_add`: if the elements of `l` are different and
  their number is `3 m + 1 ≥ 7`, exchanging two adjacent elements of `l` replaces the homology
  class of the cycle by its negative. The proof gives chains of the matching complex on seven
  points with this boundary.

## References

* J. Shareshian and M. L. Wachs, *Torsion in the matching complex and chessboard complex*,
  Adv. Math. 212 (2007), 525–570, arXiv:math/0409054.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.GraphComplexes

open SetChain

variable {V E : Type*} [LinearOrder E] (ρ : E ≃ Finset V) {R : Type*} [CommRing R]

/-- The faces of the matching complex on the vertex set `W`: the sets of pairwise disjoint pairs of
elements of `W`, including the empty set. The pairs are represented by the elements of `E`. -/
def matchingFaces (W : Finset V) : Set (Finset E) :=
  {s | (∀ x ∈ s, ρ x ⊆ W ∧ #(ρ x) = 2) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (ρ x) (ρ y)}

variable {ρ}

omit [LinearOrder E] in
theorem matchingFaces_down {W : Finset V} : ∀ s ∈ matchingFaces ρ W, ∀ t ⊆ s,
    t ∈ matchingFaces ρ W := fun _ hs _ ht =>
  ⟨fun x hx => hs.1 x (ht hx), fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩

omit [LinearOrder E] in
theorem matchingFaces_mono {W W' : Finset V} (h : W ⊆ W') :
    matchingFaces ρ W ⊆ matchingFaces ρ W' := fun _ hs =>
  ⟨fun x hx => ⟨(hs.1 x hx).1.trans h, (hs.1 x hx).2⟩, hs.2⟩

omit [LinearOrder E] in
theorem supp_matchingFaces_mono {W W' : Finset V} (h : W ⊆ W') {n : ℕ} {c : Finset E →₀ R}
    (hc : supp R (matchingFaces ρ W) n c) : supp R (matchingFaces ρ W') n c := by
  rw [supp_iff] at hc ⊢
  exact fun s hs => ⟨matchingFaces_mono h (hc s hs).1, (hc s hs).2⟩

omit [LinearOrder E] in
theorem empty_mem_matchingFaces (W : Finset V) : ∅ ∈ matchingFaces ρ W := by
  simp [matchingFaces]

variable [DecidableEq V]

variable (ρ) in
/-- The vertex `{a, b}` of the matching complex. -/
def pairEdge (a b : V) : E := ρ.symm {a, b}

omit [LinearOrder E] in
@[simp] theorem apply_pairEdge (a b : V) : ρ (pairEdge ρ a b) = {a, b} := ρ.apply_symm_apply _

omit [LinearOrder E] in
theorem pairEdge_comm (a b : V) : pairEdge ρ a b = pairEdge ρ b a := by
  rw [pairEdge, pair_comm, pairEdge]

omit [LinearOrder E] in
theorem pairEdge_ne {a b c d : V} (hc : a ≠ c) (hd : a ≠ d) : pairEdge ρ a b ≠ pairEdge ρ c d := by
  intro h
  have : a ∈ ρ (pairEdge ρ c d) := h ▸ by simp
  simp [hc, hd] at this

omit [LinearOrder E] in
theorem pairEdge_ne_left {p i j : V} (h : i ≠ j) (hi : i ≠ p) :
    pairEdge ρ p i ≠ pairEdge ρ p j := by
  rw [pairEdge_comm p i]
  exact pairEdge_ne hi h

omit [LinearOrder E] in
theorem pairEdge_notMem {W : Finset V} {s : Finset E} (hs : s ∈ matchingFaces ρ W) {a b : V}
    (h : a ∉ W) : pairEdge ρ a b ∉ s := fun h' => h ((hs.1 _ h').1 (by simp))

omit [LinearOrder E] in
/-- Chains on `W` avoid the edges with an end point outside `W`. -/
theorem avoids_of_supp {W : Finset V} {n : ℕ} {c : Finset E →₀ R}
    (hc : supp R (matchingFaces ρ W) n c) {a : V} (b : V) (h : a ∉ W) :
    Avoids R (pairEdge ρ a b) c := fun s hs =>
  pairEdge_notMem ((supp_iff R).1 hc s hs).1 h

/-- The join of an edge `{a, b}` with a chain on `W \ {a, b}`. -/
theorem supp_cone {W : Finset V} {n : ℕ} {c : Finset E →₀ R} {a b : V} (hab : a ≠ b) (ha : a ∈ W)
    (hb : b ∈ W) (hc : supp R (matchingFaces ρ (W \ {a, b})) n c) :
    supp R (matchingFaces ρ W) (n + 1) (cone R (pairEdge ρ a b) c) := by
  rw [supp_iff] at hc ⊢
  intro s hs
  obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  obtain ⟨htW, rfl⟩ := hc t ht
  have hdis : ∀ x ∈ t, Disjoint ({a, b} : Finset V) (ρ x) := fun x hx =>
    disjoint_sdiff.mono_right (htW.1 x hx).1
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, card_insert_of_notMem hvt⟩
  · rcases mem_insert.1 hx with rfl | hx
    · rw [apply_pairEdge]
      exact ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
    · exact ⟨(htW.1 x hx).1.trans sdiff_subset, (htW.1 x hx).2⟩
  · rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [apply_pairEdge]; exact hdis y hy
    · rw [apply_pairEdge]; exact (hdis x hx).symm
    · exact htW.2 x hx y hy hxy

omit [LinearOrder E] in
/-- The support of a linear map can be verified on faces. -/
theorem supp_map_of_forall {S T : Set (Finset E)} {n m : ℕ}
    (f : (Finset E →₀ R) →ₗ[R] (Finset E →₀ R))
    (h : ∀ s ∈ S, s.card = n → supp R T m (f (single s 1))) {c : Finset E →₀ R}
    (hc : supp R S n c) : supp R T m (f c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [← smul_single_one, map_smul]
  obtain ⟨h1, h2⟩ := (supp_iff R).1 hc s (Finsupp.mem_support_iff.1 hs)
  exact Submodule.smul_mem _ _ (h s h1 h2)

/-- The coefficient of the edge `{a, b}` in a chain on `W` is a chain on `W \ {a, b}`. -/
theorem supp_coef {W : Finset V} {n : ℕ} {c : Finset E →₀ R} (a b : V)
    (hc : supp R (matchingFaces ρ W) (n + 1) c) :
    supp R (matchingFaces ρ (W \ {a, b})) n (coef R (pairEdge ρ a b) c) := by
  refine supp_map_of_forall _ (fun s hs hn => ?_) hc
  by_cases h : pairEdge ρ a b ∈ s
  · rw [coef_single_of_mem h]
    refine Submodule.smul_mem _ _ (single_mem_supported R _ ⟨⟨fun x hx => ?_, fun x hx y hy => ?_⟩,
      by rw [card_erase_of_mem h, hn, Nat.add_sub_cancel]⟩)
    · obtain ⟨hne, hx⟩ := mem_erase.1 hx
      refine ⟨subset_sdiff.2 ⟨(hs.1 x hx).1, ?_⟩, (hs.1 x hx).2⟩
      have := hs.2 x hx _ h hne
      rwa [apply_pairEdge] at this
    · exact hs.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  · rw [coef_single_of_notMem h]
    exact Submodule.zero_mem _

/-- A chain on the empty face has no coefficients. -/
theorem coef_of_supp_zero {S : Set (Finset E)} {c : Finset E →₀ R} (hc : supp R S 0 c) (v : E) :
    coef R v c = 0 :=
  coef_of_avoids fun s hs hv => by
    rw [card_eq_zero.1 ((supp_iff R).1 hc s hs).2] at hv
    exact notMem_empty v hv

/-- **Decomposition of a chain at a vertex `p`**: without the joins of the edges `{p, i}`, `i ∈ T`,
with their coefficients, a chain on `W` is a chain on `W \ {p}` if the coefficients of
the remaining edges at `p` vanish. -/
theorem sub_sum_cone_mem {W T : Finset V} {p : V} {n : ℕ} {c : Finset E →₀ R}
    (hc : supp R (matchingFaces ρ W) n c) (hT : p ∉ T) (hTW : W ⊆ insert p T) :
    supp R (matchingFaces ρ (W.erase p)) n
      (c - ∑ i ∈ T, cone R (pairEdge ρ p i) (coef R (pairEdge ρ p i) c)) := by
  refine supp_map_of_forall (LinearMap.id - ∑ i ∈ T,
    cone R (pairEdge ρ p i) ∘ₗ coef R (pairEdge ρ p i)) (fun s hs hn => ?_) hc |> fun h => by
      simpa [LinearMap.sum_apply] using h
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  by_cases h : ∃ i ∈ T, pairEdge ρ p i ∈ s
  · obtain ⟨i, hi, his⟩ := h
    rw [sum_eq_single_of_mem i hi, cone_coef_single_of_mem his, sub_self]
    · exact Submodule.zero_mem _
    · intro j hj hji
      rw [coef_single_of_notMem, map_zero]
      intro hjs
      have := hs.2 _ his _ hjs
        (pairEdge_ne_left (Ne.symm hji) fun h => hT (h ▸ hi))
      simp at this
  · push Not at h
    rw [sum_eq_zero fun i hi => by rw [coef_single_of_notMem (h i hi), map_zero], sub_zero]
    refine single_mem_supported R _ ⟨⟨fun x hx => ⟨?_, (hs.1 x hx).2⟩, hs.2⟩, hn⟩
    rw [subset_erase]
    refine ⟨(hs.1 x hx).1, fun hp => ?_⟩
    obtain ⟨y, z, hyz, hxy⟩ := card_eq_two.1 (hs.1 x hx).2
    obtain ⟨i, hpi, hxi⟩ : ∃ i, i ≠ p ∧ ρ x = {p, i} := by
      rw [hxy, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨z, hyz.symm, hxy⟩
      · exact ⟨y, hyz, by rw [hxy, pair_comm]⟩
    have hiT : i ∈ T := by
      have : i ∈ insert p T := hTW ((hs.1 x hx).1 (by rw [hxi]; simp))
      exact (mem_insert.1 this).resolve_left hpi
    refine h i hiT ?_
    rwa [pairEdge, ← hxi, ρ.symm_apply_apply]

/-! ### The cycles of a list -/

variable (ρ R) in
/-- The cycle `(ab - ac) * (de - df) * ⋯` of a list `[a, b, c, d, e, f, …]`. One or two remaining
elements at the end are ignored. -/
def tripleCycle : List V → (Finset E →₀ R)
  | a :: b :: c :: l => cone R (pairEdge ρ a b) (tripleCycle l) -
      cone R (pairEdge ρ a c) (tripleCycle l)
  | _ => single ∅ 1

@[simp] theorem tripleCycle_cons (a b c : V) (l : List V) :
    tripleCycle ρ R (a :: b :: c :: l) = cone R (pairEdge ρ a b) (tripleCycle ρ R l) -
      cone R (pairEdge ρ a c) (tripleCycle ρ R l) := by
  rw [tripleCycle]

@[simp] theorem tripleCycle_nil : tripleCycle ρ R [] = single ∅ 1 := by
  rw [tripleCycle]; simp

@[simp] theorem tripleCycle_singleton (a : V) : tripleCycle ρ R [a] = single ∅ 1 := by
  rw [tripleCycle]; simp

omit [DecidableEq V] in
/-- Lists of length `n + 3` are of the form `a :: b :: c :: l`. -/
theorem exists_eq_cons_cons_cons {l : List V} {n : ℕ} (h : l.length = n + 3) :
    ∃ a b c l', l = a :: b :: c :: l' ∧ l'.length = n := by
  match l, h with
  | a :: b :: c :: l', h => exact ⟨a, b, c, l', rfl, by simpa using h⟩

@[simp] theorem bd_tripleCycle : ∀ l : List V, bd R (tripleCycle ρ R l) = 0
  | a :: b :: c :: l => by
    rw [tripleCycle_cons, map_sub, bd_cone_eq, bd_cone_eq, bd_tripleCycle l]
    simp
  | [] => by simp [bd_single, bdFace]
  | [a] => by simp [bd_single, bdFace]
  | [a, b] => by
    rw [tripleCycle]
    · simp [bd_single, bdFace]
    · simp

theorem supp_tripleCycle {W : Finset V} {m r : ℕ} {l : List V} (hl : l.Nodup)
    (hm : l.length = 3 * m + r) (hr : r < 3) (hW : ∀ x ∈ l, x ∈ W) :
    supp R (matchingFaces ρ W) m (tripleCycle ρ R l) := by
  induction m generalizing l W with
  | zero =>
    have : tripleCycle ρ R l = single ∅ 1 := by
      match l, hm with
      | [], _ => simp
      | [a], _ => simp
      | [a, b], _ => rw [tripleCycle]; simp
      | a :: b :: c :: l, h => simp only [List.length_cons] at h; omega
    rw [this]
    exact single_mem_supported R _ ⟨empty_mem_matchingFaces W, card_empty⟩
  | succ m ih =>
    obtain ⟨a, b, c, l, rfl, hl'⟩ := exists_eq_cons_cons_cons (l := l) (n := 3 * m + r) (by omega)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    simp only [List.forall_mem_cons] at hW
    obtain ⟨⟨hab, hac, ha⟩, ⟨hbc, hb⟩, hc, hl⟩ := hl
    obtain ⟨haW, hbW, hcW, hW⟩ := hW
    rw [tripleCycle_cons]
    refine Submodule.sub_mem _ (supp_cone hab haW hbW (ih hl hl' fun x hx => ?_))
      (supp_cone hac haW hcW (ih hl hl' fun x hx => ?_))
    all_goals
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨hW x hx, fun h => ha (h ▸ hx), fun h => by
        first | exact hb (h ▸ hx) | exact hc (h ▸ hx)⟩

theorem tripleCycle_append_singleton {m : ℕ} {l : List V} (hl : l.length = 3 * m) (a : V) :
    tripleCycle ρ R (l ++ [a]) = tripleCycle ρ R l := by
  induction m generalizing l with
  | zero => obtain rfl := List.length_eq_zero_iff.1 (hl.trans (mul_zero 3)); simp
  | succ m ih =>
    obtain ⟨b, c, d, l, rfl, hl'⟩ := exists_eq_cons_cons_cons (l := l) (n := 3 * m) (by omega)
    simp only [List.cons_append, tripleCycle_cons, ih hl']

/-! ### Exchanging two adjacent elements -/

theorem bd_cone_cone_cone (x y z : E) {r : Finset E →₀ R} (hr : bd R r = 0) :
    bd R (cone R x (cone R y (cone R z r))) =
      cone R y (cone R z r) - cone R x (cone R z r) + cone R x (cone R y r) := by
  simp only [bd_cone_eq, hr, map_sub, map_zero, sub_zero]
  abel

theorem supp_cone_cone_cone {W S : Finset V} {n : ℕ} {r : Finset E →₀ R}
    (hr : supp R (matchingFaces ρ S) n r) {a b c d e f : V} (h : [a, b, c, d, e, f].Nodup)
    (hW : ∀ x ∈ [a, b, c, d, e, f], x ∈ W ∧ x ∉ S) (hS : S ⊆ W) :
    supp R (matchingFaces ρ W) (n + 3)
      (cone R (pairEdge ρ a b) (cone R (pairEdge ρ c d) (cone R (pairEdge ρ e f) r))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
    List.nodup_nil, and_true, not_false_eq_true] at h
  simp only [List.forall_mem_cons] at hW
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := h
  obtain ⟨ha, hb, hc, hd, he, hf, -⟩ := hW
  refine supp_cone hab ha.1 hb.1 (supp_cone hcd ?_ ?_ (supp_cone hef ?_ ?_
    (supp_matchingFaces_mono (fun x hx => ?_) hr)))
  · simp [hc.1, Ne.symm hac, Ne.symm hbc]
  · simp [hd.1, Ne.symm had, Ne.symm hbd]
  · simp [he.1, Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde]
  · simp [hf.1, Ne.symm haf, Ne.symm hbf, Ne.symm hcf, Ne.symm hdf]
  · simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨⟨⟨hS hx, fun h => ha.2 (h ▸ hx), fun h => hb.2 (h ▸ hx)⟩, fun h => hc.2 (h ▸ hx),
      fun h => hd.2 (h ▸ hx)⟩, fun h => he.2 (h ▸ hx), fun h => hf.2 (h ▸ hx)⟩

section Seven

variable {W S : Finset V} {n : ℕ} {r : Finset E →₀ R} (hr : supp R (matchingFaces ρ S) n r)
  (hbr : bd R r = 0) {a : Fin 7 → V} (ha : Function.Injective a) (hW : ∀ i, a i ∈ W ∧ a i ∉ S)
  (hS : S ⊆ W)

variable (ρ) in
/-- The product `(ab - ac) * (de - df) * r`. -/
def twoTriples (r : Finset E →₀ R) (a b c d e f : V) : Finset E →₀ R :=
  cone R (pairEdge ρ a b) (cone R (pairEdge ρ d e) r - cone R (pairEdge ρ d f) r) -
    cone R (pairEdge ρ a c) (cone R (pairEdge ρ d e) r - cone R (pairEdge ρ d f) r)

theorem twoTriples_swap (a b c d e f : V) :
    twoTriples ρ r a b c d e f = -twoTriples ρ r d e f a b c := by
  simp only [twoTriples, map_sub, cone_cone R (pairEdge ρ d e), cone_cone R (pairEdge ρ d f)]
  abel

/-- The face with the edges `{a i, a j}`, `{a k, a l}`, `{a m, a n}` joined with the chain `r`. -/
def threeEdges (ρ : E ≃ Finset V) (r : Finset E →₀ R) (a : Fin 7 → V) (i j k l m n : Fin 7) :
    Finset E →₀ R :=
  cone R (pairEdge ρ (a i) (a j)) (cone R (pairEdge ρ (a k) (a l))
    (cone R (pairEdge ρ (a m) (a n)) r))

include hr ha hW hS in
theorem supp_threeEdges (i j k l m q : Fin 7) (h : [i, j, k, l, m, q].Nodup := by decide) :
    supp R (matchingFaces ρ W) (n + 3) (threeEdges ρ r a i j k l m q) :=
  supp_cone_cone_cone hr (h.map ha) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (show x ∈ [i, j, k, l, m, q].map a from hx)
    exact hW i) hS

include hbr in
theorem bd_threeEdges (i j k l m n : Fin 7) : bd R (threeEdges ρ r a i j k l m n) =
    cone R (pairEdge ρ (a k) (a l)) (cone R (pairEdge ρ (a m) (a n)) r) -
      cone R (pairEdge ρ (a i) (a j)) (cone R (pairEdge ρ (a m) (a n)) r) +
      cone R (pairEdge ρ (a i) (a j)) (cone R (pairEdge ρ (a k) (a l)) r) :=
  bd_cone_cone_cone _ _ _ hbr

include hr hbr ha hW hS

/-- Two triples and a seventh vertex: exchanging the first two elements. -/
theorem exists_bd_twoTriples_zero_one : ∃ y, supp R (matchingFaces ρ W) (n + 3) y ∧
    bd R y = twoTriples ρ r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) +
      twoTriples ρ r (a 1) (a 0) (a 2) (a 3) (a 4) (a 5) := by
  refine ⟨
    threeEdges ρ r a 0 1 2 4 3 5 + threeEdges ρ r a 0 1 2 5 4 6 + threeEdges ρ r a 0 1 3 4 5 6 +
    threeEdges ρ r a 0 2 1 6 3 4 + threeEdges ρ r a 0 3 1 2 4 6 + threeEdges ρ r a 0 3 1 6 2 4 +
    threeEdges ρ r a 0 3 2 4 5 6 + threeEdges ρ r a 1 2 3 5 4 6 + threeEdges ρ r a 1 6 2 5 3 4 -
    threeEdges ρ r a 0 1 2 4 5 6 - threeEdges ρ r a 0 1 2 5 3 4 - threeEdges ρ r a 0 1 3 5 4 6 -
    threeEdges ρ r a 0 2 1 6 3 5 - threeEdges ρ r a 0 3 1 2 5 6 - threeEdges ρ r a 0 3 1 6 2 5 -
    threeEdges ρ r a 0 3 2 5 4 6 - threeEdges ρ r a 1 2 3 4 5 6 - threeEdges ρ r a 1 6 2 4 3 5,
    ?_, ?_⟩
  · repeat' first
      | refine Submodule.add_mem _ ?_ ?_
      | refine Submodule.sub_mem _ ?_ ?_
    all_goals exact supp_threeEdges hr ha hW hS _ _ _ _ _ _
  · simp only [map_add, map_sub, bd_threeEdges hbr, twoTriples,
      pairEdge_comm (a 1) (a 0)]
    abel

/-- Two triples and a seventh vertex: exchanging the third and the fourth element. -/
theorem exists_bd_twoTriples_two_three : ∃ y, supp R (matchingFaces ρ W) (n + 3) y ∧
    bd R y = twoTriples ρ r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) +
      twoTriples ρ r (a 0) (a 1) (a 3) (a 2) (a 4) (a 5) := by
  refine ⟨
    threeEdges ρ r a 0 1 2 4 3 5 + threeEdges ρ r a 0 2 1 6 3 4 + threeEdges ρ r a 0 3 1 6 2 4 +
    threeEdges ρ r a 1 6 2 5 3 4 - threeEdges ρ r a 0 1 2 5 3 4 - threeEdges ρ r a 0 2 1 6 3 5 -
    threeEdges ρ r a 0 3 1 6 2 5 - threeEdges ρ r a 1 6 2 4 3 5,
    ?_, ?_⟩
  · repeat' first
      | refine Submodule.add_mem _ ?_ ?_
      | refine Submodule.sub_mem _ ?_ ?_
    all_goals exact supp_threeEdges hr ha hW hS _ _ _ _ _ _
  · simp only [map_add, map_sub, bd_threeEdges hbr, twoTriples]
    abel

/-- Two triples and a seventh vertex: exchanging the sixth and the seventh element. -/
theorem exists_bd_twoTriples_five_six : ∃ y, supp R (matchingFaces ρ W) (n + 3) y ∧
    bd R y = twoTriples ρ r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) +
      twoTriples ρ r (a 0) (a 1) (a 2) (a 3) (a 4) (a 6) := by
  refine ⟨
    threeEdges ρ r a 0 1 2 5 3 6 + threeEdges ρ r a 0 1 2 6 3 5 + threeEdges ρ r a 0 2 1 5 3 4 +
    threeEdges ρ r a 0 2 1 6 3 4 + threeEdges ρ r a 0 4 1 5 3 6 + threeEdges ρ r a 0 4 1 6 3 5 +
    threeEdges ρ r a 1 5 2 6 3 4 + threeEdges ρ r a 1 6 2 5 3 4 - threeEdges ρ r a 0 1 2 5 3 4 -
    threeEdges ρ r a 0 1 2 6 3 4 - threeEdges ρ r a 0 2 1 5 3 6 - threeEdges ρ r a 0 2 1 6 3 5 -
    threeEdges ρ r a 0 4 1 5 2 6 - threeEdges ρ r a 0 4 1 6 2 5 - threeEdges ρ r a 0 4 2 5 3 6 -
    threeEdges ρ r a 0 4 2 6 3 5,
    ?_, ?_⟩
  · repeat' first
      | refine Submodule.add_mem _ ?_ ?_
      | refine Submodule.sub_mem _ ?_ ?_
    all_goals exact supp_threeEdges hr ha hW hS _ _ _ _ _ _
  · simp only [map_add, map_sub, bd_threeEdges hbr, twoTriples]
    abel

end Seven

theorem tripleCycle_eq_twoTriples (a b c d e f : V) (l : List V) :
    tripleCycle ρ R (a :: b :: c :: d :: e :: f :: l) =
      twoTriples ρ (tripleCycle ρ R l) a b c d e f := by
  simp only [tripleCycle_cons, twoTriples]

theorem exists_bd_twoTriples {W : Finset V} {m : ℕ} {a b c d e f g : V} {l : List V}
    (h : (a :: b :: c :: d :: e :: f :: g :: l).Nodup) (hl : l.length = 3 * m)
    (hW : ∀ x ∈ a :: b :: c :: d :: e :: f :: g :: l, x ∈ W) :
    (∃ y, supp R (matchingFaces ρ W) (m + 3) y ∧ bd R y =
      twoTriples ρ (tripleCycle ρ R l) a b c d e f +
        twoTriples ρ (tripleCycle ρ R l) b a c d e f) ∧
    (∃ y, supp R (matchingFaces ρ W) (m + 3) y ∧ bd R y =
      twoTriples ρ (tripleCycle ρ R l) a b c d e f +
        twoTriples ρ (tripleCycle ρ R l) a b d c e f) ∧
    ∃ y, supp R (matchingFaces ρ W) (m + 3) y ∧ bd R y =
      twoTriples ρ (tripleCycle ρ R l) a b c d e f +
        twoTriples ρ (tripleCycle ρ R l) a b c d e g := by
  obtain ⟨p, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : ∃ p : Fin 7 → V, p 0 = a ∧ p 1 = b ∧ p 2 = c ∧
      p 3 = d ∧ p 4 = e ∧ p 5 = f ∧ p 6 = g :=
    ⟨![a, b, c, d, e, f, g], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h' : (List.ofFn p ++ l).Nodup := by simpa [List.ofFn_succ] using h
  have hW' : ∀ x ∈ List.ofFn p ++ l, x ∈ W := fun x hx =>
    hW x (by simpa [List.ofFn_succ, or_assoc] using hx)
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h'
  have hmem : ∀ i, p i ∈ List.ofFn p := fun i => List.mem_ofFn.2 ⟨i, rfl⟩
  have hWS : ∀ i, p i ∈ W ∧ p i ∉ l.toFinset :=
    fun i => ⟨hW' _ (List.mem_append_left l (hmem i)), fun h => h3 _ (hmem i) _
      (List.mem_toFinset.1 h) rfl⟩
  have hS : l.toFinset ⊆ W := fun x hx =>
    hW' x (List.mem_append_right _ (List.mem_toFinset.1 hx))
  have hr : supp R (matchingFaces ρ l.toFinset) m (tripleCycle ρ R l) :=
    supp_tripleCycle (r := 0) h2 hl (by omega) fun x hx => List.mem_toFinset.2 hx
  have ha := List.nodup_ofFn.1 h1
  exact ⟨exists_bd_twoTriples_zero_one hr (bd_tripleCycle l) ha hWS hS,
    exists_bd_twoTriples_two_three hr (bd_tripleCycle l) ha hWS hS,
    exists_bd_twoTriples_five_six hr (bd_tripleCycle l) ha hWS hS⟩

/-- **Exchanging two adjacent elements of a list** with `3 m + 1 ≥ 7` different elements replaces
the homology class of its cycle by the negative. -/
theorem exists_bd_eq_tripleCycle_add {W : Finset V} {m : ℕ} (hm : 2 ≤ m) {l₁ l₂ : List V} {u v : V}
    (hl : (l₁ ++ u :: v :: l₂).Nodup) (hlen : (l₁ ++ u :: v :: l₂).length = 3 * m + 1)
    (hW : ∀ x ∈ l₁ ++ u :: v :: l₂, x ∈ W) :
    ∃ y, supp R (matchingFaces ρ W) (m + 1) y ∧
      bd R y = tripleCycle ρ R (l₁ ++ u :: v :: l₂) + tripleCycle ρ R (l₁ ++ v :: u :: l₂) := by
  -- a list with a remainder of one element
  have split : ∀ {k : ℕ} {l : List V}, l.length = 3 * k + 1 →
      ∃ g l', l = l' ++ [g] ∧ l'.length = 3 * k := by
    intro k l hl
    have hne : l ≠ [] := by rintro rfl; simp at hl
    exact ⟨l.getLast hne, l.dropLast, (List.dropLast_append_getLast hne).symm, by simp [hl]⟩
  -- the elements of a list with six and one distinguished members
  have perm : ∀ (a b c d e f g : V) (l' : List V),
      (a :: b :: c :: d :: e :: f :: (l' ++ [g])).Perm (a :: b :: c :: d :: e :: f :: g :: l') := by
    intro a b c d e f g l'
    simp
  -- the exchange inside the first block follows from `(ab - ac) = -(ac - ab)`
  have zero : ∀ a b c : V, ∀ l, tripleCycle ρ R (a :: b :: c :: l) +
      tripleCycle ρ R (a :: c :: b :: l) = 0 := by
    intro a b c l
    simp only [tripleCycle_cons]
    abel
  match l₁, m, hm with
  | [], m + 2, _ =>
    match l₂, hlen with
    | c :: d :: e :: f :: l, hlen =>
      obtain ⟨g, l', rfl, hl'⟩ := split (k := m) (l := l) (by simp at hlen; omega)
      obtain ⟨⟨y, hy, hby⟩, -⟩ := exists_bd_twoTriples (ρ := ρ) (R := R) (W := W)
        ((perm u v c d e f g l').nodup_iff.1 hl) hl' fun x hx =>
          hW x ((perm u v c d e f g l').mem_iff.2 hx)
      refine ⟨y, hy, ?_⟩
      simpa only [List.nil_append, tripleCycle_eq_twoTriples,
        tripleCycle_append_singleton hl'] using hby
  | [a], m, _ => exact ⟨0, Submodule.zero_mem _, by
      rw [map_zero]; exact (zero a u v l₂).symm⟩
  | [a, b], m + 2, _ =>
    match l₂, hlen with
    | e :: f :: l, hlen =>
      obtain ⟨g, l', rfl, hl'⟩ := split (k := m) (l := l) (by simp at hlen; omega)
      obtain ⟨-, ⟨y, hy, hby⟩, -⟩ := exists_bd_twoTriples (ρ := ρ) (R := R) (W := W)
        ((perm a b u v e f g l').nodup_iff.1 hl) hl' fun x hx =>
          hW x ((perm a b u v e f g l').mem_iff.2 hx)
      refine ⟨y, hy, ?_⟩
      simpa only [List.cons_append, List.nil_append, tripleCycle_eq_twoTriples,
        tripleCycle_append_singleton hl'] using hby
  | a :: b :: c :: l₁, 2, _ =>
    match l₁, l₂, hlen with
    | [], [f, g], _ =>
      have hp : (u :: v :: f :: a :: b :: c :: g :: []).Perm
          (a :: b :: c :: u :: v :: f :: g :: []) := by
        simpa using (List.perm_append_comm (l₁ := [u, v, f]) (l₂ := [a, b, c])).append_right [g]
      obtain ⟨⟨y, hy, hby⟩, -⟩ := exists_bd_twoTriples (ρ := ρ) (R := R) (W := W) (m := 0)
        (hp.nodup_iff.2 hl) rfl fun x hx => hW x (hp.mem_iff.1 hx)
      refine ⟨-y, Submodule.neg_mem _ hy, ?_⟩
      have h1 : ∀ x : V, tripleCycle ρ R [x] = tripleCycle ρ R [] := by simp
      simp only [List.cons_append, List.nil_append, tripleCycle_eq_twoTriples, h1]
      rw [map_neg, hby, twoTriples_swap u v f, twoTriples_swap v u f]
      abel
    | [d], [g], _ =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have := zero d u v [g]
      simp only [List.cons_append, List.nil_append]
      rw [tripleCycle_cons a b c, tripleCycle_cons a b c, eq_neg_of_add_eq_zero_left this]
      simp only [map_neg, map_zero]
      abel
    | [d, e], [], _ =>
      obtain ⟨-, -, y, hy, hby⟩ := exists_bd_twoTriples (ρ := ρ) (R := R) (W := W) (m := 0)
        (l := []) hl rfl hW
      refine ⟨y, hy, ?_⟩
      have h1 : ∀ x : V, tripleCycle ρ R [x] = tripleCycle ρ R [] := by simp
      simpa only [List.cons_append, List.nil_append, tripleCycle_eq_twoTriples, h1] using hby
    | _ :: _ :: _ :: _, _, h =>
      simp only [List.cons_append, List.length_cons, List.length_append] at h; omega
  | a :: b :: c :: l₁, m + 3, _ =>
    simp only [List.cons_append, List.nodup_cons, List.length_cons] at hl hlen
    obtain ⟨ha, hb, hc, hl⟩ := hl
    have hW' : ∀ x ∈ l₁ ++ u :: v :: l₂, x ∈ W := fun x hx => hW x (by simp [-List.mem_append, hx])
    obtain ⟨y, hy, hby⟩ := exists_bd_eq_tripleCycle_add (W := (l₁ ++ u :: v :: l₂).toFinset)
      (m := m + 2) (by omega) hl (by omega) fun x hx => List.mem_toFinset.2 hx
    have hsub : ∀ {i j : V}, i ∉ l₁ ++ u :: v :: l₂ → j ∉ l₁ ++ u :: v :: l₂ →
        (l₁ ++ u :: v :: l₂).toFinset ⊆ W \ {i, j} := by
      intro i j hi hj x hx
      have hx := List.mem_toFinset.1 hx
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨hW' x hx, fun h => hi (h ▸ hx), fun h => hj (h ▸ hx)⟩
    simp only [List.mem_cons, not_or] at ha hb
    refine ⟨-(cone R (pairEdge ρ a b) y - cone R (pairEdge ρ a c) y), Submodule.neg_mem _
      (Submodule.sub_mem _ (supp_cone ha.1 (hW a (by simp)) (hW b (by simp))
        (supp_matchingFaces_mono (hsub ha.2.2 hb.2) hy))
      (supp_cone ha.2.1 (hW a (by simp)) (hW c (by simp))
        (supp_matchingFaces_mono (hsub ha.2.2 hc) hy))), ?_⟩
    simp only [List.cons_append, tripleCycle_cons, map_neg, map_sub, bd_cone_eq, hby, map_add]
    abel
termination_by m

end TopComb.GraphComplexes
