module

public import TopComb.AcyclicCat.LexFunctor
public import TopComb.Trisp.ProductRealization

/-!
# The join of two simplices and the product of two linear orders

Let `M` and `N` be finite linear orders with greatest elements. The order complex of the poset
`M × N` without its greatest element is homeomorphic to a simplex whose vertices are the elements of
`M` and of `N` other than the greatest ones: a pair `(m, n)` of such elements is sent to the
midpoint of `m` and `n`, a pair `(m, ⊤)` is sent to `m`, a pair `(⊤, n)` is sent to `n`, and the map
is linear on simplices (`TopComb.Nerve.bijective_affineMapMk_partialMidpoint`). This is the local
form of the subdivision of a join by the order complex of a product of two posets.

## References

* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.23.
-/

@[expose] public noncomputable section

open Convexity TopComb.AcyclicCat

namespace TopComb.Nerve

/-- The midpoint of two vertices, one of which may be absent. If only one vertex is present, then it
is this vertex. -/
def partialMidpoint {T : Type*} : (a b : Option T) → a ≠ none ∨ b ≠ none → StdSimplex ℝ T
  | some x, some y, _ => edgeMidpoint x y
  | some x, none, _ => StdSimplex.single x
  | none, some y, _ => StdSimplex.single y
  | none, none, h => (h.elim (· rfl) (· rfl)).elim

theorem map_partialMidpoint {T T' : Type*} (f : T → T') (a b : Option T) (h : a ≠ none ∨ b ≠ none)
    (h' : a.map f ≠ none ∨ b.map f ≠ none) :
    (partialMidpoint a b h).map f = partialMidpoint (a.map f) (b.map f) h' :=
  match a, b, h with
  | some _, some _, _ => map_edgeMidpoint _ _ _
  | some _, none, _ => StdSimplex.map_single _ _
  | none, some _, _ => StdSimplex.map_single _ _
  | none, none, h => (h.elim (· rfl) (· rfl)).elim

/-- The number of the vertices that are present. -/
def presentCount {T : Type*} (a b : Option T) : ℝ :=
  (if a = none then 0 else 1) + if b = none then 0 else 1

open Classical in
theorem weights_partialMidpoint {T : Type*} (a b : Option T) (h : a ≠ none ∨ b ≠ none) (x : T) :
    (partialMidpoint a b h).weights x = (presentCount a b)⁻¹ *
      ((if a = some x then 1 else 0) + if b = some x then 1 else 0) := by
  match a, b, h with
  | some y, some z, _ =>
    simp only [partialMidpoint, presentCount, weights_edgeMidpoint, Finsupp.add_apply,
      Finsupp.single_apply, Option.some.injEq, reduceCtorEq, ite_false]
    split_ifs <;> norm_num
  | some y, none, _ => simp [partialMidpoint, presentCount, Finsupp.single_apply]
  | none, some z, _ => simp [partialMidpoint, presentCount, Finsupp.single_apply]
  | none, none, h => exact (h.elim (· rfl) (· rfl)).elim

theorem presentCount_pos {T : Type*} {a b : Option T} (h : a ≠ none ∨ b ≠ none) :
    0 < presentCount a b := by
  rw [presentCount]
  split_ifs with h1 h2 h2
  · exact (h.elim (· h1) (· h2)).elim
  all_goals norm_num

theorem mapDomain_fst_apply_eq_sum {M N : Type*} [Fintype M] [Fintype N] (W : M × N →₀ ℝ) (i : M) :
    W.mapDomain Prod.fst i = ∑ j, W (i, j) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply,
    Fintype.sum_prod_type]
  simp [Finsupp.single_apply]

theorem mapDomain_snd_apply_eq_sum {M N : Type*} [Fintype M] [Fintype N] (W : M × N →₀ ℝ) (j : N) :
    W.mapDomain Prod.snd j = ∑ i, W (i, j) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply,
    Fintype.sum_prod_type]
  simp [Finsupp.single_apply]

section

variable {M N T : Type*} [PartialOrder M] [PartialOrder N]

/-- The pairs for which at least one of two partial maps `a : M → T` and `b : N → T` is defined. -/
abbrev PartialPairs (a : M → Option T) (b : N → Option T) : Type _ :=
  {p : M × N // a p.1 ≠ none ∨ b p.2 ≠ none}

/-- Two partial maps `a : M → T` and `b : N → T` that are defined on all elements but the greatest
ones and give a bijection from the disjoint union of their domains to `T`. -/
structure IsJoinDecomposition (a : M → Option T) (b : N → Option T) : Prop where
  /-- The only element of `M` without a value is the greatest one. -/
  exists_left : ∃ m, IsTop m ∧ ∀ m', a m' = none ↔ m' = m
  /-- The only element of `N` without a value is the greatest one. -/
  exists_right : ∃ n, IsTop n ∧ ∀ n', b n' = none ↔ n' = n
  /-- The first map is injective on its domain. -/
  injective_left {m m' : M} {x : T} : a m = some x → a m' = some x → m = m'
  /-- The second map is injective on its domain. -/
  injective_right {n n' : N} {x : T} : b n = some x → b n' = some x → n = n'
  /-- The values of the two maps are different. -/
  disjoint {m : M} {n : N} {x : T} : a m = some x → b n = some x → False
  /-- Every element is a value of one of the two maps. -/
  exists_eq (x : T) : (∃ m, a m = some x) ∨ ∃ n, b n = some x

variable {a : M → Option T} {b : N → Option T}

/-- The map from the vertices to the simplex on `T`. -/
def pairMidpoint (p : PartialPairs a b) : StdSimplex ℝ T := partialMidpoint (a p.1.1) (b p.1.2) p.2

section Marginals

variable [Fintype M] [Fintype N]

/-- Weights on `M × N` that vanish at the pair of the greatest elements and have a chain as support
have mass at `{⊤} × N` or at `M × {⊤}`, but not at both. -/
theorem marginal_eq_zero_or {U : M × N →₀ ℝ} (hc : IsChain (· ≤ ·) (U.support : Set (M × N)))
    {m : M} {n : N} (hm : IsTop m) (hn : IsTop n) (h0 : U (m, n) = 0) :
    (∑ j, U (m, j)) = 0 ∨ (∑ i, U (i, n)) = 0 := by
  by_contra! h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.2
  rcases hc.total (Finsupp.mem_support_iff.mpr hj) (Finsupp.mem_support_iff.mpr hi) with h1 | h1
  · obtain rfl : m = i := le_antisymm h1.1 (hm i)
    exact hi h0
  · obtain rfl : n = j := le_antisymm h1.2 (hn j)
    exact hj h0

open Classical in
/-- Nonnegative weights on `M × N` that vanish at the pair of the greatest elements and have a chain
as support are determined by their marginals at the elements other than the greatest ones. -/
theorem eq_of_marginals_eq {U V : M × N →₀ ℝ} (hU : ∀ q, 0 ≤ U q) (hV : ∀ q, 0 ≤ V q)
    (hUc : IsChain (· ≤ ·) (U.support : Set (M × N)))
    (hVc : IsChain (· ≤ ·) (V.support : Set (M × N))) {m : M} {n : N} (hm : IsTop m) (hn : IsTop n)
    (hU0 : U (m, n) = 0) (hV0 : V (m, n) = 0)
    (h1 : ∀ i ≠ m, (∑ j, U (i, j)) = ∑ j, V (i, j))
    (h2 : ∀ j ≠ n, (∑ i, U (i, j)) = ∑ i, V (i, j)) : U = V := by
  -- the total mass, computed in two ways
  have htot (W : M × N →₀ ℝ) : (∑ j, W (m, j)) + ∑ i ∈ Finset.univ.erase m, ∑ j, W (i, j) =
      (∑ i, W (i, n)) + ∑ j ∈ Finset.univ.erase n, ∑ i, W (i, j) := by
    rw [Finset.add_sum_erase _ (fun i => ∑ j, W (i, j)) (Finset.mem_univ m),
      Finset.add_sum_erase _ (fun j => ∑ i, W (i, j)) (Finset.mem_univ n), Finset.sum_comm]
  have e1 : (∑ i ∈ Finset.univ.erase m, ∑ j, U (i, j)) = ∑ i ∈ Finset.univ.erase m, ∑ j, V (i, j) :=
    Finset.sum_congr rfl fun i hi => h1 i (Finset.ne_of_mem_erase hi)
  have e2 : (∑ j ∈ Finset.univ.erase n, ∑ i, U (i, j)) = ∑ j ∈ Finset.univ.erase n, ∑ i, V (i, j) :=
    Finset.sum_congr rfl fun j hj => h2 j (Finset.ne_of_mem_erase hj)
  have tU := htot U
  have tV := htot V
  rw [e1, e2] at tU
  have pU1 : 0 ≤ ∑ j, U (m, j) := Finset.sum_nonneg fun _ _ => hU _
  have pU2 : 0 ≤ ∑ i, U (i, n) := Finset.sum_nonneg fun _ _ => hU _
  have pV1 : 0 ≤ ∑ j, V (m, j) := Finset.sum_nonneg fun _ _ => hV _
  have pV2 : 0 ≤ ∑ i, V (i, n) := Finset.sum_nonneg fun _ _ => hV _
  have key : (∑ j, U (m, j)) = (∑ j, V (m, j)) ∧ (∑ i, U (i, n)) = ∑ i, V (i, n) := by
    rcases marginal_eq_zero_or hUc hm hn hU0 with h | h <;>
      rcases marginal_eq_zero_or hVc hm hn hV0 with h' | h' <;>
      constructor <;> linarith
  refine Finsupp.eq_of_mapDomain_eq_of_isChain_support _ _ hU hV hUc hVc ?_ ?_
  · ext i
    rw [mapDomain_fst_apply_eq_sum, mapDomain_fst_apply_eq_sum]
    by_cases hi : i = m
    · exact hi ▸ key.1
    · exact h1 i hi
  · ext j
    rw [mapDomain_snd_apply_eq_sum, mapDomain_snd_apply_eq_sum]
    by_cases hj : j = n
    · exact hj ▸ key.2
    · exact h2 j hj

end Marginals

section Bijective

variable [Fintype M] [Fintype N]

open Classical in
/-- Weights on the pairs, divided by the number of the vertices that are present. -/
def dividedWeights (x : PartialPairs a b → ℝ) : M × N →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun q =>
    if h : a q.1 ≠ none ∨ b q.2 ≠ none then (presentCount (a q.1) (b q.2))⁻¹ * x ⟨q, h⟩ else 0

omit [PartialOrder M] [PartialOrder N] in
theorem dividedWeights_coe (x : PartialPairs a b → ℝ) (p : PartialPairs a b) :
    dividedWeights x p.1 = (presentCount (a p.1.1) (b p.1.2))⁻¹ * x p := dite_eq_left p.2

omit [PartialOrder M] [PartialOrder N] in
theorem dividedWeights_of_not (x : PartialPairs a b → ℝ) {q : M × N}
    (h : ¬(a q.1 ≠ none ∨ b q.2 ≠ none)) : dividedWeights x q = 0 := dite_eq_right h

omit [PartialOrder M] [PartialOrder N] in
theorem dividedWeights_nonneg {x : PartialPairs a b → ℝ} (hx : ∀ p, 0 ≤ x p) (q : M × N) :
    0 ≤ dividedWeights x q := by
  by_cases h : a q.1 ≠ none ∨ b q.2 ≠ none
  · rw [dividedWeights_coe x ⟨q, h⟩]
    exact mul_nonneg (inv_nonneg.mpr (presentCount_pos h).le) (hx _)
  · rw [dividedWeights_of_not x h]

theorem isChain_support_dividedWeights {x : PartialPairs a b →₀ ℝ}
    (hx : IsChain (· ≤ ·) (x.support : Set (PartialPairs a b))) :
    IsChain (· ≤ ·) ((dividedWeights x).support : Set (M × N)) := by
  have h (q : M × N) (hq : q ∈ (dividedWeights x).support) :
      ∃ h : a q.1 ≠ none ∨ b q.2 ≠ none, (⟨q, h⟩ : PartialPairs a b) ∈ x.support := by
    rw [Finsupp.mem_support_iff] at hq
    by_cases h : a q.1 ≠ none ∨ b q.2 ≠ none
    · refine ⟨h, Finsupp.mem_support_iff.mpr fun h0 => hq ?_⟩
      rw [dividedWeights_coe x ⟨q, h⟩, h0, mul_zero]
    · exact (hq (dividedWeights_of_not x h)).elim
  intro q hq q' hq' hne
  obtain ⟨h1, h1'⟩ := h q hq
  obtain ⟨h2, h2'⟩ := h q' hq'
  exact hx h1' h2' fun h => hne (congrArg Subtype.val h)

omit [PartialOrder M] [PartialOrder N] in
open Classical in
/-- The weights of the image of a point. -/
theorem weights_affineMapMk_pairMidpoint (x : StdSimplex ℝ (PartialPairs a b)) (t : T) :
    (StdSimplex.affineMapMk pairMidpoint x).weights t = ∑ q : M × N,
      dividedWeights x.weights q *
        ((if a q.1 = some t then 1 else 0) + if b q.2 = some t then 1 else 0) := by
  rw [StdSimplex.weights_affineMapMk_apply]
  have h1 (p : PartialPairs a b) : x.weights p * (pairMidpoint p).weights t =
      dividedWeights x.weights p.1 *
        ((if a p.1.1 = some t then 1 else 0) + if b p.1.2 = some t then 1 else 0) := by
    rw [pairMidpoint, weights_partialMidpoint, dividedWeights_coe]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p]
  refine (Finset.sum_subtype (Finset.univ.filter fun q : M × N => a q.1 ≠ none ∨ b q.2 ≠ none)
    (by simp) fun q => dividedWeights x.weights q *
      ((if a q.1 = some t then 1 else 0) + if b q.2 = some t then 1 else 0)).symm.trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
  rw [dividedWeights_of_not _ (by simpa using hq), zero_mul]

theorem weights_left (H : IsJoinDecomposition a b) (x : StdSimplex ℝ (PartialPairs a b)) {m : M}
    {t : T} (h : a m = some t) :
    (StdSimplex.affineMapMk pairMidpoint x).weights t = ∑ n, dividedWeights x.weights (m, n) := by
  classical
  rw [weights_affineMapMk_pairMidpoint, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single m (fun m' _ hm' => ?_) (by simp)).trans ?_
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [ite_eq_right fun h' => hm' (H.injective_left h' h), ite_eq_right fun h' => H.disjoint h h']
    simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [ite_eq_left h, ite_eq_right fun h' => H.disjoint h h']
    simp

theorem weights_right (H : IsJoinDecomposition a b) (x : StdSimplex ℝ (PartialPairs a b)) {n : N}
    {t : T} (h : b n = some t) :
    (StdSimplex.affineMapMk pairMidpoint x).weights t = ∑ m, dividedWeights x.weights (m, n) := by
  classical
  rw [weights_affineMapMk_pairMidpoint, Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_eq_single n (fun n' _ hn' => ?_) (by simp)).trans ?_
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [ite_eq_right fun h' => hn' (H.injective_right h' h), ite_eq_right fun h' => H.disjoint h' h]
    simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [ite_eq_left h, ite_eq_right fun h' => H.disjoint h' h]
    simp

theorem injective_affineMapMk_pairMidpoint (H : IsJoinDecomposition a b) :
    Function.Injective fun x : ChainPoint (PartialPairs a b) =>
      StdSimplex.affineMapMk pairMidpoint x.1 := by
  intro x y hxy
  have hxy : StdSimplex.affineMapMk pairMidpoint x.1 =
    StdSimplex.affineMapMk pairMidpoint y.1 := hxy
  obtain ⟨m, hm, hm'⟩ := H.exists_left
  obtain ⟨n, hn, hn'⟩ := H.exists_right
  have h0 (z : PartialPairs a b → ℝ) : dividedWeights z (m, n) = 0 :=
    dividedWeights_of_not z fun h => h.elim (· ((hm' m).2 rfl)) (· ((hn' n).2 rfl))
  have h := eq_of_marginals_eq (dividedWeights_nonneg x.1.nonneg) (dividedWeights_nonneg y.1.nonneg)
    (isChain_support_dividedWeights x.2) (isChain_support_dividedWeights y.2) hm hn (h0 _) (h0 _)
    (fun i hi => by
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp fun h => hi ((hm' i).1 h)
      rw [← weights_left H x.1 ht, ← weights_left H y.1 ht, hxy])
    fun j hj => by
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp fun h => hj ((hn' j).1 h)
      rw [← weights_right H x.1 ht, ← weights_right H y.1 ht, hxy]
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun p => ?_))
  have h1 := DFunLike.congr_fun h p.1
  rw [dividedWeights_coe, dividedWeights_coe] at h1
  exact mul_left_cancel₀ (inv_ne_zero (presentCount_pos p.2).ne') h1

end Bijective

end

section Surjective

open Classical in
/-- For every point of the simplex on `T`, the sums of its weights over the domains of the two
partial maps have the sum `1`. -/
theorem sum_add_sum_eq_one {M N T : Type*} [PartialOrder M] [PartialOrder N] [Fintype M]
    [Fintype N] [Fintype T] {a : M → Option T} {b : N → Option T} (H : IsJoinDecomposition a b)
    (z : StdSimplex ℝ T) : (∑ i, ∑ t, if a i = some t then z.weights t else 0) +
      ∑ j, ∑ t, (if b j = some t then z.weights t else 0) = 1 := by
  have h1 (t : T) : (∑ i, if a i = some t then z.weights t else 0) +
      (∑ j, if b j = some t then z.weights t else 0) = z.weights t := by
    rcases H.exists_eq t with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [Finset.sum_eq_single i (fun i' _ hi' => ite_eq_right fun h => hi' (H.injective_left h hi))
        (by simp), ite_eq_left hi, Finset.sum_eq_zero fun j _ =>
          ite_eq_right fun h => H.disjoint hi h, add_zero]
    · rw [Finset.sum_eq_single j
        (fun j' _ hj' => ite_eq_right fun h => hj' (H.injective_right h hj)) (by simp),
        ite_eq_left hj, Finset.sum_eq_zero fun i _ =>
          ite_eq_right fun h => H.disjoint h hj, zero_add]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset N)), ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun t _ => h1 t]
  exact (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans z.total

/-- A point of the simplex on a finite set that is given by nonnegative weights with positive
sum. -/
def normalizedPoint {M : Type*} [Fintype M] (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) :
    StdSimplex ℝ M where
  weights := Finsupp.equivFunOnFinite.symm fun i => (∑ i, w i)⁻¹ * w i
  nonneg i := mul_nonneg (inv_nonneg.mpr hs.le) (hw i)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'

variable {M N T : Type*} [LinearOrder M] [LinearOrder N] [Fintype M] [Fintype N]
  {a : M → Option T} {b : N → Option T}

open Classical in
theorem surjective_affineMapMk_pairMidpoint (H : IsJoinDecomposition a b) :
    Function.Surjective fun x : ChainPoint (PartialPairs a b) =>
      StdSimplex.affineMapMk pairMidpoint x.1 := by
  intro z
  have : Finite T := Finite.of_injective
    (fun t => (⟨some t, (H.exists_eq t).elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) fun ⟨j, hj⟩ =>
      ⟨.inr j, hj⟩⟩ : Set.range (Sum.elim a b)))
    fun t t' h => Option.some.inj (congrArg Subtype.val h)
  have := Fintype.ofFinite T
  obtain ⟨m, hm, hm'⟩ := H.exists_left
  obtain ⟨n, hn, hn'⟩ := H.exists_right
  -- the required marginals away from the greatest elements
  let f : M → ℝ := fun i => ∑ t, if a i = some t then z.weights t else 0
  let g : N → ℝ := fun j => ∑ t, if b j = some t then z.weights t else 0
  have hf (i : M) : 0 ≤ f i := Finset.sum_nonneg fun t _ => by
    split_ifs; exacts [z.nonneg t, le_rfl]
  have hg (j : N) : 0 ≤ g j := Finset.sum_nonneg fun t _ => by
    split_ifs; exacts [z.nonneg t, le_rfl]
  have hfm : f m = 0 := Finset.sum_eq_zero fun t _ => by simp [(hm' m).2 rfl]
  have hgn : g n = 0 := Finset.sum_eq_zero fun t _ => by simp [(hn' n).2 rfl]
  have hAB : (∑ i, f i) + ∑ j, g j = 1 := sum_add_sum_eq_one H z
  -- the common mass of the two marginals
  let c : ℝ := max (∑ i, f i) (∑ j, g j)
  have hc : 0 < c := by
    by_contra! h
    linarith [le_max_left (∑ i, f i) (∑ j, g j), le_max_right (∑ i, f i) (∑ j, g j)]
  let f' : M → ℝ := fun i => f i + if i = m then c - ∑ i, f i else 0
  let g' : N → ℝ := fun j => g j + if j = n then c - ∑ j, g j else 0
  have hf' : ∑ i, f' i = c := by simp [f', Finset.sum_add_distrib]
  have hg' : ∑ j, g' j = c := by simp [g', Finset.sum_add_distrib]
  have hf0 (i : M) : 0 ≤ f' i := add_nonneg (hf i) (by
    split_ifs; exacts [sub_nonneg.mpr (le_max_left _ _), le_rfl])
  have hg0 (j : N) : 0 ≤ g' j := add_nonneg (hg j) (by
    split_ifs; exacts [sub_nonneg.mpr (le_max_right _ _), le_rfl])
  obtain ⟨u, hu⟩ := (chainPointProj_bijective M N).2
    (normalizedPoint f' hf0 (hf' ▸ hc), normalizedPoint g' hg0 (hg' ▸ hc))
  have hu1 (i : M) : c * ∑ j, u.1.weights (i, j) = f' i := by
    have h1 : u.1.weights.mapDomain Prod.fst i = (∑ i, f' i)⁻¹ * f' i :=
      congrArg (fun p => p.1.weights i) hu
    rw [← mapDomain_fst_apply_eq_sum, h1, hf', mul_inv_cancel_left₀ hc.ne']
  have hu2 (j : N) : c * ∑ i, u.1.weights (i, j) = g' j := by
    have h1 : u.1.weights.mapDomain Prod.snd j = (∑ j, g' j)⁻¹ * g' j :=
      congrArg (fun p => p.2.weights j) hu
    rw [← mapDomain_snd_apply_eq_sum, h1, hg', mul_inv_cancel_left₀ hc.ne']
  have hafi (i : M) : (if a i = none then 0 else f' i) = f i := by
    by_cases h : i = m
    · rw [ite_eq_left ((hm' i).2 h), h, hfm]
    · rw [ite_eq_right fun h' => h ((hm' i).1 h')]
      simp [f', h]
  have hbgj (j : N) : (if b j = none then 0 else g' j) = g j := by
    by_cases h : j = n
    · rw [ite_eq_left ((hn' j).2 h), h, hgn]
    · rw [ite_eq_right fun h' => h ((hn' j).1 h')]
      simp [g', h]
  -- the weights of the preimage
  let w : PartialPairs a b → ℝ := fun p => presentCount (a p.1.1) (b p.1.2) * (c * u.1.weights p.1)
  have hw : ∑ p, w p = 1 := by
    have h1 : ∑ p, w p = ∑ q : M × N, presentCount (a q.1) (b q.2) * (c * u.1.weights q) := by
      refine (Finset.sum_subtype
        (Finset.univ.filter fun q : M × N => a q.1 ≠ none ∨ b q.2 ≠ none) (by simp)
        fun q => presentCount (a q.1) (b q.2) * (c * u.1.weights q)).symm.trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
      have hq' : a q.1 = none ∧ b q.2 = none := by simpa using hq
      simp [presentCount, hq'.1, hq'.2]
    have h2 : ∑ q : M × N, presentCount (a q.1) (b q.2) * (c * u.1.weights q) =
        (∑ i, if a i = none then 0 else f' i) + ∑ j, if b j = none then 0 else g' j := by
      simp only [presentCount, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hu1]
        by_cases h : a i = none <;> simp [h, Finset.mul_sum]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hu2]
        by_cases h : b j = none <;> simp [h, Finset.mul_sum]
    rw [h1, h2, Finset.sum_congr rfl fun i _ => hafi i, Finset.sum_congr rfl fun j _ => hbgj j, hAB]
  let x : StdSimplex ℝ (PartialPairs a b) :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun p => mul_nonneg (presentCount_pos p.2).le (mul_nonneg hc.le (u.1.nonneg _))
      total := (Finsupp.sum_fintype _ _ fun _ => rfl).trans hw }
  have hx : IsChain (· ≤ ·) (x.weights.support : Set (PartialPairs a b)) := by
    have h (p : PartialPairs a b) (hp : p ∈ x.weights.support) : p.1 ∈ u.1.weights.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0
      refine hp ?_
      change presentCount _ _ * (c * u.1.weights p.1) = 0
      rw [h0, mul_zero, mul_zero]
    exact fun p hp q hq hpq => u.2 (h p hp) (h q hq) fun h' => hpq (Subtype.ext h')
  have hdiv (q : M × N) (hq : a q.1 ≠ none ∨ b q.2 ≠ none) :
      dividedWeights x.weights q = c * u.1.weights q := by
    rw [dividedWeights_coe x.weights ⟨q, hq⟩]
    exact inv_mul_cancel_left₀ (presentCount_pos hq).ne' _
  refine ⟨⟨x, hx⟩, StdSimplex.ext (Finsupp.ext fun t => ?_)⟩
  rcases H.exists_eq t with ⟨i, hi⟩ | ⟨j, hj⟩
  · refine (weights_left H x hi).trans ?_
    rw [Finset.sum_congr rfl fun j _ => hdiv (i, j) (.inl (by simp [hi])), ← Finset.mul_sum, hu1,
      ← ite_eq_right (t := (0 : ℝ)) (e := f' i) (show ¬ a i = none by simp [hi]), hafi]
    simp [f, hi]
  · refine (weights_right H x hj).trans ?_
    rw [Finset.sum_congr rfl fun i _ => hdiv (i, j) (.inr (by simp [hj])), ← Finset.mul_sum, hu2,
      ← ite_eq_right (t := (0 : ℝ)) (e := g' j) (show ¬ b j = none by simp [hj]), hbgj]
    simp [g, hj]

end Surjective

/-- **The join of two simplices as the order complex of a product.** Let `M` and `N` be finite
linear orders with greatest elements, and let `T` be the disjoint union of the sets of the other
elements of `M` and `N`. The map that sends a pair of elements of `M × N` other than the pair of the
greatest elements to the midpoint of its members in `T` extends to a bijection from the order
complex of the poset of these pairs to the simplex on `T`. -/
theorem bijective_affineMapMk_pairMidpoint {M N T : Type*} [LinearOrder M] [LinearOrder N]
    [Finite M] [Finite N] {a : M → Option T} {b : N → Option T} (H : IsJoinDecomposition a b) :
    Function.Bijective fun x : ChainPoint (PartialPairs a b) =>
      StdSimplex.affineMapMk pairMidpoint x.1 := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  exact ⟨injective_affineMapMk_pairMidpoint H, surjective_affineMapMk_pairMidpoint H⟩

theorem partialMidpoint_congr {T : Type*} {a a' b b' : Option T} (ha : a = a') (hb : b = b')
    (h : a ≠ none ∨ b ≠ none) (h' : a' ≠ none ∨ b' ≠ none) :
    partialMidpoint a b h = partialMidpoint a' b' h' := by
  subst ha hb
  rfl

theorem partialMidpoint_ne_zero {T : Type*} {a b : Option T} (h : a ≠ none ∨ b ≠ none) {x : T}
    (hx : a = some x ∨ b = some x) : (partialMidpoint a b h).weights x ≠ 0 := by
  classical
  rw [weights_partialMidpoint]
  refine mul_ne_zero (inv_ne_zero (presentCount_pos h).ne') ?_
  rcases hx with hx | hx <;> rw [ite_eq_left hx] <;> split_ifs <;> norm_num

end TopComb.Nerve
