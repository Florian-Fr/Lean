module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TopComb.IdealBoundary.Horofunctions
public import TopComb.QuasiIsometries.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Busemann boundary of a free group

Let `F` be the free group on a finite set `α`, with the word metric of the generators `α`. The
distance of `g` and `h` is the length of the reduced word of `g⁻¹ h`.

* `InfiniteWord α`: the infinite reduced words `w₀ w₁ w₂ …` in the generators and their inverses,
  with the topology of the product.
* `wordHorofunction w`: the limit of the normalized distance functions of the prefixes of the word
  `w`; the value at `g` is `d(w₀ … wₙ₋₁, g) - n` for all `n ≥ |g|`
  (`wordHorofunction_eq`).
* `infiniteWordHomeomorph`: **the Busemann boundary of a free group of finite rank is homeomorphic
  to the space of infinite reduced words**.

The main point is that the Cayley graph is a tree, in the form of `norm_inv_mul_append`: a word that
starts with the word `p` is separated by `p` from all elements of length at most `|p|`.

This answers a question in Exercise 5.3.31 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric Group Topology

namespace TopComb.IdealBoundary

variable {α : Type*}

/-! ### Distances and common prefixes -/

section Words

open FreeGroup hiding norm
open scoped Pointwise

theorem exists_common_prefix {β : Type*} (l₁ l₂ : List β) : ∃ c a b, l₁ = c ++ a ∧ l₂ = c ++ b ∧
    ∀ x ∈ a.head?, ∀ y ∈ b.head?, x ≠ y := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact ⟨[], [], l₂, rfl, rfl, by simp⟩
  | cons x l₁ ih =>
    rcases l₂ with _ | ⟨y, l₂⟩
    · exact ⟨[], x :: l₁, [], rfl, rfl, by simp⟩
    · by_cases h : x = y
      · obtain ⟨c, a, b, h1, h2, h3⟩ := ih l₂
        exact ⟨x :: c, a, b, by rw [h1, List.cons_append], by rw [h2, h, List.cons_append], h3⟩
      · exact ⟨[], x :: l₁, y :: l₂, rfl, rfl, by simpa using h⟩

variable [DecidableEq α]

private theorem isReduced_invRev {l : List (α × Bool)} (h : IsReduced l) :
    IsReduced (invRev l) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

/-- **The distance in a free group**: if `c` is the longest common prefix of the reduced words
`c a` and `c b`, then the distance is `|a| + |b|`. -/
theorem norm_inv_mul_of_prefix {c a b : List (α × Bool)} (ha : IsReduced (c ++ a))
    (hb : IsReduced (c ++ b)) (h : ∀ x ∈ a.head?, ∀ y ∈ b.head?, x ≠ y) :
    FreeGroup.norm ((mk (c ++ a))⁻¹ * mk (c ++ b)) = a.length + b.length := by
  have ha' : IsReduced a := ha.infix (List.suffix_append c a).isInfix
  have hb' : IsReduced b := hb.infix (List.suffix_append c b).isInfix
  have h1 : (mk (c ++ a))⁻¹ * mk (c ++ b) = mk (invRev a ++ b) := by
    rw [← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have h2 : IsReduced (invRev a ++ b) := by
    refine List.isChain_append.2 ⟨isReduced_invRev ha', hb', fun x hx y hy hxy => ?_⟩
    rcases a with _ | ⟨z, a⟩
    · simp [invRev] at hx
    · have h3 : x = (z.1, !z.2) := by simpa [invRev, eq_comm] using hx
      have h4 := h z rfl y hy
      subst h3
      have h5 : z.2 ≠ y.2 := fun h5 => h4 (Prod.ext hxy h5)
      change (!z.2) = y.2
      revert h5
      cases z.2 <;> cases y.2 <;> simp
  rw [h1, FreeGroup.norm, toWord_mk, h2.reduce_eq, List.length_append, invRev_length]

/-- **The tree property**: if the reduced word of `u` starts with `p`, and `g` has at most the
length of `p`, then the geodesic from `u` to `g` passes through `p`. -/
theorem norm_inv_mul_append {p q : List (α × Bool)} (h : IsReduced (p ++ q)) {g : FreeGroup α}
    (hg : FreeGroup.norm g ≤ p.length) :
    FreeGroup.norm ((mk (p ++ q))⁻¹ * g) = q.length + FreeGroup.norm ((mk p)⁻¹ * g) := by
  obtain ⟨c, a, b, h1, h2, h3⟩ := exists_common_prefix p g.toWord
  have hg' : g = mk (c ++ b) := by rw [← h2, mk_toWord]
  have hr : IsReduced (c ++ b) := h2 ▸ isReduced_toWord
  have hp : IsReduced p := h.infix (List.prefix_append p q).isInfix
  rw [FreeGroup.norm, h2, h1, List.length_append, List.length_append] at hg
  subst h1
  rw [hg', norm_inv_mul_of_prefix hp hr h3, List.append_assoc,
    norm_inv_mul_of_prefix (a := a ++ q) (by rwa [← List.append_assoc]) hr, List.length_append]
  · omega
  · rcases a with _ | ⟨x, a⟩
    · have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hg)
      simp [hb0]
    · simpa using h3

/-- The generators of a free group give the length of the reduced word. -/
theorem wordLength_range_of (g : FreeGroup α) :
    wordLength (range (FreeGroup.of : α → FreeGroup α)) g = FreeGroup.norm g := by
  apply le_antisymm
  · refine wordLength_le_of_mem_symmUnit_pow ?_
    have h (l : List (α × Bool)) :
        FreeGroup.mk l ∈ symmUnit (range (FreeGroup.of : α → FreeGroup α)) ^ l.length := by
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons x l ih =>
        rw [List.length_cons, pow_succ']
        refine Set.mem_mul.2 ⟨mk [x], ?_, _, ih, by rw [mul_mk]; rfl⟩
        obtain ⟨a, _ | _⟩ := x
        · exact mem_symmUnit_iff.2 (Or.inr (Or.inl ⟨a, by simp [FreeGroup.of, inv_mk, invRev]⟩))
        · exact mem_symmUnit_iff.2 (Or.inl ⟨a, rfl⟩)
    have h1 := h g.toWord
    rwa [mk_toWord] at h1
  · have h (k : ℕ) :
        ∀ g ∈ symmUnit (range (FreeGroup.of : α → FreeGroup α)) ^ k, FreeGroup.norm g ≤ k := by
      induction k with
      | zero =>
        intro g hg
        rw [pow_zero, Set.mem_one] at hg
        rw [hg, FreeGroup.norm_one]
      | succ k ih =>
        intro g hg
        rw [pow_succ] at hg
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hg
        have hy' : FreeGroup.norm y ≤ 1 := by
          rcases mem_symmUnit_iff.1 hy with ⟨a, rfl⟩ | ⟨a, ha⟩ | rfl
          · rw [norm_of]
          · rw [← norm_inv_eq, ← ha, norm_of]
          · rw [FreeGroup.norm_one]
            exact zero_le_one
        exact (norm_mul_le x y).trans (add_le_add (ih x hx) hy')
    exact h _ g (mem_symmUnit_pow_wordLength (FreeGroup.closure_range_of α) g)

end Words

/-! ### Infinite reduced words -/

variable (α) in
/-- The infinite reduced words in the generators and their inverses. -/
def InfiniteWord : Type _ :=
  {w : ℕ → α × Bool // ∀ n, (w n).1 = (w (n + 1)).1 → (w n).2 = (w (n + 1)).2}

namespace InfiniteWord

/-- The prefix with `n` letters. -/
def take (w : InfiniteWord α) (n : ℕ) : List (α × Bool) := List.ofFn fun i : Fin n => w.1 i

theorem length_take (w : InfiniteWord α) (n : ℕ) : (w.take n).length = n := List.length_ofFn

theorem getElem_take (w : InfiniteWord α) {n i : ℕ} (h : i < (w.take n).length) :
    (w.take n)[i] = w.1 i := List.getElem_ofFn h

theorem isReduced_take (w : InfiniteWord α) (n : ℕ) : FreeGroup.IsReduced (w.take n) := by
  refine List.isChain_iff_getElem.2 fun i hi => ?_
  rw [getElem_take, getElem_take]
  exact w.2 i

theorem take_append_drop (w : InfiniteWord α) {m n : ℕ} (h : m ≤ n) :
    w.take m ++ (w.take n).drop m = w.take n := by
  have h1 : w.take m = (w.take n).take m := by
    refine List.ext_getElem (by simp [length_take, h]) fun i h1 h2 => ?_
    rw [List.getElem_take, getElem_take, getElem_take]
  rw [h1, List.take_append_drop]

/-- The topology of the product `ℕ → α × Bool` of discrete spaces. -/
instance : TopologicalSpace (InfiniteWord α) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => α × Bool) fun _ => ⊥)

theorem isOpen_setOf_eq (w : InfiniteWord α) (n : ℕ) :
    IsOpen {w' : InfiniteWord α | ∀ i < n, w'.1 i = w.1 i} := by
  let : TopologicalSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  have hv : Continuous (Subtype.val : InfiniteWord α → ℕ → α × Bool) := continuous_induced_dom
  have h : {w' : InfiniteWord α | ∀ i < n, w'.1 i = w.1 i} =
      ⋂ i ∈ Finset.range n, (fun w' : InfiniteWord α => w'.1 i) ⁻¹' {w.1 i} := by
    ext
    simp
  rw [h]
  exact isOpen_biInter_finset fun i _ =>
    (isOpen_discrete _).preimage ((continuous_apply i).comp hv)

instance [Finite α] : CompactSpace (InfiniteWord α) := by
  let : TopologicalSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  have h : IsClosed
      {w : ℕ → α × Bool | ∀ n, (w n).1 = (w (n + 1)).1 → (w n).2 = (w (n + 1)).2} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun n => ?_
    have h1 : Continuous fun w : ℕ → α × Bool => (w n, w (n + 1)) := by fun_prop
    exact (isClosed_discrete {q : (α × Bool) × α × Bool | q.1.1 = q.2.1 → q.1.2 = q.2.2}).preimage
      h1
  exact isCompact_iff_compactSpace.1 h.isCompact

end InfiniteWord

/-! ### The Busemann boundary -/

variable (α) in
/-- The free group on `α` with the word metric of the generators. -/
abbrev FreeGroupSpace : Type _ := WithWordDist (range (FreeGroup.of : α → FreeGroup α))

instance : Fact (Subgroup.closure (range (FreeGroup.of : α → FreeGroup α)) = ⊤) :=
  ⟨FreeGroup.closure_range_of α⟩

namespace FreeGroupSpace

variable [DecidableEq α]

theorem dist_eq (g h : FreeGroupSpace α) : dist g h = (g.toGroup⁻¹ * h.toGroup).norm := by
  rw [dist_withWordDist, wordDist_def, wordLength_range_of]

/-- The element that is given by a word. -/
def ofWord (l : List (α × Bool)) : FreeGroupSpace α := .ofGroup (FreeGroup.mk l)

theorem ofWord_toWord (g : FreeGroupSpace α) : ofWord g.toGroup.toWord = g := by
  rw [ofWord, FreeGroup.mk_toWord, WithWordDist.ofGroup_toGroup]

/-- The length of the reduced word. -/
def length (g : FreeGroupSpace α) : ℕ := g.toGroup.norm

theorem dist_one (g : FreeGroupSpace α) : dist (.ofGroup 1) g = g.length := by
  rw [dist_eq, WithWordDist.toGroup_ofGroup, inv_one, one_mul, length]

theorem length_ofWord {l : List (α × Bool)} (h : FreeGroup.IsReduced l) :
    (ofWord l).length = l.length := by
  rw [length, ofWord, WithWordDist.toGroup_ofGroup, FreeGroup.norm, FreeGroup.toWord_mk,
    h.reduce_eq]

/-- The tree property for the distance. -/
theorem dist_ofWord_append {p q : List (α × Bool)} (h : FreeGroup.IsReduced (p ++ q))
    {g : FreeGroupSpace α} (hg : g.length ≤ p.length) :
    dist (ofWord (p ++ q)) g = q.length + dist (ofWord p) g := by
  rw [dist_eq, dist_eq, ofWord, ofWord, WithWordDist.toGroup_ofGroup, WithWordDist.toGroup_ofGroup,
    norm_inv_mul_append h hg, Nat.cast_add]

variable [Finite α]

instance : ProperSpace (FreeGroupSpace α) :=
  ⟨fun x r => (QuasiIsometries.finite_closedBall_withWordDist (finite_range _) x r).isCompact⟩

omit [Finite α] in
theorem exists_dist_eq (g : FreeGroupSpace α) (h : FreeGroupSpace α) (hgh : 1 ≤ dist g h) :
    ∃ z, dist g z = 1 ∧ dist z h = dist g h - 1 := by
  set u := g.toGroup⁻¹ * h.toGroup with hu
  rw [dist_eq, ← hu] at hgh ⊢
  rcases hl : u.toWord with _ | ⟨x, l⟩
  · rw [FreeGroup.norm, hl] at hgh
    norm_num at hgh
  have hr : FreeGroup.IsReduced (x :: l) := hl ▸ FreeGroup.isReduced_toWord
  have hu' : u = FreeGroup.mk [x] * FreeGroup.mk l := by
    rw [FreeGroup.mul_mk, List.singleton_append, ← hl, FreeGroup.mk_toWord]
  refine ⟨.ofGroup (g.toGroup * FreeGroup.mk [x]), ?_, ?_⟩
  · rw [dist_eq, WithWordDist.toGroup_ofGroup, inv_mul_cancel_left, FreeGroup.norm,
      FreeGroup.toWord_mk, (FreeGroup.IsReduced.singleton).reduce_eq, List.length_singleton,
      Nat.cast_one]
  · have h1 : (g.toGroup * FreeGroup.mk [x])⁻¹ * h.toGroup = FreeGroup.mk l := by
      rw [mul_inv_rev, mul_assoc, ← hu, hu', inv_mul_cancel_left]
    have h2 : FreeGroup.IsReduced l := hr.infix (List.suffix_cons x l).isInfix
    rw [dist_eq, WithWordDist.toGroup_ofGroup, h1, FreeGroup.norm, FreeGroup.norm, hl,
      FreeGroup.toWord_mk, h2.reduce_eq, List.length_cons]
    push_cast
    ring

omit [Finite α] in
instance : HasNearPoints (FreeGroupSpace α) := ⟨fun g => ⟨1, one_pos, exists_dist_eq g⟩⟩

omit [Finite α] in
/-- The prefixes of an infinite word give normalized distance functions that are eventually
constant at every point. -/
theorem dist_take_sub_eq (w : InfiniteWord α) (g : FreeGroupSpace α) {n : ℕ} (hn : g.length ≤ n) :
    dist (ofWord (w.take n)) g - n = dist (ofWord (w.take g.length)) g - g.length := by
  have h := w.take_append_drop hn
  have h1 := dist_ofWord_append (p := w.take g.length) (q := (w.take n).drop g.length)
    (by rw [h]; exact w.isReduced_take n) (g := g) (w.length_take _).ge
  rw [h, List.length_drop, w.length_take, Nat.cast_sub hn] at h1
  linarith

omit [Finite α] in
theorem normalizedDist_take (w : InfiniteWord α) (n : ℕ) (g : FreeGroupSpace α) :
    normalizedDist (.ofGroup 1) (ofWord (w.take n)) g = dist (ofWord (w.take n)) g - n := by
  rw [normalizedDist_apply, dist_comm (ofWord (w.take n)) (.ofGroup 1), dist_one,
    length_ofWord (w.isReduced_take n), w.length_take]

/-- **The function of an infinite reduced word**: the limit of the normalized distance functions of
its prefixes. -/
noncomputable def wordHorofunction (w : InfiniteWord α) : C(FreeGroupSpace α, ℝ) where
  toFun g := dist (ofWord (w.take g.length)) g - g.length
  continuous_toFun := by
    have h : LipschitzWith 1 fun g : FreeGroupSpace α =>
        dist (ofWord (w.take g.length)) g - g.length := LipschitzWith.of_dist_le_mul fun g h => by
      rw [← dist_take_sub_eq w g (le_max_left g.length h.length),
        ← dist_take_sub_eq w h (le_max_right g.length h.length), ← normalizedDist_take,
        ← normalizedDist_take]
      exact (lipschitzWith_normalizedDist _ _).dist_le_mul g h
    exact h.continuous

omit [Finite α] in
theorem wordHorofunction_eq (w : InfiniteWord α) {g : FreeGroupSpace α} {n : ℕ}
    (hn : g.length ≤ n) : wordHorofunction w g = dist (ofWord (w.take n)) g - n :=
  (dist_take_sub_eq w g hn).symm

theorem wordHorofunction_mem (w : InfiniteWord α) :
    wordHorofunction w ∈ busemannBoundary (.ofGroup 1 : FreeGroupSpace α) := by
  have h1 (g : FreeGroupSpace α) : ∀ᶠ n : ℕ in atTop,
      normalizedDist (.ofGroup 1) (ofWord (w.take n)) g = wordHorofunction w g := by
    filter_upwards [eventually_ge_atTop g.length] with n hn
    rw [normalizedDist_take, wordHorofunction_eq w hn]
  have h2 : LipschitzWith 1 (wordHorofunction w) := LipschitzWith.of_dist_le_mul fun p q => by
    obtain ⟨x, hx1, hx2⟩ := ((h1 p).and (h1 q)).exists
    rw [← hx1, ← hx2]
    exact (lipschitzWith_normalizedDist _ _).dist_le_mul p q
  refine mem_busemannBoundary_of_tendsto (l := atTop) (u := fun n : ℕ => ofWord (w.take n)) ?_
    ((tendsto_iff_forall_of_lipschitzWith (fun x => lipschitzWith_normalizedDist _ _) h2).2
      fun p => tendsto_const_nhds.congr' ((h1 p).mono fun _ h => h.symm))
  simp only [dist_one, length_ofWord (w.isReduced_take _), w.length_take]
  exact tendsto_natCast_atTop_atTop

omit [Finite α] in
/-- The only element of length `k` at which the normalized distance function of `u` has the value
`-k` is the prefix of `u`. -/
theorem eq_take_of_normalizedDist_eq {u z : FreeGroupSpace α} (hz : z.length ≤ u.length)
    (h : normalizedDist (.ofGroup 1) u z = -z.length) :
    z = ofWord (u.toGroup.toWord.take z.length) := by
  set l := u.toGroup.toWord with hl
  have hlen : l.length = u.length := rfl
  have h1 := dist_ofWord_append (p := l.take z.length) (q := l.drop z.length)
    (by rw [List.take_append_drop]; exact FreeGroup.isReduced_toWord) (g := z)
    (by rw [List.length_take, hlen, min_eq_left hz])
  rw [List.take_append_drop, hl, ofWord_toWord, ← hl, List.length_drop, hlen, Nat.cast_sub hz] at h1
  rw [normalizedDist_apply, dist_comm u (.ofGroup 1), dist_one] at h
  exact (dist_eq_zero.1 (by linarith)).symm

omit [Finite α] in
theorem normalizedDist_ofWord_take (u : FreeGroupSpace α) {k : ℕ} (hk : k ≤ u.length)
    {g : FreeGroupSpace α} (hg : g.length ≤ k) :
    normalizedDist (.ofGroup 1) u g = dist (ofWord (u.toGroup.toWord.take k)) g - k := by
  set l := u.toGroup.toWord with hl
  have hlen : l.length = u.length := rfl
  have h1 := dist_ofWord_append (p := l.take k) (q := l.drop k)
    (by rw [List.take_append_drop]; exact FreeGroup.isReduced_toWord) (g := g)
    (by rw [List.length_take, hlen, min_eq_left hk]; exact hg)
  rw [List.take_append_drop, hl, ofWord_toWord, ← hl, List.length_drop, hlen, Nat.cast_sub hk] at h1
  rw [normalizedDist_apply, dist_comm u (.ofGroup 1), dist_one, h1]
  ring

omit [Finite α] in
theorem wordHorofunction_injective :
    Function.Injective (wordHorofunction : InfiniteWord α → C(FreeGroupSpace α, ℝ)) := by
  intro w w' h
  have h1 (k : ℕ) : w.take k = w'.take k := by
    have h2 := DFunLike.congr_fun h (ofWord (w.take k))
    have h3 : (ofWord (w.take k)).length = k := by
      rw [length_ofWord (w.isReduced_take k), w.length_take]
    rw [wordHorofunction_eq w h3.le, wordHorofunction_eq w' h3.le, dist_self, zero_sub] at h2
    have h4 : ofWord (w'.take k) = ofWord (w.take k) := dist_eq_zero.1 (by linarith)
    have h5 := congrArg (fun g => g.toGroup.toWord) h4
    simp only [ofWord, WithWordDist.toGroup_ofGroup, FreeGroup.toWord_mk,
      (w.isReduced_take k).reduce_eq, (w'.isReduced_take k).reduce_eq] at h5
    exact h5.symm
  refine Subtype.ext (funext fun i => ?_)
  have h2 : i < (w.take (i + 1)).length := by rw [w.length_take]; exact i.lt_succ_self
  have h3 : i < (w'.take (i + 1)).length := by rw [w'.length_take]; exact i.lt_succ_self
  rw [← w.getElem_take h2, ← w'.getElem_take h3]
  simp only [h1]

/-- On a ball a function of the boundary agrees with the normalized distance function of a point
far away. -/
private theorem exists_forall_normalizedDist_eq {f : C(FreeGroupSpace α, ℝ)}
    (hf : f ∈ busemannBoundary (.ofGroup 1 : FreeGroupSpace α)) (k : ℕ) :
    ∃ u : FreeGroupSpace α, k ≤ u.length ∧
      ∀ g : FreeGroupSpace α, g.length ≤ k → normalizedDist (.ofGroup 1) u g = f g := by
  obtain ⟨u, hu, hf⟩ := mem_busemannBoundary_iff.1 hf
  simp only [dist_one] at hu
  have hint (v g : FreeGroupSpace α) :
      normalizedDist (.ofGroup 1) v g ∈ range ((↑) : ℤ → ℝ) := by
    rw [normalizedDist_apply, dist_eq, dist_eq]
    exact ⟨((v.toGroup⁻¹ * g.toGroup).norm : ℤ) - ((v.toGroup⁻¹ * 1).norm : ℤ), by push_cast; rfl⟩
  have h1 (g : FreeGroupSpace α) : ∀ᶠ n in atTop, normalizedDist (.ofGroup 1) (u n) g = f g := by
    have h2 : Tendsto (fun n => normalizedDist (.ofGroup 1) (u n) g) atTop (𝓝 (f g)) :=
      ((continuous_eval_const g).tendsto f).comp hf
    obtain ⟨m, hm⟩ : f g ∈ range ((↑) : ℤ → ℝ) :=
      Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h2 (.of_forall fun n => hint _ g)
    filter_upwards [Metric.tendsto_nhds.1 h2 1 one_pos] with n hn
    obtain ⟨m', hm'⟩ := hint (u n) g
    rw [← hm, ← hm', Int.dist_cast_real, Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hn
    have h3 : |m' - m| < 1 := by exact_mod_cast hn
    rw [← hm, ← hm', sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)]
  have hfin : {g : FreeGroupSpace α | g.length ≤ k}.Finite := by
    refine (QuasiIsometries.finite_closedBall_withWordDist (finite_range _)
      (.ofGroup 1 : FreeGroupSpace α) k).subset fun g hg => ?_
    rw [mem_closedBall, dist_comm, dist_one]
    exact_mod_cast hg
  have h4 := (hu.eventually_ge_atTop (k : ℝ)).and
    ((eventually_all_finite hfin).2 fun g _ => h1 g)
  obtain ⟨n, hn1, hn2⟩ := h4.exists
  exact ⟨u n, by exact_mod_cast hn1, hn2⟩

/-- **Every function in the Busemann boundary of a free group belongs to an infinite reduced
word.** -/
theorem exists_wordHorofunction_eq {f : C(FreeGroupSpace α, ℝ)}
    (hf : f ∈ busemannBoundary (.ofGroup 1 : FreeGroupSpace α)) : ∃ w, wordHorofunction w = f := by
  choose u hu1 hu2 using exists_forall_normalizedDist_eq hf
  set Z : ℕ → List (α × Bool) := fun k => (u k).toGroup.toWord.take k with hZ
  have hZlen (k : ℕ) : (Z k).length = k := by
    rw [hZ, List.length_take]
    exact min_eq_left (hu1 k)
  have hZred (k : ℕ) : FreeGroup.IsReduced (Z k) :=
    FreeGroup.isReduced_toWord.infix (List.take_prefix _ _).isInfix
  have hlenZ (k : ℕ) : (ofWord (Z k)).length = k := by rw [length_ofWord (hZred k), hZlen]
  have hfZ (k : ℕ) : f (ofWord (Z k)) = -k := by
    rw [← hu2 k _ (hlenZ k).le, normalizedDist_ofWord_take _ (hu1 k) (hlenZ k).le, dist_self,
      zero_sub]
  -- the words `Z k` are prefixes of each other
  have hpre {k m : ℕ} (hkm : k ≤ m) : Z k = (Z m).take k := by
    have h1 := eq_take_of_normalizedDist_eq (u := u m) (z := ofWord (Z k))
      (by rw [hlenZ]; exact hkm.trans (hu1 m)) (by rw [hu2 m _ (by rwa [hlenZ]), hfZ, hlenZ])
    rw [hlenZ] at h1
    have h2 := congrArg (fun g => g.toGroup.toWord) h1
    have h3 : FreeGroup.IsReduced ((u m).toGroup.toWord.take k) :=
      FreeGroup.isReduced_toWord.infix (List.take_prefix _ _).isInfix
    simp only [ofWord, WithWordDist.toGroup_ofGroup, FreeGroup.toWord_mk,
      (hZred k).reduce_eq, h3.reduce_eq] at h2
    rw [h2, hZ, List.take_take, min_eq_left hkm]
  have hlt (i : ℕ) : i < (Z (i + 1)).length := by rw [hZlen]; exact i.lt_succ_self
  have hget {i k : ℕ} (h : i < (Z k).length) : (Z (i + 1))[i]'(hlt i) = (Z k)[i] := by
    have h1 : i + 1 ≤ k := by rwa [hZlen] at h
    simp only [hpre h1, List.getElem_take]
  let w : InfiniteWord α := ⟨fun i => (Z (i + 1))[i]'(hlt i), fun i => by
    have h1 : i < (Z (i + 1 + 1)).length := by rw [hZlen]; omega
    have h2 := List.isChain_iff_getElem.1 (hZred (i + 1 + 1)) i (hlt (i + 1))
    rw [← hget h1] at h2
    exact h2⟩
  have hw (k : ℕ) : w.take k = Z k := by
    refine List.ext_getElem (by rw [w.length_take, hZlen]) fun i h1 h2 => ?_
    rw [w.getElem_take]
    exact hget h2
  refine ⟨w, ContinuousMap.ext fun g => ?_⟩
  rw [wordHorofunction_eq w le_rfl, hw, ← hu2 g.length g le_rfl,
    normalizedDist_ofWord_take _ (hu1 _) le_rfl]

omit [Finite α] in
theorem continuous_wordHorofunction :
    Continuous (wordHorofunction : InfiniteWord α → C(FreeGroupSpace α, ℝ)) := by
  refine continuous_of_lipschitzWith (fun w => ?_) fun g => ?_
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [wordHorofunction_eq w (le_max_left p.length q.length),
      wordHorofunction_eq w (le_max_right p.length q.length), ← normalizedDist_take,
      ← normalizedDist_take]
    exact (lipschitzWith_normalizedDist _ _).dist_le_mul p q
  · refine continuous_iff_continuousAt.2 fun w => ?_
    refine (continuousAt_const (y := wordHorofunction w g)).congr ?_
    filter_upwards [(w.isOpen_setOf_eq g.length).mem_nhds fun _ _ => rfl] with w' hw'
    have h1 : w'.take g.length = w.take g.length := congrArg List.ofFn (funext fun i => hw' i i.2)
    rw [wordHorofunction_eq w le_rfl, wordHorofunction_eq w' le_rfl, h1]

variable (α) in
/-- **The Busemann boundary of a free group of finite rank is homeomorphic to the space of infinite
reduced words.** -/
noncomputable def infiniteWordHomeomorph :
    InfiniteWord α ≃ₜ busemannBoundary (.ofGroup 1 : FreeGroupSpace α) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun w => ⟨wordHorofunction w, wordHorofunction_mem w⟩)
      ⟨fun _ _ h => wordHorofunction_injective (congrArg Subtype.val h), fun ⟨_, hf⟩ =>
        (exists_wordHorofunction_eq hf).imp fun _ h => Subtype.ext h⟩)
    (continuous_wordHorofunction.subtype_mk _)

theorem coe_infiniteWordHomeomorph (w : InfiniteWord α) :
    (infiniteWordHomeomorph α w : C(FreeGroupSpace α, ℝ)) = wordHorofunction w := rfl

end FreeGroupSpace

end TopComb.IdealBoundary
