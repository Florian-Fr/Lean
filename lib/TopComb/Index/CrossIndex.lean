module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The cross-index of a free ℤ/2-poset

A free ℤ/2-poset is a partially ordered set `P` with an order-preserving involution `ν` without
fixed points. Let `Q_n` be the poset of the elements `±1, …, ±(n + 1)` in which `p < q` means
`|p| < |q|`, with the involution `p ↦ -p`. The cross-index `Xind(P)` is the least `n` such that
there is an order-preserving map `P → Q_n` that commutes with the involutions, and it is `-1` if `P`
is empty (G. Simonyi, C. Tardif, A. Zsbán).

* `SignedLevel m`: the elements `±1, …, ±m`, so that `Q_n` is `SignedLevel (n + 1)`.
* `crossLevels ν`: the least `m` for which there is an equivariant order-preserving map from the
  finite poset `P` to `SignedLevel m`. It is `0` if `P` is empty (`crossLevels_eq_zero`) and
  positive otherwise (`crossLevels_pos`).
* `crossIndex ν`: the cross-index `crossLevels ν - 1`.
* `HomPair G`: the free ℤ/2-poset `Hom(K₂, G)` of the pairs of nonempty vertex sets that are the
  sides of a complete bipartite subgraph of `G`, with the involution `HomPair.swap`.
* `exists_alternating_chain`: **Fan's lemma for the cross-index**, due to M. Alishahi,
  H. Hajiabolhassan and F. Meunier.

For the lemma let `φ : P → ℤ` be the given labelling. For an element `p` consider the chains that
end in `p` on which the signs of `φ` alternate and the absolute values increase. The greatest length
of such a chain, with the sign of `φ(p)`, defines an equivariant order-preserving map to a poset of
signed levels. Hence some chain has at least `Xind(P) + 1` elements.

## References

* M. Alishahi, F. Meunier, *Topological bounds for graph representations over any field*,
  arXiv:1909.06823.
-/

@[expose] public section

namespace TopComb.CrossIndex

/-! ### The poset of signed levels -/

/-- The poset of the elements `±1, …, ±m`; the element with level `i` stands for `i + 1` if it is
positive and for `-(i + 1)` otherwise. It is the poset `Q_{m - 1}` in the definition of the
cross-index. -/
@[ext] structure SignedLevel (m : ℕ) where
  /-- The absolute value of the element, minus one. -/
  level : Fin m
  /-- The sign of the element. -/
  positive : Bool

namespace SignedLevel

variable {m : ℕ}

/-- The order of the signed levels: `p < q` means that the absolute value of `p` is smaller. -/
instance : PartialOrder (SignedLevel m) where
  le p q := p = q ∨ p.level < q.level
  le_refl p := .inl rfl
  le_trans p q r := by
    rintro (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
  le_antisymm p q := by
    rintro (rfl | h) (h' | h')
    exacts [rfl, rfl, h'.symm, absurd h' h.asymm]

theorem le_iff {p q : SignedLevel m} : p ≤ q ↔ p = q ∨ p.level < q.level := Iff.rfl

/-- The involution `p ↦ -p`. -/
@[simps] def neg (p : SignedLevel m) : SignedLevel m := ⟨p.level, !p.positive⟩

theorem neg_ne (p : SignedLevel m) : neg p ≠ p := fun h ↦ by
  have := congrArg positive h
  simp at this

/-- An element and its negative are not comparable. -/
theorem not_le_neg (p : SignedLevel m) : ¬p ≤ neg p := by
  rintro (h | h)
  exacts [neg_ne p h.symm, lt_irrefl _ h]

end SignedLevel

/-! ### The cross-index -/

variable {P : Type*} [PartialOrder P]

/-- There is an order-preserving map from `P` to the signed levels `±1, …, ±m` that commutes with
the involutions. -/
def HasLevelMap (ν : P → P) (m : ℕ) : Prop :=
  ∃ f : P →o SignedLevel m, ∀ p, f (ν p) = (f p).neg

/-- The least `m` for which there is an equivariant order-preserving map from the finite free
ℤ/2-poset `P` to the signed levels `±1, …, ±m`. -/
noncomputable def crossLevels (ν : P → P) : ℕ := sInf {m | HasLevelMap ν m}

/-- **The cross-index** of a finite free ℤ/2-poset `P` with involution `ν`: the least `n` for which
there is an equivariant order-preserving map from `P` to `Q_n = {±1, …, ±(n + 1)}`, and `-1` if `P`
is empty. -/
noncomputable def crossIndex (ν : P → P) : ℤ := crossLevels ν - 1

theorem crossLevels_le {ν : P → P} {m : ℕ} (h : HasLevelMap ν m) : crossLevels ν ≤ m :=
  Nat.sInf_le h

/-! ### Alternating chains -/

/-- There is a chain of `k + 1` elements that ends in `p` on which the signs of `φ` alternate and
the absolute values of `φ` increase. -/
def AltChain (φ : P → ℤ) : ℕ → P → Prop
  | 0, _ => True
  | k + 1, p => ∃ q < p, AltChain φ k q ∧ |φ q| < |φ p| ∧ φ q * φ p < 0

variable {φ : P → ℤ} {ν : P → P}

theorem AltChain.of_succ : ∀ {k : ℕ} {p : P}, AltChain φ (k + 1) p → AltChain φ k p
  | 0, _, _ => trivial
  | _ + 1, _, ⟨q, hq, h, hlt, hs⟩ => ⟨q, hq, h.of_succ, hlt, hs⟩

theorem AltChain.mono_left {k l : ℕ} {p : P} (h : AltChain φ l p) (hkl : k ≤ l) :
    AltChain φ k p := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- The last element can be replaced by a larger one with the same sign. -/
theorem AltChain.of_le {k : ℕ} {p q : P} (h : AltChain φ k p) (hpq : p ≤ q) (hle : |φ p| ≤ |φ q|)
    (hs : 0 < φ p * φ q) : AltChain φ k q := by
  rcases k with _ | k
  · trivial
  · obtain ⟨w, hw, h, hlt, hsw⟩ := h
    refine ⟨w, hw.trans_le hpq, h, hlt.trans_le hle, ?_⟩
    by_contra! hcon
    have hp : φ p ≠ 0 := left_ne_zero_of_mul hs.ne'
    have h₁ : φ w * φ p * (φ p * φ q) < 0 := mul_neg_of_neg_of_pos hsw hs
    have h₂ : 0 ≤ φ w * φ q * (φ p * φ p) := mul_nonneg hcon (mul_self_nonneg _)
    linarith [show φ w * φ p * (φ p * φ q) = φ w * φ q * (φ p * φ p) by ring]

/-- Alternating chains are mapped to alternating chains by the involution. -/
theorem AltChain.map (hν : StrictMono ν) (hφν : ∀ p, φ (ν p) = -φ p) :
    ∀ {k : ℕ} {p : P}, AltChain φ k p → AltChain φ k (ν p)
  | 0, _, _ => trivial
  | _ + 1, _, ⟨q, hq, h, hlt, hs⟩ =>
    ⟨ν q, hν hq, h.map hν hφν, by simpa [hφν] using hlt, by simpa [hφν] using hs⟩

/-- The elements of an alternating chain. The sign of `φ (c i)` is `(-1) ^ (i + k)` times the sign
of `φ p`. -/
theorem AltChain.exists_chain (hφ0 : ∀ p, φ p ≠ 0) : ∀ {k : ℕ} {p : P}, AltChain φ k p →
    ∃ c : Fin (k + 1) → P, StrictMono c ∧ c (Fin.last k) = p ∧ StrictMono (fun i ↦ |φ (c i)|) ∧
      ∀ i, 0 < (-1) ^ (i.val + k) * φ (c i) * φ p
  | 0, p, _ => ⟨fun _ ↦ p, fun i j h ↦ by omega, rfl, fun i j h ↦ by omega, fun i ↦ by
      have : i.val = 0 := by omega
      simpa [this] using mul_self_pos.2 (hφ0 p)⟩
  | k + 1, p, ⟨q, hq, h, hlt, hs⟩ => by
    obtain ⟨c, hc, hck, hcφ, hcs⟩ := h.exists_chain hφ0
    refine ⟨Fin.snoc (α := fun _ ↦ P) c p, ?_, by simp, ?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hck]
        exact hq
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc (Fin.castSucc_lt_succ)
    · rw [Fin.strictMono_iff_lt_succ]
      refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hck]
        exact hlt
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hcφ (Fin.castSucc_lt_succ)
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rw [Fin.snoc_last, Fin.val_last, ← two_mul, pow_mul]
        simpa using mul_self_pos.2 (hφ0 p)
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        have h₁ := mul_neg_of_pos_of_neg (hcs i) hs
        by_contra! hcon
        have h₂ : 0 ≤ (-1) ^ (i.val + k) * φ (c i) * φ p * (φ q * φ q) := by
          refine mul_nonneg ?_ (mul_self_nonneg _)
          rw [← add_assoc, pow_succ] at hcon
          linarith
        linarith [show (-1) ^ (i.val + k) * φ (c i) * φ p * (φ q * φ q) =
          (-1) ^ (i.val + k) * φ (c i) * φ q * (φ q * φ p) by ring]

section Labelling

variable (hν : StrictMono ν) (hν2 : ∀ p, ν (ν p) = p) (hφ0 : ∀ p, φ p ≠ 0)
  (hφν : ∀ p, φ (ν p) = -φ p) (hφle : ∀ p q, p ≤ q → |φ p| ≤ |φ q|)
  (hφne : ∀ p q, p ≤ q → φ p ≠ -φ q)

include hν hν2 hφ0 hφν hφle hφne in
/-- If no alternating chain has `b + 1` elements, then there is an equivariant order-preserving map
to the signed levels `±1, …, ±b`. -/
theorem hasLevelMap_of_forall_not_altChain {b : ℕ} (hb : ∀ p, ¬AltChain φ b p) :
    HasLevelMap ν b := by
  classical
  let r : P → ℕ := fun p ↦ Nat.findGreatest (fun k ↦ AltChain φ k p) b
  have hr : ∀ p, AltChain φ (r p) p := fun p ↦
    Nat.findGreatest_spec (P := fun k ↦ AltChain φ k p) (Nat.zero_le b) trivial
  have hrb : ∀ p, r p < b := fun p ↦ lt_of_le_of_ne (Nat.findGreatest_le b) fun h ↦
    hb p (h ▸ hr p)
  have hle : ∀ p k, AltChain φ k p → k ≤ r p := fun p k h ↦ by
    refine Nat.le_findGreatest ?_ h
    by_contra! hkb
    exact hb p (h.mono_left hkb.le)
  have hrν : ∀ p, r (ν p) = r p := fun p ↦ by
    refine le_antisymm (hle p _ ?_) (hle (ν p) _ ((hr p).map hν hφν))
    simpa only [hν2] using (hr (ν p)).map hν hφν
  let f : P → SignedLevel b := fun p ↦ ⟨⟨r p, hrb p⟩, decide (0 < φ p)⟩
  refine ⟨⟨f, fun p q hpq ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [SignedLevel.le_iff]
    rcases lt_or_gt_of_ne (mul_ne_zero (hφ0 p) (hφ0 q)) with hs | hs
    · right
      have hne : p ≠ q := by
        rintro rfl
        exact absurd hs (mul_self_nonneg _).not_gt
      refine Fin.mk_lt_mk.2 (Nat.lt_of_succ_le (hle q _ ⟨p, lt_of_le_of_ne hpq hne, hr p, ?_, hs⟩))
      refine lt_of_le_of_ne (hφle p q hpq) fun h ↦ ?_
      rcases abs_eq_abs.1 h with h | h
      · rw [h] at hs
        exact absurd hs (mul_self_nonneg _).not_gt
      · exact hφne p q hpq h
    · rcases (hle q _ ((hr p).of_le hpq (hφle p q hpq) hs)).eq_or_lt with h | h
      · left
        refine SignedLevel.ext (Fin.ext h) ?_
        simp only [f, decide_eq_decide]
        exact pos_iff_pos_of_mul_pos hs
      · exact .inr (Fin.mk_lt_mk.2 h)
  · refine SignedLevel.ext (Fin.ext (hrν p)) ?_
    have := hφ0 p
    change decide (0 < φ (ν p)) = !decide (0 < φ p)
    rw [hφν]
    rcases lt_or_gt_of_ne this with h | h
    · simp [h, h.le]
    · simp [h, h.le]

include hν hν2 hφ0 hφν hφle hφne in
/-- **Fan's lemma for the cross-index**, Lemma 4 of M. Alishahi, F. Meunier, *Topological bounds for
graph representations over any field*, arXiv:1909.06823. Let `φ` be a map from the free ℤ/2-poset
`P` to the nonzero integers such that `φ (ν p) = -φ p`, such that `|φ p| ≤ |φ q|` for `p ≤ q`, and
such that `φ p = -φ q` implies that `p` and `q` are not comparable. Then there is a chain `p_1 < … <
p_r` with `r = Xind(P) + 1` and `0 < -φ(p_1) < φ(p_2) < -φ(p_3) < … < (-1) ^ r φ(p_r)`. -/
theorem exists_alternating_chain : ∃ c : Fin (crossLevels ν) → P, StrictMono c ∧
    (∀ i, 0 < (-1) ^ (i.val + 1) * φ (c i)) ∧
      StrictMono fun i : Fin (crossLevels ν) ↦ (-1) ^ (i.val + 1) * φ (c i) := by
  rcases Nat.eq_zero_or_pos (crossLevels ν) with h0 | hpos
  · have : IsEmpty (Fin (crossLevels ν)) := by rw [h0]; infer_instance
    exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  obtain ⟨b, hb⟩ : ∃ b, crossLevels ν = b + 1 := ⟨crossLevels ν - 1, by omega⟩
  rw [hb]
  obtain ⟨p, hp⟩ : ∃ p, AltChain φ b p := by
    by_contra! h
    have := crossLevels_le (hasLevelMap_of_forall_not_altChain hν hν2 hφ0 hφν hφle hφne h)
    omega
  -- a chain with alternating signs and increasing absolute values, with the prescribed signs
  obtain ⟨c, hc, hca, hcs⟩ : ∃ c : Fin (b + 1) → P, StrictMono c ∧
      StrictMono (fun i ↦ |φ (c i)|) ∧ ∀ i, 0 < (-1) ^ (i.val + 1) * φ (c i) := by
    obtain ⟨c, hc, -, hca, hcs⟩ := hp.exists_chain hφ0
    have hsgn : ∀ i : Fin (b + 1), ((-1 : ℤ)) ^ (i.val + 1) * φ (c i) * ((-1) ^ (b + 1) * φ p) =
        (-1) ^ (i.val + b) * φ (c i) * φ p := fun i ↦ by
      have : ((-1 : ℤ)) ^ (i.val + 1) * (-1) ^ (b + 1) = (-1) ^ (i.val + b) := by
        rw [← pow_add, show i.val + 1 + (b + 1) = i.val + b + 2 by ring, pow_add]
        norm_num
      rw [← this]
      ring
    have hne : ((-1 : ℤ)) ^ (b + 1) * φ p ≠ 0 := mul_ne_zero (by simp) (hφ0 p)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨ν ∘ c, hν.comp hc, by simpa [hφν] using hca, fun i ↦ ?_⟩
      have h₁ := hcs i
      rw [← hsgn] at h₁
      have h₂ := neg_of_mul_pos_left h₁ h.le
      simp only [Function.comp_apply, hφν]
      linarith
    · refine ⟨c, hc, hca, fun i ↦ ?_⟩
      have h₁ := hcs i
      rw [← hsgn] at h₁
      exact pos_of_mul_pos_left h₁ h.le
  refine ⟨c, hc, hcs, fun i j hij ↦ ?_⟩
  have habs : ∀ i, (-1) ^ (i.val + 1) * φ (c i) = |φ (c i)| := fun i ↦ by
    rw [← abs_of_pos (hcs i), abs_mul, abs_pow]
    simp
  simp only [habs]
  exact hca hij

end Labelling

/-! ### Finite posets -/

/-- A finite free ℤ/2-poset has an equivariant order-preserving map to signed levels. -/
theorem exists_hasLevelMap [Finite P] (hν : StrictMono ν) (hν2 : ∀ p, ν (ν p) = p)
    (hν0 : ∀ p, ¬p ≤ ν p) : ∃ m, HasLevelMap ν m := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hfin : ∀ s : Set P, s.Finite := fun s ↦ s.toFinite
  let g : P → ℕ := fun p ↦ (Set.Iio p).ncard
  have hg : StrictMono g := fun p q hpq ↦ Set.ncard_lt_ncard
    ⟨fun x hx ↦ lt_trans hx hpq, fun h ↦ lt_irrefl p (h hpq)⟩ (hfin _)
  have hgν : ∀ p, g (ν p) = g p := fun p ↦ by
    have : Set.Iio (ν p) = ν '' Set.Iio p := by
      ext q
      constructor
      · exact fun hq ↦ ⟨ν q, Set.mem_Iio.2 (by simpa only [hν2] using hν (Set.mem_Iio.1 hq)), hν2 q⟩
      · rintro ⟨w, hw, rfl⟩
        exact hν hw
    change (Set.Iio (ν p)).ncard = _
    rw [this, Set.ncard_image_of_injective _ (Function.LeftInverse.injective hν2)]
  let f : P → SignedLevel (Nat.card P + 1) := fun p ↦
    ⟨⟨g p, Nat.lt_succ_of_le (Set.ncard_le_card _)⟩, decide (e p < e (ν p))⟩
  refine ⟨_, ⟨f, fun p q hpq ↦ ?_⟩, fun p ↦ ?_⟩
  · rcases hpq.eq_or_lt with rfl | h
    · exact le_rfl
    · exact SignedLevel.le_iff.2 (.inr (Fin.mk_lt_mk.2 (hg h)))
  · refine SignedLevel.ext (Fin.ext (hgν p)) ?_
    have hne : e p ≠ e (ν p) := fun h ↦ hν0 p (e.injective h).le
    change decide (e (ν p) < e (ν (ν p))) = !decide (e p < e (ν p))
    rw [hν2]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, h.le]
    · simp [h, h.le]

/-- The cross-index of a finite free ℤ/2-poset is attained by a map. -/
theorem hasLevelMap_crossLevels [Finite P] (hν : StrictMono ν) (hν2 : ∀ p, ν (ν p) = p)
    (hν0 : ∀ p, ¬p ≤ ν p) : HasLevelMap ν (crossLevels ν) :=
  Nat.sInf_mem (s := {m | HasLevelMap ν m}) (exists_hasLevelMap hν hν2 hν0)

/-- The cross-index of a nonempty finite free ℤ/2-poset is nonnegative. -/
theorem crossLevels_pos [Finite P] [Nonempty P] (hν : StrictMono ν) (hν2 : ∀ p, ν (ν p) = p)
    (hν0 : ∀ p, ¬p ≤ ν p) : 0 < crossLevels ν := by
  obtain ⟨f, -⟩ := hasLevelMap_crossLevels hν hν2 hν0
  obtain ⟨p⟩ := ‹Nonempty P›
  exact (f p).level.pos

/-- The cross-index of the empty poset is `-1`. -/
theorem crossLevels_eq_zero [IsEmpty P] (ν : P → P) : crossLevels ν = 0 :=
  Nat.eq_zero_of_le_zero
    (crossLevels_le ⟨⟨isEmptyElim, fun p ↦ isEmptyElim p⟩, fun p ↦ isEmptyElim p⟩)

/-! ### The Hom complex of a graph -/

variable {V : Type*}

/-- The poset `Hom(K₂, G)` of the pairs `(X, Y)` of nonempty finite sets of vertices such that each
vertex in `X` is adjacent to each vertex in `Y`; the order is the inclusion of both sets. -/
def HomPair (G : SimpleGraph V) : Type _ :=
  {q : Finset V × Finset V // q.1.Nonempty ∧ q.2.Nonempty ∧ ∀ v ∈ q.1, ∀ w ∈ q.2, G.Adj v w}

namespace HomPair

variable {G : SimpleGraph V}

instance : PartialOrder (HomPair G) := inferInstanceAs (PartialOrder (Subtype _))

instance [Finite V] : Finite (HomPair G) := by
  have := Fintype.ofFinite V
  exact inferInstanceAs (Finite (Subtype _))

/-- The first set of the pair. -/
def left (q : HomPair G) : Finset V := q.1.1

/-- The second set of the pair. -/
def right (q : HomPair G) : Finset V := q.1.2

theorem left_nonempty (q : HomPair G) : q.left.Nonempty := q.2.1

theorem right_nonempty (q : HomPair G) : q.right.Nonempty := q.2.2.1

theorem adj (q : HomPair G) {v w : V} (hv : v ∈ q.left) (hw : w ∈ q.right) : G.Adj v w :=
  q.2.2.2 v hv w hw

theorem le_def {p q : HomPair G} : p ≤ q ↔ p.left ⊆ q.left ∧ p.right ⊆ q.right := Iff.rfl

/-- The pair of two completely joined nonempty sets of vertices. -/
def mk (X Y : Finset V) (hX : X.Nonempty) (hY : Y.Nonempty) (h : ∀ v ∈ X, ∀ w ∈ Y, G.Adj v w) :
    HomPair G := ⟨(X, Y), hX, hY, h⟩

@[simp] theorem mk_left {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : ∀ v ∈ X, ∀ w ∈ Y, G.Adj v w) : (mk X Y hX hY h).left = X := rfl

@[simp] theorem mk_right {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : ∀ v ∈ X, ∀ w ∈ Y, G.Adj v w) : (mk X Y hX hY h).right = Y := rfl

/-- The involution that exchanges the two sets. -/
def swap (q : HomPair G) : HomPair G :=
  mk q.right q.left q.right_nonempty q.left_nonempty fun _ hv _ hw ↦ (q.adj hw hv).symm

@[simp] theorem swap_left (q : HomPair G) : q.swap.left = q.right := rfl

@[simp] theorem swap_right (q : HomPair G) : q.swap.right = q.left := rfl

theorem swap_swap (q : HomPair G) : q.swap.swap = q := rfl

theorem strictMono_swap : StrictMono (swap (G := G)) := by
  have hle : ∀ p q : HomPair G, p ≤ q → p.swap ≤ q.swap := fun p q h ↦
    le_def.2 ⟨(le_def.1 h).2, (le_def.1 h).1⟩
  exact fun p q h ↦ lt_of_le_not_ge (hle p q h.le) fun h' ↦ h.not_ge (hle _ _ h')

/-- A pair and the exchanged pair are not comparable. -/
theorem not_le_swap (q : HomPair G) : ¬q ≤ q.swap := fun h ↦ by
  obtain ⟨v, hv⟩ := q.left_nonempty
  exact (q.adj hv ((le_def.1 h).1 hv)).ne rfl

theorem nonempty_iff : Nonempty (HomPair G) ↔ ∃ v w, G.Adj v w := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨v, hv⟩ := q.left_nonempty
    obtain ⟨w, hw⟩ := q.right_nonempty
    exact ⟨v, w, q.adj hv hw⟩
  · rintro ⟨v, w, h⟩
    exact ⟨mk {v} {w} (Finset.singleton_nonempty v) (Finset.singleton_nonempty w)
      (by simpa using h)⟩

end HomPair

end TopComb.CrossIndex
