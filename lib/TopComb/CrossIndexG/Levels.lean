module

public import TopComb.CrossIndexG.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Level decompositions of the cross-index

Results of arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the
lens of the cross-index*) on `G`-invariant partitions `P = A_0 ⊔ ⋯ ⊔ A_m`, for an arbitrary
group `G`.

A partition is given by an invariant level function `lev : P → Fin (m + 1)` with `A_i` the level
set `levelSet lev hlev i`.

* `IsXPartition lev`: `lev` is invariant and monotone, and every part has cross-index at most `0`
  (it is empty or of cross-index `0`). For a partial order, monotonicity is the condition of
  Proposition 2.5 that `a_i ≻ a_j` with `i < j` is impossible (`monotone_iff_forall_lt`).
* `xind_le_iff_exists_isXPartition`, `xind_eq_iff_isXPartition` (**Proposition 2.5**):
  `xind P = m` iff `m` is the least number for which such a partition with `m + 1` parts exists.
* `exists_levels_of_map`, `exists_levels` (**Lemma 3.16**): a decomposition with the properties
  (1) `xind A_i = 0`, (2) elements of `A_i` are below or incomparable to elements of `A_j` for
  `j > i`, and (3) every element of `A_{i+1}` is above some element of `A_i`.

The proof of Lemma 3.16 is not the paper's step-by-step moving of elements down: the new level of
`p` is the largest `k` with a chain `x₀ < x₁ < ⋯ < x_k = p` on which the values of a given `G`-map
`P → Q_n G` increase strictly (`UpChain`). This performs all the moves of the paper at once.
-/

@[expose] public section

namespace TopComb.CrossIndexG

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]

/-! ### Level sets -/

/-- The level set `{p | lev p = i}` of an invariant function, as a `G`-invariant subposet. -/
def levelSet {α : Type*} (lev : P → α) (hlev : ∀ (g : G) p, lev (g • p) = lev p) (i : α) :
    SubMulAction G P where
  carrier := {p | lev p = i}
  smul_mem' g p hp := by
    change lev (g • p) = i
    rw [hlev]
    exact hp

omit [Preorder P] in
@[simp] theorem mem_levelSet {α : Type*} {lev : P → α} {hlev : ∀ (g : G) p, lev (g • p) = lev p}
    {i : α} {p : P} : p ∈ levelSet lev hlev i ↔ lev p = i := Iff.rfl

/-- A **cross-index partition** `P = A_0 ⊔ ⋯ ⊔ A_m` (Proposition 2.5): an invariant monotone level
function whose level sets have cross-index at most `0`. -/
structure IsXPartition {m : ℕ} (lev : P → Fin (m + 1)) : Prop where
  /-- The levels are invariant, so the parts are `G`-invariant. -/
  smul : ∀ (g : G) p, lev (g • p) = lev p
  /-- No element of a part lies above an element of a later part. -/
  mono : Monotone lev
  /-- Every part has cross-index at most `0`. -/
  part : ∀ i, xind G (levelSet lev smul i) ≤ 0

omit [MulAction G P] in
/-- For a partial order, monotonicity of the levels is the condition of Proposition 2.5:
`q ≺ p` (with `q ∈ A_j`, `p ∈ A_i`) forces `j ≤ i`. -/
theorem monotone_iff_forall_lt {P : Type*} [PartialOrder P] {α : Type*} [Preorder α]
    {lev : P → α} : Monotone lev ↔ ∀ p q, q < p → lev q ≤ lev p := by
  constructor
  · exact fun h p q hqp => h hqp.le
  · intro h q p hqp
    rcases hqp.eq_or_lt with rfl | hlt
    exacts [le_rfl, h p q hlt]

/-- The values of a `G`-map `P → Q_m G` form a cross-index partition. -/
theorem isXPartition_val {m : ℕ} (f : GMap G P (Qn G m)) :
    IsXPartition (G := G) (fun p => (f p).val) where
  smul := f.val_smul
  mono _ _ h := Qn.val_le_of_le (f.monotone h)
  part i := by
    refine xind_le_zero_iff.mpr ⟨fun a => (f a).sign, fun g a => f.sign_smul g a, fun a b h => ?_⟩
    have hab := f.monotone (show (a : P) ≤ b from h)
    have hv : (f a).val = (f b).val := a.2.trans b.2.symm
    show (f a).sign = (f b).sign
    rw [Qn.eq_of_le_of_val_eq hab hv]

/-- A cross-index partition with `m + 1` parts gives a `G`-map `P → Q_m G` with the given
levels as values. -/
theorem exists_map_of_isXPartition {m : ℕ} {lev : P → Fin (m + 1)}
    (h : IsXPartition (G := G) lev) :
    ∃ f : GMap G P (Qn G m), ∀ p, (f p).val = lev p := by
  have hs := fun i => xind_le_zero_iff.mp (h.part i)
  choose s hs hc using hs
  let S : P → G := fun p => s (lev p) ⟨p, rfl⟩
  have hS : ∀ i p (hp : lev p = i), S p = s i ⟨p, hp⟩ := by
    rintro i p rfl
    rfl
  refine ⟨GMap.ofSignVal S lev (fun g p => ?_) h.smul fun p q hpq => ?_, fun _ => rfl⟩
  · rw [hS (lev p) (g • p) (h.smul g p)]
    exact hs (lev p) g ⟨p, rfl⟩
  · rcases (h.mono hpq).eq_or_lt with hl | hl
    · refine .inl ⟨?_, hl⟩
      rw [hS (lev q) p hl]
      exact hc (lev q) ⟨p, hl⟩ ⟨q, rfl⟩ hpq
    · exact .inr hl

/-- **Proposition 2.5**, upper bounds: `xind P ≤ m` iff `P` has a cross-index partition into
`m + 1` parts. -/
theorem xind_le_iff_exists_isXPartition {m : ℕ} :
    xind G P ≤ m ↔ ∃ lev : P → Fin (m + 1), IsXPartition (G := G) lev := by
  rw [xind_le_iff]
  constructor
  · rintro ⟨f⟩
    exact ⟨_, isXPartition_val f⟩
  · rintro ⟨lev, h⟩
    obtain ⟨f, -⟩ := exists_map_of_isXPartition h
    exact ⟨f⟩

/-- **Proposition 2.5.** For a nonempty `G`-poset, `xind P = m` iff `m` is the least number for
which `P` has a cross-index partition `P = A_0 ⊔ ⋯ ⊔ A_m`. -/
theorem xind_eq_iff_isXPartition [Nonempty P] {m : ℕ} : xind G P = m ↔
    (∃ lev : P → Fin (m + 1), IsXPartition (G := G) lev) ∧
      ∀ k < m, ¬∃ lev : P → Fin (k + 1), IsXPartition (G := G) lev := by
  rw [xind_eq_natCast_iff]
  simp only [← xind_le_iff, xind_le_iff_exists_isXPartition, ← not_nonempty_iff]

/-! ### Chains with increasing values -/

/-- `UpChain v k p`: there is a chain `x₀ < x₁ < ⋯ < x_k = p` on which `v` increases strictly. -/
def UpChain (v : P → ℕ) : ℕ → P → Prop
  | 0, _ => True
  | k + 1, p => ∃ q < p, v q < v p ∧ UpChain v k q

variable {v : P → ℕ}

theorem UpChain.le : ∀ {k : ℕ} {p : P}, UpChain v k p → k ≤ v p
  | 0, _, _ => Nat.zero_le _
  | _ + 1, _, ⟨_, _, hv, h⟩ => Nat.succ_le_of_lt (h.le.trans_lt hv)

/-- An increasing chain ending in `p` can end in any `q ≥ p` with `v p ≤ v q` instead. -/
theorem UpChain.of_le : ∀ {k : ℕ} {p q : P}, UpChain v k p → p ≤ q → v p ≤ v q → UpChain v k q
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨x, hx, hv, h⟩, hpq, hvpq => ⟨x, hx.trans_le hpq, hv.trans_le hvpq, h⟩

theorem UpChain.smul [CovariantClass G P (· • ·) (· ≤ ·)] (hv : ∀ (g : G) p, v (g • p) = v p)
    (g : G) : ∀ {k : ℕ} {p : P}, UpChain v k p → UpChain v k (g • p)
  | 0, _, _ => trivial
  | _ + 1, _, ⟨x, hx, hvx, h⟩ =>
    ⟨g • x, gsmul_lt_gsmul g hx, by rw [hv, hv]; exact hvx, UpChain.smul hv g h⟩

theorem upChain_smul_iff [CovariantClass G P (· • ·) (· ≤ ·)]
    (hv : ∀ (g : G) p, v (g • p) = v p) (g : G) {k : ℕ} {p : P} :
    UpChain v k (g • p) ↔ UpChain v k p :=
  ⟨fun h => by simpa using h.smul hv g⁻¹, fun h => h.smul hv g⟩

/-! ### Lemma 3.16 -/

variable [CovariantClass G P (· • ·) (· ≤ ·)]

/-- **Lemma 3.16** for a given `G`-map `f : P → Q_n G`: there is a `G`-map `f'` with the same
signs and smaller values such that every element of value `i + 1` lies above an element of
value `i`. -/
theorem exists_levels_of_map {n : ℕ} (f : GMap G P (Qn G n)) :
    ∃ f' : GMap G P (Qn G n), (∀ p, (f' p).sign = (f p).sign) ∧ (∀ p, (f' p).val ≤ (f p).val) ∧
      ∀ (i : Fin n) (y : P), (f' y).val = i.succ → ∃ x < y, (f' x).val = i.castSucc := by
  classical
  let v : P → ℕ := fun p => (f p).val
  have hv : ∀ (g : G) p, v (g • p) = v p := fun g p => by simp only [v, f.val_smul]
  have hvn : ∀ p, v p ≤ n := fun p => Nat.lt_succ_iff.mp (f p).val.is_lt
  let w : P → ℕ := fun p => Nat.findGreatest (fun k => UpChain v k p) n
  have hw_spec : ∀ p, UpChain v (w p) p := fun p =>
    Nat.findGreatest_spec (P := fun k => UpChain v k p) (Nat.zero_le n) trivial
  have hw_ge : ∀ {k p}, UpChain v k p → k ≤ w p := fun h => Nat.le_findGreatest
    (h.le.trans (hvn _)) h
  have hw_le : ∀ p, w p ≤ v p := fun p => (hw_spec p).le
  have hw_smul : ∀ (g : G) p, w (g • p) = w p := fun g p => by
    simp only [w, upChain_smul_iff hv]
  -- the order relations between values of `w`
  have hstep : ∀ {p q : P}, p < q → v p < v q → w p < w q := fun hpq hvpq =>
    Nat.lt_of_succ_le (hw_ge ⟨_, hpq, hvpq, hw_spec _⟩)
  have hmono : ∀ p q : P, p ≤ q → ((f p).sign = (f q).sign ∧ w p = w q) ∨ w p < w q := by
    intro p q hpq
    rcases f.monotone hpq with he | hlt
    · have hvv : v p = v q := by simp only [v, he]
      have hwle : w p ≤ w q := hw_ge ((hw_spec p).of_le hpq hvv.le)
      rcases hwle.eq_or_lt with heq | hlt'
      · exact .inl ⟨by rw [he], heq⟩
      · exact .inr hlt'
    · have hlt' : v p < v q := hlt
      refine .inr (hstep (lt_of_le_not_ge hpq fun hqp => ?_) hlt')
      exact absurd (Qn.val_le_of_le (f.monotone hqp)) (not_le.mpr hlt)
  let f' : GMap G P (Qn G n) := GMap.ofSignVal (fun p => (f p).sign)
    (fun p => ⟨w p, Nat.lt_succ_of_le ((hw_le p).trans (hvn p))⟩) f.sign_smul
    (fun g p => Fin.ext (hw_smul g p)) fun p q hpq => by
      rcases hmono p q hpq with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, Fin.ext h2⟩
      · exact .inr h
  refine ⟨f', fun _ => rfl, fun p => hw_le p, fun i y hy => ?_⟩
  have hy' : w y = i + 1 := congrArg Fin.val hy
  obtain ⟨x, hxy, hvx, hx⟩ : UpChain v (i + 1) y := hy' ▸ hw_spec y
  refine ⟨x, hxy, Fin.ext ?_⟩
  have h1 : (i : ℕ) ≤ w x := hw_ge hx
  have h2 : w x < w y := hstep hxy hvx
  change w x = i
  omega

/-- **Lemma 3.16.** A `G`-poset with `xind A = n` has a `G`-invariant decomposition
`A = A_0 ⊔ ⋯ ⊔ A_n` (`A_i = levelSet lev _ i`) such that (1) `xind A_i = 0` for every `i`,
(2) the levels are monotone (an element of `A_i` is strictly below or incomparable to every
element of `A_j` for `j > i`), and (3) every element of `A_{i+1}` lies above some element
of `A_i`. -/
theorem exists_levels {n : ℕ} (h : xind G P = n) :
    ∃ (lev : P → Fin (n + 1)) (hP : IsXPartition (G := G) lev),
      (∀ i, xind G (levelSet lev hP.smul i) = 0) ∧
      ∀ (i : Fin n) (y : P), lev y = i.succ → ∃ x < y, lev x = i.castSucc := by
  have hne : Nonempty P := by
    by_contra hE
    rw [not_nonempty_iff, ← xind_eq_bot_iff (G := G)] at hE
    rw [hE] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨f⟩ := xind_le_iff.mp h.le
  obtain ⟨f', -, -, h3⟩ := exists_levels_of_map f
  have hX := isXPartition_val f'
  refine ⟨_, hX, fun i => ?_, h3⟩
  refine le_antisymm (hX.part i) ?_
  -- every level is nonempty: the top level by minimality, the others by property (3)
  have htop : ∃ y, (f' y).val = Fin.last n := by
    by_contra hno
    simp only [not_exists] at hno
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
      rcases n with _ | k
      · have y := Classical.arbitrary P
        exact absurd (Fin.ext (by have := (f' y).val.isLt; simp only [Fin.val_last]; omega))
          (hno y)
      · exact ⟨k, rfl⟩
    have hmap : GMap G P (Qn G k) := GMap.ofSignVal (fun p => (f' p).sign)
      (fun p => (f' p).val.castPred (hno p)) f'.sign_smul
      (fun g p => by simp only [f'.val_smul]) fun p q hpq => by
        rcases f'.monotone hpq with he | hlt
        · exact .inl ⟨by rw [he], by simp only [he]⟩
        · exact .inr (Fin.castPred_lt_castPred_iff.mpr hlt)
    have := h ▸ xind_le_of_map hmap
    have : k + 1 ≤ k := by exact_mod_cast this
    omega
  have hall : ∀ j : ℕ, ∀ hj : j ≤ n, ∃ y, (f' y).val = ⟨n - j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨y, hy⟩ := htop
      exact ⟨y, by rw [hy]; ext; simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨y, hy⟩ := ih (by omega)
      obtain ⟨x, -, hx⟩ := h3 ⟨n - j - 1, by omega⟩ y (by rw [hy]; ext; simp; omega)
      exact ⟨x, by rw [hx]; ext; simp; omega⟩
  obtain ⟨y, hy⟩ := hall (n - i) (by omega)
  have : Nonempty (levelSet (fun p => (f' p).val) hX.smul i) :=
    ⟨⟨y, by rw [mem_levelSet, hy]; ext; simp; omega⟩⟩
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G)
    (P := levelSet (fun p => (f' p).val) hX.smul i))
  rw [← ha]
  exact_mod_cast (zero_le : (0 : ℕ∞) ≤ a)

end TopComb.CrossIndexG
