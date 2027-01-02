module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Coset graphs of two subgroups

Let `S false` and `S true` be subgroups of a group `H`. The vertices of the **coset graph** are the
left cosets of both subgroups, and two cosets of different subgroups are adjacent if they have an
element in common.

* `AlternatingWord S b n h`: `h` is a product `xₙ ⋯ x₂ x₁` of `n` elements different from `1`, taken
  alternately from the two subgroups, with `x₁ ∈ S b`.
* `cosetGraph_connected`, `cosetGraph_isBipartite`: the graph is connected if the subgroups generate
  `H`, and it is bipartite.
* `card_edgeSet_cosetGraph`: if the subgroups have trivial intersection, the edges are the elements
  of `H`.
* `le_egirth_cosetGraph`: if for `1 ≤ n ≤ m` no element is both an alternating word of length `n`
  that starts in `S false` and one that starts in `S true`, then the girth is at least `2 m + 2`.
-/

@[expose] public section

open SimpleGraph

universe u

namespace TopComb.Girth

variable {H : Type u} [Group H]

/-! ### Alternating words -/

/-- Products `xₙ ⋯ x₂ x₁` of `n` elements different from `1`, taken alternately from two subgroups,
with `x₁ ∈ S b`. -/
inductive AlternatingWord (S : Bool → Subgroup H) : Bool → ℕ → H → Prop
  | nil (b : Bool) : AlternatingWord S b 0 1
  | cons {b : Bool} {n : ℕ} {h x : H} (hx : x ∈ S b) (hx' : x ≠ 1)
      (hh : AlternatingWord S (!b) n h) : AlternatingWord S b (n + 1) (h * x)

variable {S : Bool → Subgroup H}

/-- The side of the letter after `n` letters. -/
def sideAfter (b : Bool) (n : ℕ) : Bool := Bool.not^[n] b

@[simp] theorem sideAfter_zero (b : Bool) : sideAfter b 0 = b := rfl

theorem sideAfter_succ (b : Bool) (n : ℕ) : sideAfter b (n + 1) = sideAfter (!b) n := rfl

theorem sideAfter_succ' (b : Bool) (n : ℕ) : sideAfter b (n + 1) = !sideAfter b n :=
  Function.iterate_succ_apply' _ _ _

theorem sideAfter_add (b : Bool) (m n : ℕ) :
    sideAfter b (m + n) = sideAfter (sideAfter b m) n := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem sideAfter_two_mul (b : Bool) (n : ℕ) : sideAfter b (2 * n) = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, sideAfter_succ', sideAfter_succ', ih, Bool.not_not]

theorem even_of_sideAfter_eq {b : Bool} {n : ℕ} (h : sideAfter b n = b) : Even n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp
  · rw [sideAfter_succ', sideAfter_two_mul] at h
    exact absurd h (by cases b <;> simp)

/-- A word with one letter more at the other end. -/
theorem AlternatingWord.snoc {b : Bool} {n : ℕ} {h x : H} (hh : AlternatingWord S b n h)
    (hx : x ∈ S (sideAfter b n)) (hx' : x ≠ 1) : AlternatingWord S b (n + 1) (x * h) := by
  induction hh with
  | nil b => simpa using AlternatingWord.cons hx hx' (AlternatingWord.nil (!b))
  | cons hy hy' _ ih => simpa [mul_assoc] using AlternatingWord.cons hy hy' (ih hx)

theorem AlternatingWord.split {b : Bool} {m n : ℕ} {h : H} (hh : AlternatingWord S b (m + n) h) :
    ∃ h₁ h₂, h = h₂ * h₁ ∧ AlternatingWord S b m h₁ ∧ AlternatingWord S (sideAfter b m) n h₂ := by
  induction m generalizing b h with
  | zero => exact ⟨1, h, (mul_one h).symm, .nil b, by simpa using hh⟩
  | succ m ih =>
    rw [Nat.succ_add] at hh
    cases hh with
    | cons hx hx' hh =>
      obtain ⟨h₁, h₂, rfl, h₃, h₄⟩ := ih hh
      exact ⟨_, h₂, mul_assoc _ _ _, .cons hx hx' h₃, h₄⟩

/-- The inverse of an alternating word of length `n + 1`. -/
theorem AlternatingWord.inv {b : Bool} {n : ℕ} {h : H} (hh : AlternatingWord S b (n + 1) h) :
    AlternatingWord S (sideAfter b n) (n + 1) h⁻¹ := by
  induction n generalizing b h with
  | zero =>
    cases hh with
    | cons hx hx' hh =>
      cases hh
      simpa using AlternatingWord.cons ((S b).inv_mem hx) (inv_ne_one.2 hx') (.nil (!b))
  | succ n ih =>
    cases hh with
    | cons hx hx' hh =>
      rw [mul_inv_rev]
      refine (ih hh).snoc ?_ (inv_ne_one.2 hx')
      rw [← sideAfter_succ, ← sideAfter_add]
      have : n + 1 + (n + 1) = 2 * (n + 1) := by omega
      rw [this, sideAfter_two_mul]
      exact (S b).inv_mem hx

/-- If an alternating word of length `2 n` is `1`, there is an element that is an alternating word
of length `n` from both sides. -/
theorem AlternatingWord.exists_of_eq_one {b : Bool} {n : ℕ}
    (h : AlternatingWord S b (2 * (n + 1)) 1) :
    ∃ h, AlternatingWord S b (n + 1) h ∧ AlternatingWord S (!b) (n + 1) h := by
  rw [two_mul] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.split
  refine ⟨h₁, h₄, ?_⟩
  have h₆ := h₅.inv
  rw [← eq_inv_of_mul_eq_one_right h₃.symm, ← sideAfter_add] at h₆
  have h₇ : n + 1 + n = 2 * n + 1 := by omega
  rwa [h₇, sideAfter_succ', sideAfter_two_mul] at h₆

/-! ### The coset graph -/

variable (S)

/-- The **coset graph** of two subgroups of `H`: the vertices are the left cosets, and cosets of
different subgroups are adjacent if they have a common element. -/
def cosetGraph : SimpleGraph (Σ b, H ⧸ S b) where
  Adj u v := u.1 ≠ v.1 ∧ ∃ h : H, u.2 = h ∧ v.2 = h
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- The coset of `h` of one of the subgroups. -/
def cosetVertex (b : Bool) (h : H) : Σ b, H ⧸ S b := ⟨b, h⟩

variable {S}

theorem cosetVertex_eq_iff {b : Bool} {g h : H} :
    cosetVertex S b g = cosetVertex S b h ↔ g⁻¹ * h ∈ S b := by
  rw [cosetVertex, cosetVertex, Sigma.mk.injEq, heq_eq_eq, QuotientGroup.eq]
  exact and_iff_right rfl

theorem exists_eq_cosetVertex (v : Σ b, H ⧸ S b) : ∃ h, v = cosetVertex S v.1 h := by
  obtain ⟨b, v⟩ := v
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective v
  exact ⟨h, rfl⟩

theorem cosetGraph_adj (b : Bool) (h : H) :
    (cosetGraph S).Adj (cosetVertex S b h) (cosetVertex S (!b) h) :=
  ⟨by cases b <;> simp [cosetVertex], h, rfl, rfl⟩

theorem exists_of_cosetGraph_adj {u v : Σ b, H ⧸ S b} (h : (cosetGraph S).Adj u v) :
    ∃ g, u = cosetVertex S u.1 g ∧ v = cosetVertex S (!u.1) g := by
  obtain ⟨b, u⟩ := u
  obtain ⟨b', v⟩ := v
  obtain ⟨h₁, g, h₂, h₃⟩ := h
  obtain rfl : b' = !b := by revert h₁; cases b <;> cases b' <;> simp
  dsimp only at h₂ h₃
  subst h₂ h₃
  exact ⟨g, rfl, rfl⟩

theorem cosetGraph_isBipartite : (cosetGraph S).IsBipartite :=
  ⟨⟨fun v => if v.1 then 1 else 0, fun {u v} h => by
    obtain ⟨b, u⟩ := u
    obtain ⟨b', v⟩ := v
    have := h.1
    revert this
    cases b <;> cases b' <;> simp⟩⟩

theorem cosetGraph_connected (hS : S false ⊔ S true = ⊤) : (cosetGraph S).Connected := by
  have h₀ (b : Bool) (h : H) :
      (cosetGraph S).Reachable (cosetVertex S false h) (cosetVertex S b h) := by
    cases b
    · rfl
    · exact (cosetGraph_adj false h).reachable
  have h₁ (x : H) : ∀ h, (cosetGraph S).Reachable (cosetVertex S false h)
      (cosetVertex S false (h * x)) := by
    have hx : x ∈ Subgroup.closure ((S false : Set H) ∪ S true) := by
      rw [← Subgroup.sup_eq_closure, hS]
      trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro h
      obtain ⟨b, hb⟩ : ∃ b, x ∈ S b := hx.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      refine (h₀ b h).trans (?_ : (cosetGraph S).Reachable _ _)
      rw [cosetVertex_eq_iff.2 (by simpa using hb : h⁻¹ * (h * x) ∈ S b)]
      exact (h₀ b _).symm
    | one => intro h; rw [mul_one]
    | mul x y _ _ hx hy => intro h; rw [← mul_assoc]; exact (hx h).trans (hy _)
    | inv x _ hx => intro h; simpa using (hx (h * x⁻¹)).symm
  have h₂ (v : Σ b, H ⧸ S b) : (cosetGraph S).Reachable (cosetVertex S false 1) v := by
    obtain ⟨h, hh⟩ := exists_eq_cosetVertex v
    rw [hh]
    simpa using (h₁ h 1).trans (by simpa using h₀ v.1 h)
  have : Nonempty (Σ b, H ⧸ S b) := ⟨cosetVertex S false 1⟩
  exact ⟨fun u v => (h₂ u).symm.trans (h₂ v)⟩

/-- The edges of the coset graph are the elements of the group, if the subgroups have trivial
intersection. -/
theorem card_edgeSet_cosetGraph (hS : ∀ x, x ∈ S false → x ∈ S true → x = 1) :
    Nat.card (cosetGraph S).edgeSet = Nat.card H := by
  refine (Nat.card_congr (Equiv.ofBijective (fun h : H =>
    (⟨s(cosetVertex S false h, cosetVertex S true h), cosetGraph_adj false h⟩ :
      (cosetGraph S).edgeSet)) ⟨fun g h hgh => ?_, fun e => ?_⟩)).symm
  · rcases Sym2.eq_iff.1 (congrArg Subtype.val hgh) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact (inv_mul_eq_one.1 (hS _ (cosetVertex_eq_iff.1 h₁) (cosetVertex_eq_iff.1 h₂)))
    · exact absurd (congrArg Sigma.fst h₁) (by simp [cosetVertex])
  · obtain ⟨e, he⟩ := e
    induction e with
    | _ u v =>
      obtain ⟨g, h₁, h₂⟩ := exists_of_cosetGraph_adj he
      refine ⟨g, Subtype.ext ?_⟩
      change s(cosetVertex S false g, cosetVertex S true g) = s(u, v)
      change u = cosetVertex S u.1 g at h₁
      change v = cosetVertex S (!u.1) g at h₂
      generalize u.1 = b at h₁ h₂
      rw [h₁, h₂]
      cases b
      · rfl
      · exact Sym2.eq_swap

/-- Each of the subgroups has `q` elements, and so the number of vertices is `2 |H| / q`. -/
theorem card_cosetGraph_mul [Finite H] {q : ℕ} (hq : ∀ b, Nat.card (S b) = q) :
    Nat.card (Σ b, H ⧸ S b) * q = 2 * Nat.card H := by
  have h (b : Bool) : Nat.card (H ⧸ S b) * q = Nat.card H := by
    rw [← hq b, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  rw [Nat.card_sigma, Fintype.sum_bool, Nat.add_mul, h, h, two_mul]

/-- The number of vertices is at least the order of one of the subgroups, if the subgroups have
trivial intersection. -/
theorem card_le_card_cosetGraph [Finite H] (hS : ∀ x, x ∈ S false → x ∈ S true → x = 1) :
    Nat.card (S true) ≤ Nat.card (Σ b, H ⧸ S b) := by
  refine Nat.card_le_card_of_injective (fun x => cosetVertex S false x.1) fun x y h => ?_
  exact Subtype.ext (inv_mul_eq_one.1 (hS _ (cosetVertex_eq_iff.1 h)
    ((S true).mul_mem ((S true).inv_mem x.2) y.2)))

/-! ### Girth -/

/-- A trail in the coset graph gives an alternating word. The trail starts at the coset `v` of `g₀`
and does not contain the edge of `g₀`. Its last vertex is a coset of `g`, where `g` is the element
of its last edge. -/
theorem exists_alternatingWord_of_isTrail {v w : Σ b, H ⧸ S b} (p : (cosetGraph S).Walk v w) :
    ∀ (b : Bool) (g₀ : H), v = cosetVertex S b g₀ → p.IsTrail →
      s(cosetVertex S (!b) g₀, cosetVertex S b g₀) ∉ p.edges →
      ∃ g, w = cosetVertex S (sideAfter b p.length) g ∧
        AlternatingWord S b p.length (g⁻¹ * g₀) ∧
          (0 < p.length → s(cosetVertex S (!b) g, cosetVertex S b g) ∈ p.edges) := by
  induction p with
  | nil =>
    rintro b g₀ rfl - -
    exact ⟨g₀, rfl, by simpa using AlternatingWord.nil b, fun h => absurd h (lt_irrefl 0)⟩
  | @cons u v w h p ih =>
    rintro b g₀ rfl hp he
    obtain ⟨g₁, h₁, h₂⟩ := exists_of_cosetGraph_adj h
    change cosetVertex S b g₀ = cosetVertex S b g₁ at h₁
    change v = cosetVertex S (!b) g₁ at h₂
    subst h₂
    rw [Walk.isTrail_cons] at hp
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hne : g₁ ≠ g₀ := by
      rintro rfl
      exact he.1 Sym2.eq_swap
    obtain ⟨g, h₃, h₄, h₅⟩ := ih (!b) g₁ rfl hp.1 (by
      rw [Bool.not_not, ← h₁]
      exact hp.2)
    have h₆ : g⁻¹ * g₀ = (g⁻¹ * g₁) * (g₁⁻¹ * g₀) := by group
    refine ⟨g, h₃, ?_, fun _ => ?_⟩
    · rw [h₆]
      exact .cons (cosetVertex_eq_iff.1 h₁.symm) (fun h => hne (inv_mul_eq_one.1 h)) h₄
    · rw [Walk.edges_cons, List.mem_cons]
      rcases Nat.eq_zero_or_pos p.length with h₇ | h₇
      · rw [h₇] at h₄
        generalize hx : g⁻¹ * g₁ = x at h₄
        cases h₄
        rw [inv_mul_eq_one.1 hx, h₁]
        exact Or.inl Sym2.eq_swap
      · have h₈ := h₅ h₇
        rw [Bool.not_not] at h₈
        exact Or.inr (Sym2.eq_swap ▸ h₈)

/-- **The girth of a coset graph.** If for `1 ≤ n ≤ m` no element is an alternating word of length
`n` from both sides, then the girth of the coset graph is at least `2 m + 2`. -/
theorem le_egirth_cosetGraph {m : ℕ} (hS : ∀ n, 1 ≤ n → n ≤ m → ∀ h,
      ¬ (AlternatingWord S false n h ∧ AlternatingWord S true n h)) :
    ((2 * m + 2 : ℕ) : ℕ∞) ≤ (cosetGraph S).egirth := by
  have hS' (b : Bool) (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ m) (h : H) :
      ¬ (AlternatingWord S b n h ∧ AlternatingWord S (!b) n h) := by
    cases b
    · exact hS n h₁ h₂ h
    · exact fun h' => hS n h₁ h₂ h h'.symm
  refine le_egirth.2 fun u c hc => Nat.cast_le.2 ?_
  have h₀ := hc.three_le_length
  cases c with
  | nil => simp at h₀
  | @cons _ v _ h p =>
    obtain ⟨hp, he⟩ := (Walk.cons_isCycle_iff p h).1 hc
    obtain ⟨g₀, h₁, h₂⟩ := exists_of_cosetGraph_adj h
    generalize hb : u.1 = b at h₁ h₂
    subst h₁ h₂
    obtain ⟨g, h₃, h₄, h₅⟩ := exists_alternatingWord_of_isTrail p (!b) g₀ rfl hp.isTrail
      (by rwa [Bool.not_not])
    rw [Walk.length_cons] at h₀ ⊢
    have h₆ := h₅ (by omega)
    have hb' : sideAfter (!b) p.length = b := (congrArg Sigma.fst h₃).symm
    rw [hb'] at h₃
    have hne : g₀⁻¹ * g ≠ 1 := fun h => by
      rw [← inv_mul_eq_one.1 h, Bool.not_not] at h₆
      exact he h₆
    have h₇ : AlternatingWord S b (p.length + 1) ((g⁻¹ * g₀) * (g₀⁻¹ * g)) :=
      .cons (cosetVertex_eq_iff.1 h₃) hne h₄
    have h₈ : (g⁻¹ * g₀) * (g₀⁻¹ * g) = 1 := by group
    obtain ⟨n, hn⟩ := even_of_sideAfter_eq (b := b) (n := p.length + 1) hb'
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [h₈, hn, ← two_mul] at h₇
    obtain ⟨x, hx⟩ := h₇.exists_of_eq_one
    by_contra hlt
    exact hS' b (n + 1) (by omega) (by omega) x hx

end TopComb.Girth
