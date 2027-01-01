module

public import TopComb.CrossIndexG.UnionExample
public import TopComb.CrossIndexG.Join

/-!
# Sharpness of Theorem 1.4 (a): the family of Theorem 3.18

arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of
the cross-index*), Theorem 3.18, second part.

* `Copies k X`: `k` copies of a `G`-poset `X` stacked on top of each other, the iterated join
  `X * ⋯ * X` (`k` factors): `(i, x) ≤ (j, y)` iff `i < j`, or `i = j` and `x ≤ y`.
* `succ_xind_copies` (Proposition 3.2, iterated): `xind (X^{*k}) + 1 = k (xind X + 1)` for a
  nontrivial group, through `Copies (k + 1) X ≅ Copies k X * X` and `succ_xind_lexSum`.
* `exists_sharp_union` (**Theorem 3.18**, second part): for `|G| ≥ 3` and `m ≥ n`, the free
  `G`-poset `Q = P^{(0)} * ⋯ * P^{(n)} * Q_{m-n-1} G` (with `P` the poset of
  `TopComb.CrossIndexG.UnionExample`, and `Q_{m-n-1} G` realised as `m - n` stacked copies of
  `Q_0 G`, empty for `m = n`) is the union of `Q₁ = P₁^{(0)} * ⋯ * P₁^{(n)} * Q_{m-n-1} G` and
  `Q₂ = P₂^{(0)} * ⋯ * P₂^{(n)}` with `xind Q₁ = m`, `xind Q₂ = n` and `xind Q = m + 2 (n + 1)`.
  The upper bounds for `Q₁`, `Q₂` are explicit maps; the lower bounds come from copies of the
  joins of `P₁`, `P₂`.
-/

@[expose] public section

namespace TopComb.CrossIndexG

open Sum

/-- `k` copies of `X` stacked on top of each other (the iterated join of `X`). -/
@[ext] structure Copies (k : ℕ) (X : Type*) where
  /-- The index of the copy. -/
  idx : Fin k
  /-- The point in the copy. -/
  pt : X

namespace Copies

variable {k : ℕ} {X : Type*}

/-- The lexicographic order: the copy first, then the point. -/
instance [PartialOrder X] : PartialOrder (Copies k X) where
  le c d := c.idx < d.idx ∨ (c.idx = d.idx ∧ c.pt ≤ d.pt)
  le_refl c := .inr ⟨rfl, le_rfl⟩
  le_trans c d e := by
    rintro (h | ⟨h, h'⟩) (h₂ | ⟨h₂, h₂'⟩)
    · exact .inl (h.trans h₂)
    · exact .inl (h₂ ▸ h)
    · exact .inl (h ▸ h₂)
    · exact .inr ⟨h.trans h₂, h'.trans h₂'⟩
  le_antisymm c d := by
    rintro (h | ⟨h, h'⟩) (h₂ | ⟨h₂, h₂'⟩)
    · exact absurd (h.trans h₂) (lt_irrefl _)
    · exact absurd h (h₂ ▸ lt_irrefl _)
    · exact absurd h₂ (h ▸ lt_irrefl _)
    · exact Copies.ext h (le_antisymm h' h₂')

theorem le_iff [PartialOrder X] {c d : Copies k X} :
    c ≤ d ↔ c.idx < d.idx ∨ (c.idx = d.idx ∧ c.pt ≤ d.pt) := Iff.rfl

variable {G : Type*} [Group G] [MulAction G X]

/-- The action on each copy. -/
instance : MulAction G (Copies k X) where
  smul g c := ⟨c.idx, g • c.pt⟩
  one_smul c := Copies.ext rfl (one_smul G c.pt)
  mul_smul g h c := Copies.ext rfl (mul_smul g h c.pt)

@[simp] theorem smul_idx (g : G) (c : Copies k X) : (g • c).idx = c.idx := rfl

@[simp] theorem smul_pt (g : G) (c : Copies k X) : (g • c).pt = g • c.pt := rfl

instance [PartialOrder X] [CovariantClass G X (· • ·) (· ≤ ·)] :
    CovariantClass G (Copies k X) (· • ·) (· ≤ ·) :=
  ⟨fun g c d h => by
    rcases h with h | ⟨h, h'⟩
    exacts [.inl h, .inr ⟨h, gsmul_le_gsmul g h'⟩]⟩

theorem isFreeAction (hX : IsFreeAction G X) : IsFreeAction G (Copies k X) := fun _ _ h =>
  hX (congrArg Copies.pt h)

variable [PartialOrder X]

/-- `Copies (k + 1) X → Copies k X * X`: the last copy goes to the second factor. -/
def splitMap : GMap G (Copies (k + 1) X) (Copies k X ⊕ₗ X) where
  toFun c := if h : (c.idx : ℕ) < k then toLex (inl ⟨⟨c.idx, h⟩, c.pt⟩) else toLex (inr c.pt)
  monotone' c d hcd := by
    have hlt := c.idx.isLt
    have hlt' := d.idx.isLt
    by_cases hc : (c.idx : ℕ) < k <;> by_cases hd : (d.idx : ℕ) < k <;>
      simp only [hc, hd, dite_true, dite_false]
    · refine Lex.inl_le_inl_iff.mpr ?_
      rcases hcd with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨Fin.ext (show (c.idx : ℕ) = d.idx from congrArg Fin.val h), h'⟩
    · exact Lex.inl_le_inr _ _
    · exfalso
      rcases hcd with h | ⟨h, _⟩
      · have : (c.idx : ℕ) < d.idx := h; omega
      · have := Fin.val_eq_of_eq h; omega
    · refine Lex.inr_le_inr_iff.mpr ?_
      rcases hcd with h | ⟨_, h'⟩
      · have : (c.idx : ℕ) < d.idx := h; omega
      · exact h'
  map_smul' g c := by
    by_cases hc : (c.idx : ℕ) < k
    · simp [hc]; rfl
    · simp [hc]

/-- `Copies k X * X → Copies (k + 1) X`. -/
def mergeMap : GMap G (Copies k X ⊕ₗ X) (Copies (k + 1) X) where
  toFun z := Sum.elim (fun c => ⟨c.idx.castSucc, c.pt⟩) (fun x => ⟨Fin.last k, x⟩) (ofLex z)
  monotone' z w h := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    obtain ⟨w, rfl⟩ := toLex.surjective w
    rcases z with c | x <;> rcases w with d | y
    · rcases Lex.inl_le_inl_iff.mp h with h | ⟨h, h'⟩
      · exact .inl (Fin.castSucc_lt_castSucc_iff.mpr h)
      · exact .inr ⟨by simp [h], h'⟩
    · exact .inl (Fin.castSucc_lt_last _)
    · exact absurd h Lex.not_inr_le_inl
    · exact .inr ⟨rfl, Lex.inr_le_inr_iff.mp h⟩
  map_smul' g z := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | x <;> rfl

instance [IsEmpty X] : IsEmpty (Copies k X) := ⟨fun c => isEmptyElim c.pt⟩

instance : IsEmpty (Copies 0 X) := ⟨fun c => c.idx.elim0⟩

/-- **Proposition 3.2**, iterated: `xind (X * ⋯ * X) + 1 = k (xind X + 1)` (`k` factors) for a
nontrivial group. -/
theorem succ_xind_copies [Nontrivial G] (k : ℕ) :
    WithBot.succ (xind G (Copies k X)) = k * WithBot.succ (xind G X) := by
  induction k with
  | zero => simp [xind_eq_bot]
  | succ k ih =>
    rw [xind_eq_of_maps splitMap mergeMap, succ_xind_lexSum, ih]
    push_cast
    ring

/-- The copies of a `G`-invariant subposet: `{(i, x) | x ∈ S}`. -/
def sub (k : ℕ) (S : SubMulAction G X) : SubMulAction G (Copies k X) where
  carrier := {c | c.pt ∈ S}
  smul_mem' g _ h := S.smul_mem g h

end Copies

/-! ### The sharp family -/

section Sharp

universe u

variable {G : Type u} [Group G]

/-- `xind P = k` from `xind P + 1 = k + 1`. -/
theorem xind_eq_of_succ_eq {a : WithBot ℕ∞} {k : ℕ} (h : WithBot.succ a = (k + 1 : ℕ)) :
    a = k := by
  cases a using WithBot.recBotCoe with
  | bot =>
    have h' : ((k + 1 : ℕ) : ℕ∞) = 0 := by rw [← h]; rfl
    exact absurd (by exact_mod_cast h' : k + 1 = 0) (by omega)
  | coe a =>
    simp only [WithBot.succ_coe, Order.succ_eq_add_one] at h
    have h' : a + 1 = (k : ℕ∞) + 1 := by rw [h]; push_cast; rfl
    rw [(WithTop.add_right_inj ENat.one_ne_top).mp h']
    rfl

theorem succ_xind_Qn_zero [Nontrivial G] : WithBot.succ (xind G (Qn G 0)) = 1 := by
  rw [xind_Qn]; simp

variable {g : Fin 3 → G}

/-- The poset `P^{(0)} * ⋯ * P^{(n)} * Q_{m-n-1} G` of Theorem 3.18. -/
abbrev SharpQ (G : Type u) (g : Fin 3 → G) (n d : ℕ) : Type u :=
  Copies (n + 1) (UEx G g) ⊕ₗ Copies d (Qn G 0)

/-- `Q₁ = P₁^{(0)} * ⋯ * P₁^{(n)} * Q_{m-n-1} G`. -/
def SharpQ.Q₁ (n d : ℕ) : SubMulAction G (SharpQ G g n d) where
  carrier := {z | Sum.elim (fun c => c.pt ∈ UEx.P₁ g) (fun _ => True) (ofLex z)}
  smul_mem' a z h := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c
    · exact (UEx.P₁ g).smul_mem a h
    · trivial

/-- `Q₂ = P₂^{(0)} * ⋯ * P₂^{(n)}`. -/
def SharpQ.Q₂ (n d : ℕ) : SubMulAction G (SharpQ G g n d) where
  carrier := {z | Sum.elim (fun c => c.pt ∈ UEx.P₂ g) (fun _ => False) (ofLex z)}
  smul_mem' a z h := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c
    · exact (UEx.P₂ g).smul_mem a h
    · exact h

/-- The sign on `Q`. -/
def SharpQ.sign (n d : ℕ) (z : SharpQ G g n d) : G :=
  Sum.elim (fun c => c.pt.sign) (fun c => c.pt.sign) (ofLex z)

/-- The value on `Q₁`: the copy index, shifted by `n + 1` on `Q_{m-n-1} G`. -/
def SharpQ.val₁ (n d : ℕ) (z : SharpQ G g n d) : ℕ :=
  Sum.elim (fun c => (c.idx : ℕ)) (fun c => n + 1 + c.idx) (ofLex z)

/-- The value on `Q₂`: the copy index. -/
def SharpQ.val₂ (n d : ℕ) (z : SharpQ G g n d) : ℕ :=
  Sum.elim (fun c => (c.idx : ℕ)) (fun _ => 0) (ofLex z)

omit [Group G] in
theorem Qn.eq_of_le_zero {p q : Qn G 0} (h : p ≤ q) : p = q :=
  Qn.eq_of_le_of_val_eq h (Fin.ext (by have := p.val.isLt; have := q.val.isLt; omega))

theorem SharpQ.isXMap_Q₁ (n d : ℕ) :
    IsXMap ((SharpQ.Q₁ (g := g) n d : SubMulAction G _) : Set (SharpQ G g n d))
      (SharpQ.sign n d) (SharpQ.val₁ n d) (n + d) := by
  refine ⟨fun a z _ => ?_, fun a z _ => ?_, fun z _ => ?_, fun z hz w hw h => ?_⟩
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c <;> rfl
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c <;> rfl
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c
    · show (c.idx : ℕ) ≤ n + d; have := c.idx.isLt; omega
    · show n + 1 + (c.idx : ℕ) ≤ n + d; have := c.idx.isLt; omega
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    obtain ⟨w, rfl⟩ := toLex.surjective w
    rcases z with c | c <;> rcases w with d | d
    · rcases Lex.inl_le_inl_iff.mp h with h | ⟨h, h'⟩
      · exact .inr h
      · exact .inl ⟨UEx.sign_eq_of_le_of_mem_P₁ hz hw h', congrArg Fin.val h⟩
    · refine .inr (show (c.idx : ℕ) < n + 1 + d.idx from ?_)
      have := c.idx.isLt; omega
    · exact absurd h Lex.not_inr_le_inl
    · rcases Lex.inr_le_inr_iff.mp h with h | ⟨h, h'⟩
      · exact .inr (show n + 1 + (c.idx : ℕ) < n + 1 + d.idx from by
          have : (c.idx : ℕ) < d.idx := h; omega)
      · exact .inl ⟨congrArg Qn.sign (Qn.eq_of_le_zero h'),
          show n + 1 + (c.idx : ℕ) = n + 1 + d.idx by rw [h]⟩

theorem SharpQ.isXMap_Q₂ (n d : ℕ) :
    IsXMap ((SharpQ.Q₂ (g := g) n d : SubMulAction G _) : Set (SharpQ G g n d))
      (SharpQ.sign n d) (SharpQ.val₂ n d) n := by
  refine ⟨fun a z _ => ?_, fun a z _ => ?_, fun z hz => ?_, fun z hz w hw h => ?_⟩
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c <;> rfl
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c <;> rfl
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c
    · show (c.idx : ℕ) ≤ n; have := c.idx.isLt; omega
    · exact hz.elim
  · obtain ⟨z, rfl⟩ := toLex.surjective z
    obtain ⟨w, rfl⟩ := toLex.surjective w
    rcases z with c | c
    · rcases w with d | d
      · rcases Lex.inl_le_inl_iff.mp h with h | ⟨h, h'⟩
        · exact .inr h
        · exact .inl ⟨UEx.sign_eq_of_le_of_mem_P₂ hz hw h', congrArg Fin.val h⟩
      · exact hw.elim
    · exact hz.elim

/-- The copies of `P₁` and of `Q_0 G` inside `Q₁`. -/
def SharpQ.embed₁ (n d : ℕ) :
    GMap G (Copies (n + 1) (UEx.P₁ g) ⊕ₗ Copies d (Qn G 0)) (SharpQ.Q₁ (g := g) n d) where
  toFun z := ⟨Sum.elim (fun c => toLex (inl ⟨c.idx, c.pt.1⟩)) (fun c => toLex (inr c)) (ofLex z),
    by
      obtain ⟨z, rfl⟩ := toLex.surjective z
      rcases z with c | c
      · exact c.pt.2
      · trivial⟩
  monotone' z w h := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    obtain ⟨w, rfl⟩ := toLex.surjective w
    rcases z with c | c <;> rcases w with d | d
    · have h1 : c ≤ d := Lex.inl_le_inl_iff.mp h
      exact Lex.inl_le_inl_iff.mpr h1
    · exact Lex.inl_le_inr _ _
    · exact absurd h Lex.not_inr_le_inl
    · exact Lex.inr_le_inr_iff.mpr (Lex.inr_le_inr_iff.mp h)
  map_smul' a z := by
    obtain ⟨z, rfl⟩ := toLex.surjective z
    rcases z with c | c <;> rfl

/-- The copies of `P₂` inside `Q₂`. -/
def SharpQ.embed₂ (n d : ℕ) : GMap G (Copies (n + 1) (UEx.P₂ g)) (SharpQ.Q₂ (g := g) n d) where
  toFun c := ⟨toLex (inl ⟨c.idx, c.pt.1⟩), c.pt.2⟩
  monotone' _ _ h := Lex.inl_le_inl_iff.mpr h
  map_smul' _ _ := rfl

theorem SharpQ.mem_Q₁_or_mem_Q₂ {n d : ℕ} (z : SharpQ G g n d) :
    z ∈ SharpQ.Q₁ (g := g) n d ∨ z ∈ SharpQ.Q₂ (g := g) n d := by
  obtain ⟨z, rfl⟩ := toLex.surjective z
  rcases z with c | c
  · exact UEx.mem_P₁_or_mem_P₂ c.pt
  · exact .inl trivial

/-- **Theorem 3.18** of arXiv:2605.12909 (second part): for a group with at least three elements
and `m ≥ n`, there is a free `G`-poset `Q = Q₁ ∪ Q₂` with `xind Q₁ = m`, `xind Q₂ = n` and
`xind Q = m + 2 (n + 1)`, so Theorem 1.4 (a) is sharp. -/
theorem exists_sharp_union (hG : 3 ≤ ENat.card G) {m n : ℕ} (hnm : n ≤ m) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)) (Q₁ Q₂ : SubMulAction G Q),
      IsFreeAction G Q ∧ (∀ q, q ∈ Q₁ ∨ q ∈ Q₂) ∧ xind G Q₁ = m ∧ xind G Q₂ = n ∧
        xind G Q = (m + 2 * (n + 1) : ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨g, hg⟩ := exists_injective_fin_three hG
  have : Nontrivial G := ⟨⟨g 0, g 1, fun h => absurd (hg h) (by decide)⟩⟩
  have hP₁ : WithBot.succ (xind G (UEx.P₁ g)) = 1 := by rw [UEx.xind_P₁]; rfl
  have hP₂ : WithBot.succ (xind G (UEx.P₂ g)) = 1 := by rw [UEx.xind_P₂]; rfl
  have hP : WithBot.succ (xind G (UEx G g)) = 3 := by rw [UEx.xind_eq_two hg]; rfl
  refine ⟨SharpQ G g n d, inferInstance, inferInstance, inferInstance, SharpQ.Q₁ n d,
    SharpQ.Q₂ n d, isFreeAction_lexSum (Copies.isFreeAction UEx.isFreeAction)
      (Copies.isFreeAction Qn.isFreeAction), SharpQ.mem_Q₁_or_mem_Q₂, ?_, ?_, ?_⟩
  · refine le_antisymm ((xind_le_iff_isXMap _).mpr ⟨_, _, SharpQ.isXMap_Q₁ n d⟩) ?_
    have h := xind_mono (SharpQ.embed₁ (g := g) n d)
    have e : WithBot.succ (xind G (Copies (n + 1) (UEx.P₁ g) ⊕ₗ Copies d (Qn G 0))) =
        (n + d + 1 : ℕ) := by
      rw [succ_xind_lexSum, Copies.succ_xind_copies, Copies.succ_xind_copies, hP₁,
        succ_xind_Qn_zero]
      push_cast
      ring
    rwa [xind_eq_of_succ_eq e] at h
  · refine le_antisymm ((xind_le_iff_isXMap _).mpr ⟨_, _, SharpQ.isXMap_Q₂ n d⟩) ?_
    have h := xind_mono (SharpQ.embed₂ (g := g) n d)
    have e : WithBot.succ (xind G (Copies (n + 1) (UEx.P₂ g))) = (n + 1 : ℕ) := by
      rw [Copies.succ_xind_copies, hP₂]
      push_cast
      ring
    rwa [xind_eq_of_succ_eq e] at h
  · refine xind_eq_of_succ_eq ?_
    rw [succ_xind_lexSum, Copies.succ_xind_copies, Copies.succ_xind_copies, hP, succ_xind_Qn_zero]
    push_cast
    ring

end Sharp

end TopComb.CrossIndexG
