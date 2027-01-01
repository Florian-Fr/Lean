module

public import TopComb.CrossIndexG.Basic
public import Mathlib.Order.Sum.Order
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Order.Group.Action.Synonym
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Lattice.Nat

/-!
# The cross-index of a join of posets

**Proposition 3.2** of arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index
through the lens of the cross-index*): for free `G`-posets `P` and `Q`,
`xind (P * Q) = xind P + xind Q + 1`.

The join `P * Q` is Mathlib's lexicographic sum `P ⊕ₗ Q`: the orders of `P` and `Q`, and every
element of `P` below every element of `Q`. The action of `G` on `P ⊕ₗ Q` is the action on the
summands (`Lex.instMulAction'` of the action on `P ⊕ Q`).

* `lexSum_covariant`, `isFreeAction_lexSum`: `P ⊕ₗ Q` is a (free) `G`-poset.
* `GMap.lexSum f f'`: the join `P ⊕ₗ Q → Q_{a + b + 1} G` of `G`-maps `f : P → Q_a G` and
  `f' : Q → Q_b G`; `Qn.joinMap`, `Qn.splitMap`: `Q_a G * Q_b G ≅ Q_{a + b + 1} G`.
* `succ_xind_lexSum`: Proposition 3.2 for a nontrivial group `G` in the shifted form
  `xind (P * Q) + 1 = (xind P + 1) + (xind Q + 1)` in `ℕ∞` (`WithBot.succ`), which includes empty
  posets (with `xind ∅ = -1`) and infinite cross-indices; `xind_lexSum`: the printed form in
  `WithBot ℕ∞` for nonempty `P` and `Q`.

Freeness is not needed: if `G` fixes a point, both sides are `⊤`. A nontrivial group is the
standing assumption of the paper; for the trivial group every nonempty poset has cross-index `0`.
-/

@[expose] public section

namespace TopComb.CrossIndexG

open Sum

variable {G : Type*} [Group G] {P Q : Type*} [MulAction G P] [MulAction G Q]

/-! ### The join as a `G`-poset -/

@[simp] theorem smul_toLex_inl (g : G) (p : P) :
    g • (toLex (inl p) : P ⊕ₗ Q) = toLex (inl (g • p)) := rfl

@[simp] theorem smul_toLex_inr (g : G) (q : Q) :
    g • (toLex (inr q) : P ⊕ₗ Q) = toLex (inr (g • q)) := rfl

/-- The join of free `G`-posets is free. -/
theorem isFreeAction_lexSum (hP : IsFreeAction G P) (hQ : IsFreeAction G Q) :
    IsFreeAction G (P ⊕ₗ Q) := by
  intro g a h
  obtain ⟨a, rfl⟩ := toLex.surjective a
  rcases a with p | q
  · exact hP (inl_injective (toLex.injective h))
  · exact hQ (inr_injective (toLex.injective h))

variable [Preorder P] [Preorder Q]

/-- The join of `G`-posets is a `G`-poset. -/
instance lexSum_covariant [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] : CovariantClass G (P ⊕ₗ Q) (· • ·) (· ≤ ·) := by
  refine ⟨fun g a b h => ?_⟩
  obtain ⟨a, rfl⟩ := toLex.surjective a
  obtain ⟨b, rfl⟩ := toLex.surjective b
  rcases a with p | q <;> rcases b with p' | q'
  · exact Lex.inl_le_inl_iff.mpr (gsmul_le_gsmul g (Lex.inl_le_inl_iff.mp h))
  · exact Lex.inl_le_inr _ _
  · exact absurd h Lex.not_inr_le_inl
  · exact Lex.inr_le_inr_iff.mpr (gsmul_le_gsmul g (Lex.inr_le_inr_iff.mp h))

/-- The inclusion `P → P * Q`. -/
def GMap.inlLex : GMap G P (P ⊕ₗ Q) :=
  ⟨⟨fun p => toLex (inl p), fun _ _ h => Lex.inl_le_inl_iff.mpr h⟩, fun _ _ => rfl⟩

/-- The inclusion `Q → P * Q`. -/
def GMap.inrLex : GMap G Q (P ⊕ₗ Q) :=
  ⟨⟨fun q => toLex (inr q), fun _ _ h => Lex.inr_le_inr_iff.mpr h⟩, fun _ _ => rfl⟩

/-- `P * Q → Q` for an empty `P`. -/
def GMap.lexSumOfIsEmptyLeft [IsEmpty P] : GMap G (P ⊕ₗ Q) Q :=
  ⟨⟨fun a => Sum.elim (fun p : P => (isEmptyElim p : Q)) (fun q : Q => q) (ofLex a), fun a b h => by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases a with p | q
    · exact isEmptyElim p
    rcases b with p' | q'
    · exact isEmptyElim p'
    exact Lex.inr_le_inr_iff.mp h⟩, fun g a => by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    rcases a with p | q
    · exact isEmptyElim p
    · rfl⟩

/-- `P * Q → P` for an empty `Q`. -/
def GMap.lexSumOfIsEmptyRight [IsEmpty Q] : GMap G (P ⊕ₗ Q) P :=
  ⟨⟨fun a => Sum.elim (fun p : P => p) (fun q : Q => (isEmptyElim q : P)) (ofLex a), fun a b h => by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases b with p' | q'
    · rcases a with p | q
      · exact Lex.inl_le_inl_iff.mp h
      · exact absurd h Lex.not_inr_le_inl
    · exact isEmptyElim q'⟩, fun g a => by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    rcases a with p | q
    · rfl
    · exact isEmptyElim q⟩

/-! ### Joins of maps -/

/-- The join `P * Q → Q_{a + b + 1} G` of `G`-maps `f : P → Q_a G` and `f' : Q → Q_b G`: the
values of `f'` are shifted by `a + 1`. -/
def GMap.lexSum {a b : ℕ} (f : GMap G P (Qn G a)) (f' : GMap G Q (Qn G b)) :
    GMap G (P ⊕ₗ Q) (Qn G (a + b + 1)) :=
  GMap.ofSignVal (fun x => Sum.elim (fun p => (f p).sign) (fun q => (f' q).sign) (ofLex x))
    (fun x => Sum.elim (fun p => ⟨(f p).val, by omega⟩)
      (fun q => ⟨a + 1 + (f' q).val, by omega⟩) (ofLex x))
    (fun g x => by
      obtain ⟨x, rfl⟩ := toLex.surjective x
      rcases x with p | q
      · exact f.sign_smul g p
      · exact f'.sign_smul g q)
    (fun g x => by
      obtain ⟨x, rfl⟩ := toLex.surjective x
      rcases x with p | q
      · have h : ((f (g • p)).val : ℕ) = (f p).val := Fin.val_eq_of_eq (f.val_smul g p)
        exact Fin.ext h
      · exact Fin.ext (congrArg (fun x : Fin (b + 1) => a + 1 + x.val) (f'.val_smul g q)))
    (fun x y h => by
      obtain ⟨x, rfl⟩ := toLex.surjective x
      obtain ⟨y, rfl⟩ := toLex.surjective y
      rcases x with p | q <;> rcases y with p' | q'
      · rcases f.monotone (Lex.inl_le_inl_iff.mp h) with h' | h'
        · exact .inl ⟨congrArg Qn.sign h', Fin.ext (congrArg (fun x => (Qn.val x : ℕ)) h')⟩
        · exact .inr h'
      · have := (f p).val.is_lt
        exact .inr (show ((f p).val : ℕ) < a + 1 + (f' q').val by omega)
      · exact absurd h Lex.not_inr_le_inl
      · rcases f'.monotone (Lex.inr_le_inr_iff.mp h) with h' | h'
        · exact .inl ⟨congrArg Qn.sign h',
            Fin.ext (congrArg (fun x => a + 1 + (Qn.val x : ℕ)) h')⟩
        · have h'' : ((f' q).val : ℕ) < (f' q').val := h'
          exact .inr (show a + 1 + ((f' q).val : ℕ) < a + 1 + (f' q').val by omega))

/-- `Q_a G * Q_b G → Q_{a + b + 1} G`. -/
def Qn.joinMap (a b : ℕ) : GMap G (Qn G a ⊕ₗ Qn G b) (Qn G (a + b + 1)) :=
  GMap.lexSum (GMap.id G _) (GMap.id G _)

/-- `Q_{a + b + 1} G → Q_a G * Q_b G`, inverse to `Qn.joinMap`. -/
def Qn.splitMap (a b : ℕ) : GMap G (Qn G (a + b + 1)) (Qn G a ⊕ₗ Qn G b) :=
  ⟨⟨fun x => if h : (x.val : ℕ) ≤ a then toLex (inl ⟨x.sign, ⟨x.val, by omega⟩⟩)
      else toLex (inr ⟨x.sign, ⟨x.val - (a + 1), by omega⟩⟩), fun x y hxy => by
    rcases hxy with rfl | hxy
    · exact le_rfl
    have hxy' : (x.val : ℕ) < y.val := hxy
    by_cases hx : (x.val : ℕ) ≤ a <;> by_cases hy : (y.val : ℕ) ≤ a <;>
      simp only [hx, hy, dite_true, dite_false]
    · exact Lex.inl_le_inl_iff.mpr (.inr (show (x.val : ℕ) < y.val from hxy'))
    · exact Lex.inl_le_inr _ _
    · omega
    · exact Lex.inr_le_inr_iff.mpr
        (.inr (show (x.val : ℕ) - (a + 1) < (y.val : ℕ) - (a + 1) by omega))⟩, fun g x => by
    by_cases hx : (x.val : ℕ) ≤ a
    · simp only [Qn.smul_val, hx, dite_true]; rfl
    · simp only [Qn.smul_val, hx, dite_false]; rfl⟩

/-! ### Proposition 3.2 -/

variable [Nontrivial G]

/-- In a `G`-map `P * Q → Q_t G`, values on `P` are below values on `Q`. -/
theorem GMap.val_inl_lt_val_inr {t : ℕ} (ψ : GMap G (P ⊕ₗ Q) (Qn G t)) (p : P) (q : Q) :
    (ψ (toLex (inl p))).val < (ψ (toLex (inr q))).val := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine Qn.val_lt_of_le_of_le_smul hg (ψ.monotone (Lex.inl_le_inr p q)) ?_
  rw [← ψ.map_smul]
  exact ψ.monotone (Lex.inl_le_inr _ _)

/-- A `G`-map `P * Q → Q_t G` with `P` and `Q` nonempty splits into maps `P → Q_m G` and
`Q → Q_{t - m - 1} G` with `m < t`. -/
theorem exists_split_of_map [Nonempty P] [Nonempty Q] {t : ℕ}
    (ψ : GMap G (P ⊕ₗ Q) (Qn G t)) : ∃ m < t,
      Nonempty (GMap G P (Qn G m)) ∧ Nonempty (GMap G Q (Qn G (t - m - 1))) := by
  let S : Set ℕ := Set.range fun p : P => ((ψ (toLex (inl p))).val : ℕ)
  have hbdd : BddAbove S := ⟨t, by rintro _ ⟨p, rfl⟩; exact Nat.lt_succ_iff.mp (Fin.is_lt _)⟩
  have hne : S.Nonempty := Set.range_nonempty _
  obtain ⟨M, ⟨p₀, hp₀⟩, hmax⟩ : ∃ M ∈ S, ∀ x ∈ S, x ≤ M :=
    ⟨sSup S, Nat.sSup_mem hne hbdd, fun x hx => le_csSup hbdd hx⟩
  have hle : ∀ p : P, ((ψ (toLex (inl p))).val : ℕ) ≤ M := fun p => hmax _ ⟨p, rfl⟩
  have hgt : ∀ q : Q, M < ((ψ (toLex (inr q))).val : ℕ) := fun q => by
    have := ψ.val_inl_lt_val_inr p₀ q
    simp only at hp₀
    rw [← hp₀]
    exact this
  have hMt : M < t := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    have := hgt q
    have := (ψ (toLex (inr q))).val.is_lt
    omega
  refine ⟨M, hMt, ⟨GMap.ofSignVal (fun p => (ψ (toLex (inl p))).sign)
    (fun p => ⟨(ψ (toLex (inl p))).val, by have := hle p; omega⟩)
    (fun g p => ψ.sign_smul g (toLex (inl p)))
    (fun g p => by
      have h : ((ψ (toLex (inl (g • p)))).val : ℕ) = (ψ (toLex (inl p))).val :=
        Fin.val_eq_of_eq (ψ.val_smul g (toLex (inl p)))
      exact Fin.ext h) fun p p' h => ?_⟩,
    ⟨GMap.ofSignVal (fun q => (ψ (toLex (inr q))).sign)
    (fun q => ⟨(ψ (toLex (inr q))).val - (M + 1), by
      have := (ψ (toLex (inr q))).val.is_lt; omega⟩)
    (fun g q => ψ.sign_smul g (toLex (inr q)))
    (fun g q => Fin.ext (congrArg (fun x : Fin (t + 1) => (x : ℕ) - (M + 1))
      (ψ.val_smul g (toLex (inr q))))) fun q q' h => ?_⟩⟩
  · rcases ψ.monotone (Lex.inl_le_inl_iff.mpr h) with h' | h'
    · exact .inl ⟨congrArg Qn.sign h', Fin.ext (congrArg (fun x => (Qn.val x : ℕ)) h')⟩
    · exact .inr h'
  · rcases ψ.monotone (Lex.inr_le_inr_iff.mpr h) with h' | h'
    · exact .inl ⟨congrArg Qn.sign h',
        Fin.ext (congrArg (fun x => (Qn.val x : ℕ) - (M + 1)) h')⟩
    · right
      have h1 := hgt q
      have h2 : ((ψ (toLex (inr q))).val : ℕ) < (ψ (toLex (inr q'))).val := h'
      show ((ψ (toLex (inr q))).val : ℕ) - (M + 1) < ((ψ (toLex (inr q'))).val : ℕ) - (M + 1)
      omega

/-- **Proposition 3.2**, shifted form: `xind (P * Q) + 1 = (xind P + 1) + (xind Q + 1)` in `ℕ∞`
for a nontrivial group `G`, including empty posets and infinite cross-indices. -/
theorem succ_xind_lexSum :
    WithBot.succ (xind G (P ⊕ₗ Q)) = WithBot.succ (xind G P) + WithBot.succ (xind G Q) := by
  refine le_antisymm ?_ ?_
  · refine Z2.withBotSucc_le_add_of_nat_bounds (fun h => ?_) (fun h => ?_) fun m n hm hn => ?_
    · have : IsEmpty P := xind_eq_bot_iff.mp h
      exact xind_mono GMap.lexSumOfIsEmptyLeft
    · have : IsEmpty Q := xind_eq_bot_iff.mp h
      exact xind_mono GMap.lexSumOfIsEmptyRight
    · obtain ⟨f⟩ := xind_le_iff.mp hm
      obtain ⟨f'⟩ := xind_le_iff.mp hn
      exact xind_le_of_map (GMap.lexSum f f')
  · refine Z2.add_withBotSucc_le_of_nat_bounds (xind_mono GMap.inlLex) (xind_mono GMap.inrLex)
      fun m n hm hn => ?_
    have : Nonempty P := not_isEmpty_iff.mp fun h => by
      rw [xind_eq_bot_iff.mpr h] at hm; exact absurd hm (by simp)
    have : Nonempty Q := not_isEmpty_iff.mp fun h => by
      rw [xind_eq_bot_iff.mpr h] at hn; exact absurd hn (by simp)
    refine natCast_le_xind_iff.mpr fun t ht => ⟨fun ψ => ?_⟩
    obtain ⟨k, hk, ⟨f⟩, ⟨f'⟩⟩ := exists_split_of_map ψ
    have h1 : (m : WithBot ℕ∞) ≤ k := hm.trans (xind_le_of_map f)
    have h2 : (n : WithBot ℕ∞) ≤ (t - k - 1 : ℕ) := hn.trans (xind_le_of_map f')
    have h1' : m ≤ k := by exact_mod_cast h1
    have h2' : n ≤ t - k - 1 := by exact_mod_cast h2
    omega

/-- **Proposition 3.2.** For nonempty `G`-posets `P` and `Q` and a nontrivial group `G`,
`xind (P * Q) = xind P + xind Q + 1`. -/
theorem xind_lexSum [Nonempty P] [Nonempty Q] :
    xind G (P ⊕ₗ Q) = xind G P + xind G Q + 1 := by
  have h := succ_xind_lexSum (G := G) (P := P) (Q := Q)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := P))
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := Q))
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := P ⊕ₗ Q))
  rw [← ha, ← hb, ← hc] at h ⊢
  simp only [WithBot.succ_coe, Order.succ_eq_add_one] at h
  have h' : c = a + b + 1 := by
    have : c + 1 = (a + b + 1) + 1 := by rw [h]; ring
    exact (WithTop.add_right_inj ENat.one_ne_top).mp this
  rw [h']
  norm_cast

end TopComb.CrossIndexG
