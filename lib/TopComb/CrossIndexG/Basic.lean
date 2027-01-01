module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import TopComb.Index.JoinValues
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# The cross-index of a `G`-poset

Definitions of arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through
the lens of the cross-index*), Section 1, for an arbitrary group `G`.

* A `G`-poset is a preorder `P` with `[MulAction G P]` and
  `[CovariantClass G P (· • ·) (· ≤ ·)]` (the action preserves the order); it is free if
  `IsFreeAction G P` (PaperLib's predicate: `g • p = p` forces `g = 1`).
* `GMap G P Q`: the `G`-maps, order-preserving maps that commute with the actions.
* `Qn G n`: the poset `Q_n G = G × {0, …, n}` with `(g, i) < (h, j)` iff `i < j` and the action
  `g • (h, i) = (g h, i)`; `sign` and `val` are the two coordinates.
* `xind G P`: the cross-index, the least `n` with a `G`-map `P → Q_n G`, with values in
  `WithBot ℕ∞` as `TopComb.GIndex.gIndex`: `⊥` (standing for `-1`) for the empty poset and `⊤` if
  there is no such map (for instance if `G` fixes a point, `xind_eq_top_of_smul_eq`).
  Join and union formulas are stated with `WithBot.succ (xind G P)`, that is `xind P + 1` in `ℕ∞`.
* `GMap.ofSignVal`: a `G`-map to `Q_n G` from an equivariant sign `P → G` and an invariant value
  `P → Fin (n + 1)`; `xind_le_iff`, `xind_le_zero_iff`, `xind_mono`, `xind_subMulAction_le`.

`G`-invariant subposets are the `SubMulAction`s `A` of `P`, with the induced order and action.
-/

@[expose] public section

namespace TopComb.CrossIndexG

/-! ### `G`-posets -/

section GPoset

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  [CovariantClass G P (· • ·) (· ≤ ·)]

theorem gsmul_le_gsmul {p q : P} (g : G) (h : p ≤ q) : g • p ≤ g • q :=
  CovariantClass.elim g h

theorem gsmul_le_gsmul_iff (g : G) {p q : P} : g • p ≤ g • q ↔ p ≤ q :=
  ⟨fun h => by simpa using gsmul_le_gsmul g⁻¹ h, gsmul_le_gsmul g⟩

theorem gsmul_lt_gsmul_iff (g : G) {p q : P} : g • p < g • q ↔ p < q := by
  simp only [lt_iff_le_not_ge, gsmul_le_gsmul_iff]

theorem gsmul_lt_gsmul {p q : P} (g : G) (h : p < q) : g • p < g • q :=
  (gsmul_lt_gsmul_iff g).mpr h

/-- A `G`-invariant subposet is a `G`-poset. -/
instance subMulAction_covariant (A : SubMulAction G P) : CovariantClass G A (· • ·) (· ≤ ·) :=
  ⟨fun g _ _ h => show g • (_ : P) ≤ g • (_ : P) from gsmul_le_gsmul g h⟩

omit [Preorder P] [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- A `G`-invariant subset of a free `G`-poset is free. -/
theorem isFreeAction_subMulAction (hP : IsFreeAction G P) (A : SubMulAction G P) :
    IsFreeAction G A := fun _ _ h => hP (congrArg Subtype.val h)

end GPoset

/-! ### `G`-maps -/

/-- A **`G`-map** of `G`-posets: an order-preserving map that commutes with the actions. -/
structure GMap (G : Type*) (P Q : Type*) [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    extends P →o Q where
  /-- The map commutes with the actions. -/
  map_smul' : ∀ (g : G) (p : P), toFun (g • p) = g • toFun p

namespace GMap

variable {G : Type*} {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R] [SMul G P]
  [SMul G Q] [SMul G R]

instance : FunLike (GMap G P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨f, hf⟩, hfs⟩
    rcases g with ⟨⟨g, hg⟩, hgs⟩
    cases h
    rfl

@[ext] theorem ext {f f' : GMap G P Q} (h : ∀ p, f p = f' p) : f = f' :=
  DFunLike.ext _ _ h

theorem monotone (f : GMap G P Q) : Monotone f := f.monotone'

theorem map_smul (f : GMap G P Q) (g : G) (p : P) : f (g • p) = g • f p := f.map_smul' g p

@[simp] theorem coe_mk (f : P →o Q) (h) : ((⟨f, h⟩ : GMap G P Q) : P → Q) = f := rfl

/-- The identity `G`-map. -/
def id (G : Type*) (P : Type*) [Preorder P] [SMul G P] : GMap G P P :=
  ⟨OrderHom.id, fun _ _ => rfl⟩

/-- The composition of `G`-maps. -/
def comp (f : GMap G Q R) (f' : GMap G P Q) : GMap G P R :=
  ⟨f.toOrderHom.comp f'.toOrderHom, fun g p => by
    change f (f' (g • p)) = g • f (f' p)
    rw [f'.map_smul, f.map_smul]⟩

@[simp] theorem comp_apply (f : GMap G Q R) (f' : GMap G P Q) (p : P) :
    f.comp f' p = f (f' p) := rfl

@[simp] theorem id_apply (p : P) : GMap.id G P p = p := rfl

/-- The `G`-map from an empty poset. -/
def ofIsEmpty [IsEmpty P] : GMap G P Q :=
  ⟨⟨isEmptyElim, fun a => isEmptyElim a⟩, fun _ a => isEmptyElim a⟩

end GMap

/-- The inclusion of a `G`-invariant subposet as a `G`-map. -/
def GMap.subtype {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
    (A : SubMulAction G P) : GMap G A P :=
  ⟨⟨Subtype.val, fun _ _ h => h⟩, fun _ _ => rfl⟩

/-- The inclusion of `G`-invariant subposets `A ≤ B` as a `G`-map. -/
def GMap.inclusion {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
    {A B : SubMulAction G P} (h : A ≤ B) : GMap G A B :=
  ⟨⟨fun a => ⟨a.1, h a.2⟩, fun _ _ h => h⟩, fun _ _ => rfl⟩

/-- The restriction of a `G`-map to a `G`-invariant subposet. -/
def GMap.restrict {G : Type*} [Group G] {P Q : Type*} [Preorder P] [MulAction G P] [Preorder Q]
    [MulAction G Q] (f : GMap G P Q) (A : SubMulAction G P) : GMap G A Q :=
  f.comp (GMap.subtype A)

/-! ### The poset `Q_n G` -/

/-- The `G`-poset **`Q_n G`** with underlying set `G × {0, …, n}`: `(g, i) < (h, j)` iff `i < j`,
and `G` acts by left multiplication on the sign `g`. -/
@[ext] structure Qn (G : Type*) (n : ℕ) where
  /-- The sign `g` of `(g, i)`. -/
  sign : G
  /-- The value `i` of `(g, i)`. -/
  val : Fin (n + 1)
deriving DecidableEq

namespace Qn

variable {G : Type*} {n : ℕ}

/-- `Q_n G` is `G × Fin (n + 1)` as a type. -/
def equivProd : Qn G n ≃ G × Fin (n + 1) where
  toFun p := (p.sign, p.val)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype G] : Fintype (Qn G n) := Fintype.ofEquiv _ equivProd.symm

instance [Finite G] : Finite (Qn G n) := Finite.of_equiv _ equivProd.symm

instance [Nonempty G] : Nonempty (Qn G n) := ⟨⟨Classical.arbitrary G, 0⟩⟩

/-- The order of `Q_n G`: `p ≤ q` iff `p = q` or the value of `p` is smaller. -/
instance : PartialOrder (Qn G n) where
  le p q := p = q ∨ p.val < q.val
  le_refl p := .inl rfl
  le_trans p q r := by
    rintro (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
  le_antisymm p q := by
    rintro (rfl | h) (h' | h')
    exacts [rfl, rfl, h'.symm, absurd h' h.asymm]

theorem le_iff {p q : Qn G n} : p ≤ q ↔ p = q ∨ p.val < q.val := Iff.rfl

theorem lt_iff {p q : Qn G n} : p < q ↔ p.val < q.val := by
  rw [lt_iff_le_and_ne, le_iff]
  constructor
  · rintro ⟨h | h, hne⟩
    exacts [absurd h hne, h]
  · intro h
    exact ⟨.inr h, fun h' => by rw [h'] at h; exact lt_irrefl _ h⟩

theorem val_le_of_le {p q : Qn G n} (h : p ≤ q) : p.val ≤ q.val := by
  rcases h with rfl | h
  exacts [le_rfl, h.le]

/-- Elements with the same value are comparable only if they are equal. -/
theorem eq_of_le_of_val_eq {p q : Qn G n} (h : p ≤ q) (hv : p.val = q.val) : p = q := by
  rcases h with h | h
  exacts [h, absurd hv h.ne]

variable [Group G]

instance : MulAction G (Qn G n) where
  smul g p := ⟨g * p.sign, p.val⟩
  one_smul p := by ext <;> simp [HSMul.hSMul]
  mul_smul g h p := by ext <;> simp [HSMul.hSMul, mul_assoc]

@[simp] theorem smul_sign (g : G) (p : Qn G n) : (g • p).sign = g * p.sign := rfl

@[simp] theorem smul_val (g : G) (p : Qn G n) : (g • p).val = p.val := rfl

@[simp] theorem smul_mk (g h : G) (i : Fin (n + 1)) : g • (⟨h, i⟩ : Qn G n) = ⟨g * h, i⟩ := rfl

instance : CovariantClass G (Qn G n) (· • ·) (· ≤ ·) :=
  ⟨fun g p q h => by
    rcases h with rfl | h
    exacts [le_rfl, .inr h]⟩

/-- `G` acts freely on `Q_n G`. -/
theorem isFreeAction : IsFreeAction G (Qn G n) := fun g p h => by
  have := congrArg sign h
  simpa using this

/-- If `p ≤ q` and `p ≤ g • q` with `g ≠ 1`, then the value of `p` is smaller than that of `q`. -/
theorem val_lt_of_le_of_le_smul {p q : Qn G n} {g : G} (hg : g ≠ 1) (h : p ≤ q)
    (h' : p ≤ g • q) : p.val < q.val := by
  rcases h with rfl | h
  · rcases h' with h' | h'
    · exact absurd (isFreeAction h'.symm) hg
    · exact absurd h' (lt_irrefl _)
  · exact h

/-- The inclusion `Q_m G → Q_n G` for `m ≤ n`. -/
def incl {m : ℕ} (n : ℕ) (h : m ≤ n) : GMap G (Qn G m) (Qn G n) :=
  ⟨⟨fun p => ⟨p.sign, Fin.castLE (by omega) p.val⟩, fun p q hpq => by
    rcases hpq with rfl | hpq
    exacts [le_rfl, .inr hpq]⟩, fun _ _ => rfl⟩

end Qn

/-! ### `G`-maps to `Q_n G` from signs and values -/

section SignVal

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P] {n : ℕ}

/-- A `G`-map to `Q_n G` from an equivariant sign `s : P → G` and an invariant value
`v : P → Fin (n + 1)` such that `p ≤ q` gives equal sign and value, or a smaller value. -/
def GMap.ofSignVal (s : P → G) (v : P → Fin (n + 1)) (hs : ∀ (g : G) p, s (g • p) = g * s p)
    (hv : ∀ (g : G) p, v (g • p) = v p)
    (hmono : ∀ p q, p ≤ q → (s p = s q ∧ v p = v q) ∨ v p < v q) : GMap G P (Qn G n) :=
  ⟨⟨fun p => ⟨s p, v p⟩, fun p q h => by
    rcases hmono p q h with ⟨h1, h2⟩ | h
    · exact .inl (show (⟨s p, v p⟩ : Qn G n) = ⟨s q, v q⟩ by rw [h1, h2])
    · exact .inr h⟩, fun g p => by
    change (⟨s (g • p), v (g • p)⟩ : Qn G n) = ⟨g * s p, v p⟩
    rw [hs, hv]⟩

@[simp] theorem GMap.ofSignVal_apply (s : P → G) (v : P → Fin (n + 1)) (hs hv hmono) (p : P) :
    GMap.ofSignVal s v hs hv hmono p = ⟨s p, v p⟩ := rfl

/-- The sign of a `G`-map to `Q_n G` is equivariant. -/
theorem GMap.sign_smul (f : GMap G P (Qn G n)) (g : G) (p : P) :
    (f (g • p)).sign = g * (f p).sign := by
  rw [f.map_smul]; rfl

/-- The value of a `G`-map to `Q_n G` is invariant. -/
theorem GMap.val_smul (f : GMap G P (Qn G n)) (g : G) (p : P) : (f (g • p)).val = (f p).val := by
  rw [f.map_smul]; rfl

end SignVal

/-! ### The cross-index -/

section XInd

variable (G : Type*) [Group G] (P : Type*) [Preorder P] [MulAction G P]

open Classical in
/-- **The cross-index** `xind P` of a `G`-poset: the least `n` with a `G`-map `P → Q_n G`, `⊤` if
there is none, and `⊥` (standing for `-1`) for the empty poset. -/
noncomputable def xind : WithBot ℕ∞ :=
  if IsEmpty P then ⊥ else
    if h : ∃ n, Nonempty (GMap G P (Qn G n)) then (Nat.find h : WithBot ℕ∞) else ⊤

variable {G P}

theorem xind_eq_bot_iff : xind G P = ⊥ ↔ IsEmpty P := by
  classical
  unfold xind
  split_ifs with h₁ h₂ <;> simp [h₁]

theorem xind_eq_bot [IsEmpty P] : xind G P = ⊥ := xind_eq_bot_iff.mpr ‹_›

theorem xind_ne_bot [Nonempty P] : xind G P ≠ ⊥ := fun h =>
  not_isEmpty_of_nonempty P (xind_eq_bot_iff.mp h)

/-- A `G`-map `P → Q_n G` gives `xind P ≤ n`. -/
theorem xind_le_of_map {n : ℕ} (f : GMap G P (Qn G n)) : xind G P ≤ n := by
  classical
  unfold xind
  have h : ∃ n, Nonempty (GMap G P (Qn G n)) := ⟨n, ⟨f⟩⟩
  split_ifs
  · exact bot_le
  · exact_mod_cast Nat.find_min' h ⟨f⟩

/-- `xind P ≤ n` gives a `G`-map `P → Q_n G`. -/
theorem nonempty_map_of_xind_le {n : ℕ} (h : xind G P ≤ n) : Nonempty (GMap G P (Qn G n)) := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨GMap.ofIsEmpty⟩
  unfold xind at h
  split_ifs at h with h₁ h₂
  · exact (not_isEmpty_of_nonempty P h₁).elim
  · obtain ⟨f⟩ := Nat.find_spec h₂
    exact ⟨(Qn.incl n (by exact_mod_cast h)).comp f⟩
  · have h' : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := top_le_iff.mp h
    exact (ENat.natCast_ne_top n (WithBot.coe_injective h')).elim

/-- `xind P ≤ n` iff there is a `G`-map `P → Q_n G`. -/
theorem xind_le_iff {n : ℕ} : xind G P ≤ n ↔ Nonempty (GMap G P (Qn G n)) :=
  ⟨nonempty_map_of_xind_le, fun ⟨f⟩ => xind_le_of_map f⟩

/-- `xind P < ⊤` iff there is a `G`-map to some `Q_n G`. -/
theorem xind_lt_top_iff : xind G P < ⊤ ↔ ∃ n : ℕ, Nonempty (GMap G P (Qn G n)) := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨0, ⟨GMap.ofIsEmpty⟩⟩
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := P))
    induction a using ENat.recTopCoe with
    | top => rw [← ha] at h; exact absurd h (lt_irrefl _)
    | coe n => exact ⟨n, xind_le_iff.mp (le_of_eq ha.symm)⟩
  · rintro ⟨n, ⟨f⟩⟩
    have : ((n : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    exact (xind_le_of_map f).trans_lt this

/-- `xind P = ⊤` iff `P` is nonempty and there is no `G`-map to any `Q_n G`. -/
theorem xind_eq_top_iff : xind G P = ⊤ ↔ ∀ n : ℕ, IsEmpty (GMap G P (Qn G n)) := by
  rw [← not_lt_top_iff, xind_lt_top_iff]
  simp [not_nonempty_iff]

/-- `xind P = n` iff there is a `G`-map `P → Q_n G` and none to `Q_m G` for `m < n`. -/
theorem xind_eq_natCast_iff [Nonempty P] {n : ℕ} : xind G P = n ↔
    Nonempty (GMap G P (Qn G n)) ∧ ∀ m < n, IsEmpty (GMap G P (Qn G m)) := by
  constructor
  · intro h
    refine ⟨xind_le_iff.mp h.le, fun m hm => not_nonempty_iff.mp fun hf => ?_⟩
    have := h ▸ xind_le_iff.mpr hf
    exact absurd (by exact_mod_cast this : n ≤ m) (by omega)
  · rintro ⟨hn, hm⟩
    refine le_antisymm (xind_le_iff.mpr hn) ?_
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := P))
    rw [← ha]
    induction a using ENat.recTopCoe with
    | top => exact le_top
    | coe a =>
      by_contra hlt
      have hlt' : a < n := by exact_mod_cast not_le.mp hlt
      exact (hm a hlt').false (xind_le_iff.mp ha.symm.le).some

/-- `xind P ≥ n` iff there is no `G`-map to `Q_m G` for `m < n`, for nonempty `P`. -/
theorem natCast_le_xind_iff [Nonempty P] {n : ℕ} :
    (n : WithBot ℕ∞) ≤ xind G P ↔ ∀ m < n, IsEmpty (GMap G P (Qn G m)) := by
  constructor
  · intro h m hm
    refine not_nonempty_iff.mp fun hf => ?_
    have := h.trans (xind_le_iff.mpr hf)
    exact absurd (by exact_mod_cast this : n ≤ m) (by omega)
  · intro h
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := P))
    rw [← ha]
    induction a using ENat.recTopCoe with
    | top => exact le_top
    | coe a =>
      by_contra hlt
      have hlt' : a < n := by exact_mod_cast not_le.mp hlt
      exact (h a hlt').false (xind_le_iff.mp ha.symm.le).some

variable {Q : Type*} [Preorder Q] [MulAction G Q]

/-- **Monotonicity**: a `G`-map `P → Q` gives `xind P ≤ xind Q`. -/
theorem xind_mono (f : GMap G P Q) : xind G P ≤ xind G Q := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [xind_eq_bot]; exact bot_le
  have : Nonempty Q := ⟨f (Classical.arbitrary P)⟩
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (xind_ne_bot (G := G) (P := Q))
  rw [← ha]
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    obtain ⟨f'⟩ := xind_le_iff.mp ha.symm.le
    exact xind_le_of_map (f'.comp f)

/-- `G`-maps in both directions give equal cross-indices. -/
theorem xind_eq_of_maps (f : GMap G P Q) (f' : GMap G Q P) : xind G P = xind G Q :=
  le_antisymm (xind_mono f) (xind_mono f')

/-- The cross-index of a `G`-invariant subposet is at most that of the poset. -/
theorem xind_subMulAction_le (A : SubMulAction G P) : xind G A ≤ xind G P :=
  xind_mono (GMap.subtype A)

/-- The cross-index is monotone on `G`-invariant subposets. -/
theorem xind_mono_of_le {A B : SubMulAction G P} (h : A ≤ B) : xind G A ≤ xind G B :=
  xind_mono (GMap.inclusion h)

/-- The whole poset as a `G`-invariant subposet has the same cross-index. -/
theorem xind_top : xind G (⊤ : SubMulAction G P) = xind G P :=
  xind_eq_of_maps (GMap.subtype ⊤) ⟨⟨fun p => ⟨p, trivial⟩, fun _ _ h => h⟩, fun _ _ => rfl⟩

/-- A point fixed by a nontrivial element of `G` gives `xind P = ⊤`. -/
theorem xind_eq_top_of_smul_eq {g : G} (hg : g ≠ 1) {p : P} (h : g • p = p) : xind G P = ⊤ := by
  refine xind_eq_top_iff.mpr fun n => ⟨fun f => hg ?_⟩
  have := f.map_smul g p
  rw [h] at this
  exact Qn.isFreeAction this.symm

/-- `xind P < ⊤` forces a free action. -/
theorem isFreeAction_of_xind_lt_top (h : xind G P < ⊤) : IsFreeAction G P := by
  intro g p hgp
  by_contra hg
  rw [xind_eq_top_of_smul_eq hg hgp] at h
  exact lt_irrefl _ h

/-! ### Cross-index zero -/

/-- `xind P ≤ 0` iff there is an equivariant `s : P → G` that is constant on comparable pairs. -/
theorem xind_le_zero_iff : xind G P ≤ 0 ↔
    ∃ s : P → G, (∀ (g : G) p, s (g • p) = g * s p) ∧ ∀ p q, p ≤ q → s p = s q := by
  rw [← Nat.cast_zero, xind_le_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨fun p => (f p).sign, f.sign_smul, fun p q h => ?_⟩
    have := f.monotone h
    show (f p).sign = (f q).sign
    rw [Qn.eq_of_le_of_val_eq this
      (Fin.ext (by have := (f p).val.isLt; have := (f q).val.isLt; omega))]
  · rintro ⟨s, hs, hc⟩
    exact ⟨GMap.ofSignVal s (fun _ => 0) hs (fun _ _ => rfl) fun p q h => .inl ⟨hc p q h, rfl⟩⟩

/-- The cross-index in shifted form: `WithBot.succ (xind P) ≤ n + 1` iff `xind P ≤ n`. -/
theorem succ_xind_le_iff {n : ℕ} : WithBot.succ (xind G P) ≤ (n + 1 : ℕ) ↔ xind G P ≤ n :=
  Z2.withBotSucc_le_natCast_succ_iff

end XInd

end TopComb.CrossIndexG
