module

public import TopComb.Morse.Matching
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Grade
public import Mathlib.Order.Sigma

@[expose] public section

/-!
# The patchwork theorem for acyclic matchings

Construction of acyclic matchings (`TopComb.Morse.Matching`) in parts.

* `PosetMatching.patch φ M`: for a monotone map `φ : P →o Q` and matchings `M q` on the fibres
  `φ ⁻¹' {q}`, the matching on `P` that is their union (`PosetMatching.pairs_patch`). It is acyclic
  if and only if all `M q` are (**patchwork theorem**, `PosetMatching.isAcyclic_patch_iff`), its
  critical elements are those of the `M q` (`PosetMatching.mem_critical_patch`), and its restriction
  to the fibre of `q` is `M q` (`PosetMatching.restrict_patch`).
* `PosetMatching.isAcyclic_iff_restrict_fibers`: the same for a given matching `M` on `P` such that
  `φ` is constant on the pairs. This form is convenient if the pairs are given by one formula.
* `PosetMatching.insertMatching p x`: on a set `{σ // p σ}` of finite sets, the matching of `σ` with
  `insert x σ` whenever both are in the set. It is always acyclic
  (`PosetMatching.isAcyclic_insertMatching`). Most matchings in examples are patched together from
  matchings of this kind.
* `PosetMatching.sum_eq_sum_critical`: a sum over a finite poset of a function that changes its sign
  along the pairs is the sum over the critical elements.

A *poset fibration* is a family of posets `F x` indexed by a poset `B`; its total space is Mathlib's
lexicographic sum `Σₗ x, F x`. The decomposition theorem `sigmaLexHomEquiv` describes the monotone
maps into the total space.

## Reference

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 11.1.4, pp. 185–187.
-/

open Relation Set

namespace TopComb

universe u v w

/-! ### Poset fibrations -/

section Fibration

variable {P : Type u} {B : Type v} {F : B → Type w} [PartialOrder P] [PartialOrder B]
  [∀ x, PartialOrder (F x)]

/-- The projection of the total space of a poset fibration to its base. -/
def sigmaLexFst : (Σₗ x, F x) →o B where
  toFun a := (ofLex a).1
  monotone' a b h := by
    rcases Sigma.Lex.le_def.mp h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

@[simp]
theorem sigmaLexFst_apply (x : B) (f : F x) : sigmaLexFst (toLex ⟨x, f⟩ : Σₗ x, F x) = x := rfl

/-- The order on the total space of a poset fibration, for elements of one fibre. -/
theorem toLex_mk_le_iff {x : B} {f g : F x} :
    (toLex ⟨x, f⟩ : Σₗ x, F x) ≤ toLex ⟨x, g⟩ ↔ f ≤ g := by
  refine Sigma.Lex.le_def.trans ⟨?_, fun h => Or.inr ⟨rfl, h⟩⟩
  rintro (h | ⟨_, h⟩)
  · exact (lt_irrefl _ h).elim
  · exact h

omit [PartialOrder B] [∀ x, PartialOrder (F x)] in
theorem cast_ofLex_snd {a : Σₗ x, F x} {x : B} (h : (ofLex a).1 = x) :
    (toLex ⟨x, cast (congrArg F h) (ofLex a).2⟩ : Σₗ x, F x) = a := by
  subst h
  rfl

theorem cast_ofLex_snd_le {a b : Σₗ x, F x} {x : B} (ha : (ofLex a).1 = x) (hb : (ofLex b).1 = x)
    (h : a ≤ b) : cast (congrArg F ha) (ofLex a).2 ≤ cast (congrArg F hb) (ofLex b).2 := by
  rw [← toLex_mk_le_iff, cast_ofLex_snd ha, cast_ofLex_snd hb]
  exact h

/-- **Decomposition theorem.** A monotone map to the total space of a poset fibration is the same as
a monotone map `ψ` to the base together with monotone maps `ψ ⁻¹' {x} → F x` for all `x`. -/
def sigmaLexHomEquiv : (P →o Σₗ x, F x) ≃ (Σ ψ : P →o B, ∀ x, (ψ ⁻¹' {x} : Set P) →o F x) where
  toFun φ := ⟨sigmaLexFst.comp φ, fun x =>
    { toFun := fun p => cast (congrArg F p.2) (ofLex (φ p)).2
      monotone' := fun p q hpq => cast_ofLex_snd_le p.2 q.2 (φ.monotone hpq) }⟩
  invFun ψ :=
    { toFun := fun p => toLex ⟨ψ.1 p, ψ.2 (ψ.1 p) ⟨p, rfl⟩⟩
      monotone' := fun p q hpq => by
        rcases (ψ.1.monotone hpq).lt_or_eq with h | h
        · exact Sigma.Lex.le_def.mpr (Or.inl h)
        · have key : ∀ (x : B) (hx : ψ.1 q = x), (toLex ⟨ψ.1 q, ψ.2 (ψ.1 q) ⟨q, rfl⟩⟩ : Σₗ x, F x) =
              toLex ⟨x, ψ.2 x ⟨q, hx⟩⟩ := by
            rintro x rfl
            rfl
          exact le_of_le_of_eq (toLex_mk_le_iff.mpr ((ψ.2 (ψ.1 p)).monotone hpq))
            (key _ h.symm).symm }
  left_inv φ := OrderHom.ext _ _ (funext fun p => cast_ofLex_snd rfl)
  right_inv ψ := by
    obtain ⟨ψ, g⟩ := ψ
    refine Sigma.ext rfl (heq_of_eq (funext fun x => OrderHom.ext _ _ (funext fun ⟨p, hp⟩ => ?_)))
    obtain rfl : ψ p = x := hp
    rfl

@[simp]
theorem sigmaLexHomEquiv_apply_fst (φ : P →o Σₗ x, F x) (p : P) :
    (sigmaLexHomEquiv φ).1 p = (ofLex (φ p)).1 := rfl

/-- The map `φ` is given by `ψ` and the maps `g x : ψ ⁻¹' {x} → F x` through `φ p = (x, g x p)`,
where `x = ψ p`. -/
theorem sigmaLexHomEquiv_spec (φ : P →o Σₗ x, F x) {p : P} {x : B}
    (hp : (sigmaLexHomEquiv φ).1 p = x) :
    φ p = toLex ⟨x, (sigmaLexHomEquiv φ).2 x ⟨p, hp⟩⟩ :=
  (cast_ofLex_snd hp).symm

/-- The fibres of a map to the total space are the fibres of the maps `ψ ⁻¹' {x} → F x`. -/
theorem preimage_sigmaLexHomEquiv (φ : P →o Σₗ x, F x) (x : B) (f : F x) :
    φ ⁻¹' {toLex ⟨x, f⟩} = Subtype.val '' ((sigmaLexHomEquiv φ).2 x ⁻¹' {f}) := by
  ext p
  constructor
  · intro h
    have h : φ p = toLex ⟨x, f⟩ := h
    have hp : (sigmaLexHomEquiv φ).1 p = x := by rw [sigmaLexHomEquiv_apply_fst, h]; rfl
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    rw [sigmaLexHomEquiv_spec φ hp] at h
    exact eq_of_heq (Sigma.mk.inj (toLex.injective h)).2
  · rintro ⟨⟨p, hp⟩, h, rfl⟩
    have h : (sigmaLexHomEquiv φ).2 x ⟨p, hp⟩ = f := h
    exact (sigmaLexHomEquiv_spec φ hp).trans (by rw [h])

end Fibration

namespace PosetMatching

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-! ### The patchwork theorem -/

/-- **Patchwork theorem, for a given matching.** Let `φ` be a monotone map that is constant on the
pairs of `M`. Then `M` is acyclic if and only if its restrictions to the fibres of `φ` are acyclic.
-/
theorem isAcyclic_iff_restrict_fibers {M : PosetMatching P} (φ : P →o Q)
    (hφ : ∀ a ∈ M.lower, φ (M.up a) = φ a) :
    M.IsAcyclic ↔ ∀ q, (M.restrict (φ ⁻¹' {q})).IsAcyclic := by
  refine ⟨fun h q => h.comap _, fun h a ha => ?_⟩
  have le : ∀ b c, ReflTransGen M.Step b c → φ b ≤ φ c := fun b c hbc => by
    induction hbc with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans ((φ.monotone h.2.2.2.le).trans_eq (hφ _ h.2.1))
  have key : ∀ b, TransGen M.Step a b → ReflTransGen M.Step b a → ∃ hb : φ b = φ a,
      TransGen (M.restrict (φ ⁻¹' {φ a})).Step ⟨a, rfl⟩ ⟨b, hb⟩ := by
    have step : ∀ (b c : P) (hb : φ b = φ a) (hc : φ c = φ a), M.Step b c →
        (M.restrict (φ ⁻¹' {φ a})).Step ⟨b, hb⟩ ⟨c, hc⟩ := by
      intro b c hb hc hbc
      have low : ∀ (d : P) (hd : φ d = φ a), d ∈ M.lower →
          (⟨d, hd⟩ : (φ ⁻¹' {φ a} : Set P)) ∈ (M.restrict (φ ⁻¹' {φ a})).lower := fun d hd h =>
        ⟨h, ⟨M.up d, (hφ d h).trans hd⟩, rfl⟩
      refine ⟨low b hb hbc.1, low c hc hbc.2.1, fun e => hbc.2.2.1 (congrArg Subtype.val e), ?_⟩
      have e := apply_up_comap (low c hc hbc.2.1)
      exact Subtype.coe_lt_coe.mp (lt_of_lt_of_eq hbc.2.2.2 e.symm)
    intro b hb
    induction hb with
    | @single b hab =>
      intro hba
      have e : φ b = φ a := le_antisymm (le _ _ hba) (le _ _ (.single hab))
      exact ⟨e, .single (step a b rfl e hab)⟩
    | @tail b c hab hbc ih =>
      intro hca
      obtain ⟨hb, hab'⟩ := ih (.head hbc hca)
      have e : φ c = φ a := le_antisymm (le _ _ hca) (le _ _ (hab.tail hbc).to_reflTransGen)
      exact ⟨e, hab'.tail (step b c hb e hbc)⟩
  obtain ⟨_, h'⟩ := key a ha .refl
  exact h _ _ h'

section Patch

variable (φ : P →o Q) (M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set P))

theorem mem_lower_fiber {x : P} {q : Q} (hx : φ x = q) :
    (⟨x, rfl⟩ : (φ ⁻¹' {φ x} : Set P)) ∈ (M (φ x)).lower ↔
      (⟨x, hx⟩ : (φ ⁻¹' {q} : Set P)) ∈ (M q).lower := by
  subst hx
  rfl

theorem up_fiber {x : P} {q : Q} (hx : φ x = q) :
    ((M (φ x)).up ⟨x, rfl⟩ : P) = (M q).up ⟨x, hx⟩ := by
  subst hx
  rfl

/-- The union of matchings on the fibres of a monotone map. -/
def patch : PosetMatching P where
  lower := {x | (⟨x, rfl⟩ : (φ ⁻¹' {φ x} : Set P)) ∈ (M (φ x)).lower}
  up x := (M (φ x)).up ⟨x, rfl⟩
  covBy_up x hx := by
    have h := (M (φ x)).covBy_up hx
    refine ⟨h.lt, fun c hac hcb => ?_⟩
    have hc : φ c = φ x := le_antisymm
      ((φ.monotone hcb.le).trans_eq ((M (φ x)).up ⟨x, rfl⟩).2) (φ.monotone hac.le)
    exact h.2 (c := ⟨c, hc⟩) hac hcb
  up_notMem x hx h := (M (φ x)).up_notMem hx
    ((mem_lower_fiber φ M ((M (φ x)).up ⟨x, rfl⟩).2).mp h)
  injOn_up x hx y hy e := by
    dsimp only at e
    have hxy : φ y = φ x := by
      rw [← show φ _ = φ x from ((M (φ x)).up ⟨x, rfl⟩).2, e]
      exact (show φ _ = φ y from ((M (φ y)).up ⟨y, rfl⟩).2).symm
    rw [up_fiber φ M hxy] at e
    exact congrArg Subtype.val
      ((M (φ x)).injOn_up hx ((mem_lower_fiber φ M hxy).mp hy) (Subtype.ext e))
  up_of_notMem x hx := congrArg Subtype.val ((M (φ x)).up_of_notMem hx)

variable {φ M}

theorem mem_lower_patch {x : P} : x ∈ (patch φ M).lower ↔
    (⟨x, rfl⟩ : (φ ⁻¹' {φ x} : Set P)) ∈ (M (φ x)).lower := Iff.rfl

theorem apply_up_patch (x : P) : φ ((patch φ M).up x) = φ x := ((M (φ x)).up ⟨x, rfl⟩).2

/-- The pairs of the patched matching are the pairs of the matchings on the fibres. -/
theorem mk_mem_pairs_patch {x y : P} : (x, y) ∈ (patch φ M).pairs ↔
    ∃ (q : Q) (hx : φ x = q) (hy : φ y = q), ((⟨x, hx⟩, ⟨y, hy⟩) :
      (φ ⁻¹' {q} : Set P) × (φ ⁻¹' {q} : Set P)) ∈ (M q).pairs := by
  constructor
  · intro h
    obtain ⟨hx, rfl⟩ := mk_mem_pairs.mp h
    exact ⟨φ x, rfl, apply_up_patch x, hx, rfl⟩
  · rintro ⟨q, rfl, hy, hx, h⟩
    exact ⟨hx, congrArg Subtype.val h⟩

/-- The set of pairs of the patched matching is the union of the sets of pairs on the fibres. -/
theorem pairs_patch : (patch φ M).pairs =
    ⋃ q, Prod.map Subtype.val Subtype.val '' (M q).pairs := by
  ext ⟨x, y⟩
  rw [mk_mem_pairs_patch]
  simp only [mem_iUnion, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hx, hy, h⟩
    exact ⟨q, _, _, h, rfl, rfl⟩
  · rintro ⟨q, x, y, h, rfl, rfl⟩
    exact ⟨q, x.2, y.2, h⟩

/-- The critical elements of the patched matching are those of the matchings on the fibres. -/
theorem mem_critical_patch {x : P} {q : Q} (hx : φ x = q) : x ∈ (patch φ M).critical ↔
    (⟨x, hx⟩ : (φ ⁻¹' {q} : Set P)) ∈ (M q).critical := by
  subst hx
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    have h : φ a = φ ((patch φ M).up a) := (apply_up_patch a).symm
    exact ⟨⟨a, h⟩, (mem_lower_fiber φ M h).mp ha, Subtype.ext (up_fiber φ M h).symm⟩
  · rintro ⟨⟨a, h⟩, ha, e⟩
    have h : φ a = φ x := h
    exact ⟨a, (mem_lower_fiber φ M h).mpr ha,
      (up_fiber φ M h).trans (congrArg Subtype.val e)⟩

/-- The restriction of the patched matching to a fibre is the given matching. -/
theorem restrict_patch (q : Q) : (patch φ M).restrict (φ ⁻¹' {q}) = M q := by
  refine ext_pairs (Set.ext fun ⟨x, y⟩ => ?_)
  rw [mk_mem_pairs_comap]
  refine mk_mem_pairs_patch.trans ⟨?_, fun h => ⟨q, x.2, y.2, h⟩⟩
  rintro ⟨r, hx, hy, h⟩
  obtain rfl : r = q := hx.symm.trans x.2
  exact h

/-- A matching such that `φ` is constant on its pairs is patched together from its restrictions to
the fibres. -/
theorem patch_restrict {N : PosetMatching P} (hφ : ∀ a ∈ N.lower, φ (N.up a) = φ a) :
    patch φ (fun q => N.restrict (φ ⁻¹' {q})) = N := by
  refine ext_pairs (Set.ext fun ⟨x, y⟩ => ?_)
  rw [mk_mem_pairs_patch]
  constructor
  · rintro ⟨q, hx, hy, h⟩
    exact mk_mem_pairs_comap.mp h
  · intro h
    have e : φ y = φ x := (congrArg φ h.2.symm).trans (hφ x h.1)
    exact ⟨φ x, rfl, e, mk_mem_pairs_comap.mpr h⟩

/-- **Patchwork theorem.** The union of matchings on the fibres of a monotone map is acyclic if and
only if all of them are acyclic. -/
theorem isAcyclic_patch_iff : (patch φ M).IsAcyclic ↔ ∀ q, (M q).IsAcyclic := by
  rw [isAcyclic_iff_restrict_fibers φ fun a _ => apply_up_patch a]
  simp only [restrict_patch]

/-- **Patchwork theorem.** The union of acyclic matchings on the fibres of a monotone map is an
acyclic matching. -/
theorem isAcyclic_patch (h : ∀ q, (M q).IsAcyclic) : (patch φ M).IsAcyclic :=
  isAcyclic_patch_iff.mpr h

end Patch

/-! ### Matchings by adding a fixed element -/

section Insert

variable {α : Type u} [DecidableEq α]

/-- On a set of finite sets, given by a predicate `p`, the matching of `σ` with `insert x σ` for all
`σ` without `x` such that both satisfy `p`. -/
def insertMatching (p : Finset α → Prop) [DecidablePred p] (x : α) :
    PosetMatching {σ : Finset α // p σ} where
  lower := {σ | x ∉ σ.1 ∧ p (insert x σ.1)}
  up σ := if h : x ∉ σ.1 ∧ p (insert x σ.1) then ⟨insert x σ.1, h.2⟩ else σ
  covBy_up σ hσ := by
    have hσ' : x ∉ σ.1 ∧ p (insert x σ.1) := hσ
    rw [dite_eq_left hσ']
    have h := Finset.covBy_insert hσ'.1
    exact ⟨h.lt, fun c hc hc' => h.2 (c := c.1) hc hc'⟩
  up_notMem σ hσ h := by
    have hσ' : x ∉ σ.1 ∧ p (insert x σ.1) := hσ
    rw [dite_eq_left hσ'] at h
    exact h.1 (Finset.mem_insert_self x σ.1)
  injOn_up σ hσ τ hτ e := by
    have hσ' : x ∉ σ.1 ∧ p (insert x σ.1) := hσ
    have hτ' : x ∉ τ.1 ∧ p (insert x τ.1) := hτ
    simp only [dite_eq_left hσ', dite_eq_left hτ', Subtype.mk.injEq] at e
    refine Subtype.ext ?_
    rw [← Finset.erase_insert hσ'.1, e, Finset.erase_insert hτ'.1]
  up_of_notMem σ hσ := dite_eq_right hσ

variable {p : Finset α → Prop} [DecidablePred p] {x : α}

theorem mem_lower_insertMatching {σ : {σ : Finset α // p σ}} :
    σ ∈ (insertMatching p x).lower ↔ x ∉ σ.1 ∧ p (insert x σ.1) := Iff.rfl

instance : DecidablePred (· ∈ (insertMatching p x).lower) := fun σ =>
  inferInstanceAs (Decidable (x ∉ σ.1 ∧ p (insert x σ.1)))

theorem coe_up_insertMatching {σ : {σ : Finset α // p σ}} (h : σ ∈ (insertMatching p x).lower) :
    ((insertMatching p x).up σ : Finset α) = insert x σ.1 :=
  congrArg Subtype.val (dite_eq_left (α := {σ : Finset α // p σ}) h)

theorem mem_upper_insertMatching {σ : {σ : Finset α // p σ}} :
    σ ∈ (insertMatching p x).upper ↔ x ∈ σ.1 ∧ p (σ.1.erase x) := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [coe_up_insertMatching hτ, Finset.erase_insert hτ.1]
    exact ⟨Finset.mem_insert_self _ _, τ.2⟩
  · rintro ⟨hx, hσ⟩
    have h : (⟨σ.1.erase x, hσ⟩ : {σ : Finset α // p σ}) ∈ (insertMatching p x).lower :=
      ⟨Finset.notMem_erase _ _, by rw [Finset.insert_erase hx]; exact σ.2⟩
    exact ⟨_, h, Subtype.ext ((coe_up_insertMatching h).trans (Finset.insert_erase hx))⟩

/-- The critical elements of `insertMatching p x` are the sets that do not satisfy `p` any more if
`x` is added or removed. -/
theorem mem_critical_insertMatching {σ : {σ : Finset α // p σ}} :
    σ ∈ (insertMatching p x).critical ↔
      (x ∉ σ.1 ∧ ¬ p (insert x σ.1)) ∨ (x ∈ σ.1 ∧ ¬ p (σ.1.erase x)) := by
  rw [mem_critical, mem_lower_insertMatching, mem_upper_insertMatching]
  by_cases hx : x ∈ σ.1 <;> simp [hx]

/-- The matching by adding a fixed element is acyclic. -/
theorem isAcyclic_insertMatching : (insertMatching p x).IsAcyclic := by
  refine isAcyclic_of_monotone (f := fun σ => σ.1.erase x)
    (fun σ τ h => Finset.erase_subset_erase x h) (fun σ hσ => ?_) fun σ τ h e => h.2.2.1 ?_
  · rw [coe_up_insertMatching hσ, Finset.erase_insert_eq_erase]
  · refine Subtype.ext ?_
    simpa [Finset.erase_eq_of_notMem h.1.1, Finset.erase_eq_of_notMem h.2.1.1] using e

end Insert

/-! ### Sums over critical elements -/

/-- If a function on a finite poset changes its sign along the pairs of a matching, its sum is the
sum over the critical elements. -/
theorem sum_eq_sum_critical [Fintype P] (M : PosetMatching P) [DecidablePred (· ∈ M.critical)]
    {A : Type*} [AddCommGroup A] (f : P → A) (hf : ∀ a ∈ M.lower, f (M.up a) = - f a) :
    ∑ x, f x = ∑ x with x ∈ M.critical, f x := by
  classical
  have h₁ : ∑ x, f x = ∑ x with x ∈ M.lower, f x + ∑ x with x ∈ M.upper, f x +
      ∑ x with x ∈ M.critical, f x := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simpa [or_assoc] using mem_lower_or_upper_or_critical (M := M) x
    · refine Finset.disjoint_left.mpr fun x hx hc => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hc
      exact hx.elim hc.1 hc.2
    · refine Finset.disjoint_left.mpr fun x hx hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hc
      exact Set.disjoint_left.mp disjoint_lower_upper hx hc
  have h₂ : ∑ x with x ∈ M.upper, f x = ∑ x with x ∈ M.lower, f (M.up x) := by
    symm
    refine Finset.sum_nbij M.up ?_ ?_ ?_ fun _ _ => rfl
    · exact fun x hx => by simpa using up_mem_upper (by simpa using hx)
    · simpa using M.injOn_up
    · rintro x hx
      obtain ⟨a, ha, rfl⟩ : x ∈ M.upper := by simpa using hx
      exact ⟨a, by simpa using ha, rfl⟩
  have h₃ : ∑ x with x ∈ M.lower, f (M.up x) = - ∑ x with x ∈ M.lower, f x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => hf x (by simpa using hx)
  rw [h₁, h₂, h₃, add_neg_cancel, zero_add]

end PosetMatching

end TopComb
