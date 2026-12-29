module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antichain

/-!
# Families of sets joined by exchanges, and exact transversals

Let `F` be a family of sets, for example the maximal chains of a poset or the edges of a uniform
hypergraph. It is *exchange connected* if any two members are joined by a finite sequence of
members in which the symmetric difference of neighbours has two elements. An *exact transversal* of
`F` is a set that meets each member in exactly one element.

* `IsExchangeConnected.mem_iff_mem`: **if two exact transversals of an exchange connected family
  have a common element in a member of the family, they have the same elements in all members.**
* `IsExchangeConnected.ncard_diff_eq`: if no member contains another one, then `c \ d` and `d \ c`
  are finite with the same number of elements for all members `c`, `d`.
* `IsShellableFamily`, `IsShellableFamily.isExchangeConnected`: a family of sets with `k` elements
  that has a shelling, in the sense of a well-order, is exchange connected.

The second result is expressed with `relCard A B = |A \ B| - |B \ A|`, which is additive on sets
with finite symmetric differences.

## References

* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {α β : Type*} {F : Set (Set α)} {A B C : Set α}

/-! ### Exchanges -/

/-- Two members of the family `F` whose symmetric difference has two elements. -/
def ExchangeStep (F : Set (Set α)) (c d : Set α) : Prop :=
  c ∈ F ∧ d ∈ F ∧ (symmDiff c d).ncard = 2

/-- **Exchange connected families.** Any two members are joined by a finite sequence of members in
which neighbours have a symmetric difference with two elements. The sequence may have length `0`. -/
def IsExchangeConnected (F : Set (Set α)) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, Relation.ReflTransGen (ExchangeStep F) c d

theorem ExchangeStep.symm {c d : Set α} (h : ExchangeStep F c d) : ExchangeStep F d c :=
  ⟨h.2.1, h.1, symmDiff_comm c d ▸ h.2.2⟩

theorem reflTransGen_exchangeStep_symm {c d : Set α}
    (h : Relation.ReflTransGen (ExchangeStep F) c d) :
    Relation.ReflTransGen (ExchangeStep F) d c :=
  have : Std.Symm (ExchangeStep F) := ⟨fun _ _ => ExchangeStep.symm⟩
  symm_of (Relation.ReflTransGen (ExchangeStep F)) h

/-- If all members are joined to one set, the family is exchange connected. -/
theorem isExchangeConnected_of_forall {d : Set α}
    (h : ∀ c ∈ F, Relation.ReflTransGen (ExchangeStep F) c d) : IsExchangeConnected F :=
  fun c hc c' hc' => (h c hc).trans (reflTransGen_exchangeStep_symm (h c' hc'))

theorem isExchangeConnected_image_iff {f : α → β} (hf : f.Injective) :
    IsExchangeConnected ((f '' ·) '' F) ↔ IsExchangeConnected F := by
  have key (c d : Set α) : (symmDiff (f '' c) (f '' d)).ncard = (symmDiff c d).ncard := by
    rw [← image_symmDiff hf, ncard_image_of_injective _ hf]
  constructor
  · intro h c hc d hd
    have := (h _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hd)).lift (p := ExchangeStep F)
      (f ⁻¹' ·) ?_
    · simpa only [Function.onFun, hf.preimage_image] using this
    · rintro _ _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, h'⟩
      rw [key] at h'
      simpa only [Function.onFun, hf.preimage_image] using ⟨ha, hb, h'⟩
  · rintro h _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    exact (h c hc d hd).lift (f '' ·) fun a b ⟨ha, hb, h'⟩ =>
      ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, (key a b).trans h'⟩

/-! ### Exact transversals -/

/-- An **exact transversal** of `F`: a set that meets each member of `F` in exactly one element. -/
def IsExactTransversal (F : Set (Set α)) (A : Set α) : Prop :=
  ∀ e ∈ F, ∃! x, x ∈ e ∧ x ∈ A

/-- **Exact transversals of exchange connected families.** If `A` and `B` have a common element in
a member of the family, they contain the same elements of every member. This is the argument for
Theorem 5 and Theorem 22 of arXiv:1109.5705. -/
theorem IsExchangeConnected.mem_iff_mem (hF : IsExchangeConnected F) (hA : IsExactTransversal F A)
    (hB : IsExactTransversal F B) {e f : Set α} (he : e ∈ F) (hf : f ∈ F) {x : α} (hx : x ∈ e)
    (hxA : x ∈ A) (hxB : x ∈ B) {y : α} (hy : y ∈ f) : y ∈ A ↔ y ∈ B := by
  suffices h : ∃ z ∈ f, z ∈ A ∧ z ∈ B by
    obtain ⟨z, hz, hzA, hzB⟩ := h
    exact ⟨fun h => (hA f hf).unique ⟨hy, h⟩ ⟨hz, hzA⟩ ▸ hzB,
      fun h => (hB f hf).unique ⟨hy, h⟩ ⟨hz, hzB⟩ ▸ hzA⟩
  clear hy
  induction hF e he f hf with
  | refl => exact ⟨x, hx, hxA, hxB⟩
  | @tail c d _ hcd ih =>
    obtain ⟨z, hz, hzA, hzB⟩ := ih hcd.1
    obtain ⟨a, ha, haA⟩ := (hA d hf).exists
    obtain ⟨b, hb, hbB⟩ := (hB d hf).exists
    by_cases hab : a = b
    · exact ⟨a, ha, haA, hab ▸ hbB⟩
    by_cases hac : a ∈ c
    · exact ⟨a, ha, haA, (hA c hcd.1).unique ⟨hac, haA⟩ ⟨hz, hzA⟩ ▸ hzB⟩
    by_cases hbc : b ∈ c
    · exact ⟨b, hb, (hB c hcd.1).unique ⟨hbc, hbB⟩ ⟨hz, hzB⟩ ▸ hzA, hbB⟩
    by_cases hzd : z ∈ d
    · exact ⟨z, hzd, hzA, hzB⟩
    exfalso
    have h₃ : ({z, a, b} : Set α).ncard = 3 := ncard_eq_three.2
      ⟨z, a, b, fun h => hac (h ▸ hz), fun h => hbc (h ▸ hz), hab, rfl⟩
    have hfin : (symmDiff c d).Finite := finite_of_ncard_ne_zero (by rw [hcd.2.2]; simp)
    have := ncard_le_ncard (s := {z, a, b}) (t := symmDiff c d) (by
      rintro w (rfl | rfl | rfl)
      · exact .inl ⟨hz, hzd⟩
      · exact .inr ⟨ha, hac⟩
      · exact .inr ⟨hb, hbc⟩) hfin
    rw [h₃, hcd.2.2] at this
    omega

/-! ### The relative number of elements -/

/-- The relative number of elements `|A \ B| - |B \ A|` of two sets with finite symmetric
difference. -/
noncomputable def relCard (A B : Set α) : ℤ := (A \ B).ncard - (B \ A).ncard

@[simp] theorem relCard_self (A : Set α) : relCard A A = 0 := by simp [relCard]

theorem relCard_eq_of_diff_eq {A' B' : Set α} (h₁ : A \ B = A' \ B') (h₂ : B \ A = B' \ A') :
    relCard A B = relCard A' B' := by rw [relCard, relCard, h₁, h₂]

theorem relCard_eq_sub {T : Set α} (hT : T.Finite) (h : symmDiff A B ⊆ T) :
    relCard A B = (A ∩ T).ncard - (B ∩ T).ncard := by
  have key {A B : Set α} (h : A \ B ⊆ T) :
      (A ∩ T).ncard = (A \ B).ncard + (A ∩ B ∩ T).ncard := by
    rw [← ncard_union_eq ?_ (hT.subset h) (hT.subset inter_subset_right)]
    · congr 1
      ext x
      have := @h x
      simp only [mem_inter_iff, mem_union, mem_sdiff] at this ⊢
      tauto
    · exact disjoint_left.2 fun x hx hx' => hx.2 hx'.1.2
  rw [key (subset_union_left.trans h), key (B := A) (subset_union_right.trans h), relCard,
    inter_comm B A]
  omega

theorem finite_symmDiff_trans (h₁ : (symmDiff A B).Finite) (h₂ : (symmDiff B C).Finite) :
    (symmDiff A C).Finite :=
  (h₁.union h₂).subset (symmDiff_triangle A B C)

theorem relCard_add (h₁ : (symmDiff A B).Finite) (h₂ : (symmDiff B C).Finite) :
    relCard A B + relCard B C = relCard A C := by
  have hT := h₁.union h₂
  rw [relCard_eq_sub hT subset_union_left, relCard_eq_sub hT subset_union_right,
    relCard_eq_sub hT (symmDiff_triangle A B C)]
  omega

theorem relCard_of_subset (h : B ⊆ A) : relCard A B = (A \ B).ncard := by
  rw [relCard, sdiff_eq_bot_iff.2 h]
  simp

theorem relCard_neg (A B : Set α) : -relCard A B = relCard B A := by simp [relCard]

/-- If no member of an exchange connected family contains another one, then the differences of two
members are finite, and their relative number of elements is `0`. -/
theorem IsExchangeConnected.relCard_eq_zero (hF : IsExchangeConnected F)
    (hF' : IsAntichain (· ⊆ ·) F) {c d : Set α} (hc : c ∈ F) (hd : d ∈ F) :
    (symmDiff c d).Finite ∧ relCard c d = 0 := by
  induction hF c hc d hd with
  | refl => simp
  | @tail a b _ hab ih =>
    obtain ⟨h₁, h₂⟩ := ih hab.1
    obtain ⟨ha, hb, h₃⟩ := hab
    have hfin : (symmDiff a b).Finite := finite_of_ncard_ne_zero (by rw [h₃]; simp)
    refine ⟨finite_symmDiff_trans h₁ hfin, ?_⟩
    rw [← relCard_add h₁ hfin, h₂, zero_add, relCard]
    have hne : a ≠ b := by rintro rfl; simp at h₃
    have h₄ : (symmDiff a b).ncard = (a \ b).ncard + (b \ a).ncard :=
      ncard_union_eq (disjoint_left.2 fun x hx hx' => hx.2 hx'.1)
        (hfin.subset subset_union_left) (hfin.subset subset_union_right)
    have h₅ := (ncard_pos (hfin.subset subset_union_left)).2 (sdiff_nonempty.2 (hF' ha hb hne))
    have h₆ := (ncard_pos (hfin.subset subset_union_right)).2
      (sdiff_nonempty.2 (hF' hb ha hne.symm))
    omega

/-- **Differences of members of an exchange connected family.** If no member contains another one,
then `c \ d` and `d \ c` have the same finite number of elements. -/
theorem IsExchangeConnected.ncard_diff_eq (hF : IsExchangeConnected F)
    (hF' : IsAntichain (· ⊆ ·) F) {c d : Set α} (hc : c ∈ F) (hd : d ∈ F) :
    (c \ d).Finite ∧ (d \ c).Finite ∧ (c \ d).ncard = (d \ c).ncard := by
  obtain ⟨h₁, h₂⟩ := hF.relCard_eq_zero hF' hc hd
  refine ⟨h₁.subset subset_union_left, h₁.subset subset_union_right, ?_⟩
  rw [relCard] at h₂
  omega

/-! ### Shellings -/

/-- **Shellings by well-orders.** The family `F` is *shellable* if it has a well-order such that,
if `c` precedes `d`, some `c'` that precedes `d` satisfies `c ∩ d ⊆ c' ∩ d = d \ {x}` for an
element `x` of `d`. For the maximal chains of a poset this is the definition in Section 3.3 of
arXiv:1109.5705. -/
def IsShellableFamily (F : Set (Set α)) : Prop :=
  ∃ r : F → F → Prop, IsWellOrder F r ∧ ∀ c d : F, r c d → ∃ c' : F, r c' d ∧
    ∃ x ∈ d.1, c.1 ∩ d.1 ⊆ c'.1 ∩ d.1 ∧ c'.1 ∩ d.1 = d.1 \ {x}

/-- **Pure shellable families are exchange connected**: a shellable family of finite sets with the
same number of elements is exchange connected. -/
theorem IsShellableFamily.isExchangeConnected (h : IsShellableFamily F) {k : ℕ}
    (hF : ∀ c ∈ F, c.Finite ∧ c.ncard = k) : IsExchangeConnected F := by
  obtain ⟨r, hr, h⟩ := h
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact fun c hc => hc.elim
  have : Nonempty F := hne.to_subtype
  obtain ⟨m, -, hm⟩ := hr.wf.has_min univ univ_nonempty
  refine isExchangeConnected_of_forall (d := m) fun c hc => ?_
  lift c to F using hc
  induction c using hr.wf.induction with
  | _ d ih =>
    rcases trichotomous_of r d m with hd | rfl | hd
    · exact absurd hd (hm d (mem_univ d))
    · exact .refl
    obtain ⟨c', hc', x, hx, -, h'⟩ := h m d hd
    refine .head ⟨d.2, c'.2, ?_⟩ (ih c' hc')
    obtain ⟨hd₁, hd₂⟩ := hF d d.2
    obtain ⟨hc₁, hc₂⟩ := hF c' c'.2
    have e₁ : d.1 \ c'.1 = {x} := by
      ext y
      have := Set.ext_iff.1 h' y
      simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff] at this ⊢
      refine ⟨fun hy => by tauto, ?_⟩
      rintro rfl
      tauto
    have e₂ : (c'.1 \ d.1).ncard = 1 := by
      rw [← ncard_singleton x, ← e₁]
      exact (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hc₁ hd₁).1 (hc₂.trans hd₂.symm)
    rw [show symmDiff d.1 c'.1 = d.1 \ c'.1 ∪ c'.1 \ d.1 from rfl,
      ncard_union_eq (disjoint_sdiff_sdiff) hd₁.sdiff hc₁.sdiff, e₂, e₁,
      ncard_singleton]

end TopComb.AntichainCutsets
