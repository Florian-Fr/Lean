module

public import TopComb.Nerve.Connectivity
public import TopComb.Nerve.OrderComplex

/-!
# Signed partitions and the connectivity of their poset

A *signed partition* of `Fin k` (with no zero block) is an equivalence relation on
`Fin k × Bool` that is invariant under the sign flip `(s, ε) ↦ (s, !ε)` and never relates
`(s, false)` to `(s, true)` (`TopComb.Nerve.SignedPartition`). They are ordered by inclusion of
relations; the least one is equality (`TopComb.Nerve.SignedPartition.bot`). Geometrically, a
signed partition is a system of equations `x_s = ± x_r` on `(S^d)^k`, and the signed partitions
other than `bot` form the intersection poset of the subspaces `x_s = x_r` and `x_s = -x_r`
(the type `B` partition lattice without zero block).

* `TopComb.Nerve.SignedPartition.isConnBelow_orderComplex`: the order complex of the signed
  partitions of `Fin (n + 2)` other than `bot` is `IsConnBelow n`, that is `(n - 1)`-connected:
  for `k` points it is `(k - 3)`-connected.

The proof is by induction on `k` with the connectivity fiber lemma
`TopComb.Nerve.isConnBelow_orderComplex_of_fibers`, for the restriction to the first `k - 1`
points. The target has the least element `bot`, so it is contractible. Over `y ≠ bot` the fiber is
contractible by the zigzag `π ≤ H y π ≥ H y bot`, where `H y π` merges the blocks of `y` with
the block of the last point in `π`; over `bot` the fiber is nonempty and the part above `bot` is
the poset for `k - 1` points.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex

namespace TopComb.Nerve

/-- The sign flip `(s, ε) ↦ (s, !ε)`. -/
def sflip {k : ℕ} (a : Fin k × Bool) : Fin k × Bool := (a.1, !a.2)

@[simp] theorem sflip_sflip {k : ℕ} (a : Fin k × Bool) : sflip (sflip a) = a := by
  simp [sflip]

/-- A **signed partition** of `Fin k` without zero block: a flip-invariant equivalence relation on
`Fin k × Bool` that never relates `(s, false)` and `(s, true)`. -/
@[ext]
structure SignedPartition (k : ℕ) where
  /-- The relation. -/
  r : Fin k × Bool → Fin k × Bool → Prop
  refl : ∀ a, r a a
  symm : ∀ {a b}, r a b → r b a
  trans : ∀ {a b c}, r a b → r b c → r a c
  flip : ∀ {a b}, r a b → r (sflip a) (sflip b)
  cons : ∀ s, ¬ r (s, false) (s, true)

namespace SignedPartition

variable {k m : ℕ}

instance : PartialOrder (SignedPartition k) where
  le π π' := ∀ a b, π.r a b → π'.r a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ a b h := h₂ a b (h₁ a b h)
  le_antisymm π π' h₁ h₂ := SignedPartition.ext (funext fun a => funext fun b =>
    propext ⟨h₁ a b, h₂ a b⟩)

instance : Finite (SignedPartition k) :=
  Finite.of_injective (fun π : SignedPartition k => π.r) fun _ _ h => SignedPartition.ext h

instance : DecidableEq (SignedPartition k) := Classical.decEq _

theorem not_r_sflip (π : SignedPartition k) (a : Fin k × Bool) : ¬ π.r a (sflip a) := by
  obtain ⟨s, ε⟩ := a
  cases ε
  · exact π.cons s
  · intro h
    exact π.cons s (π.symm (by simpa [sflip] using h))

/-- The least signed partition, equality. -/
def bot : SignedPartition k where
  r a b := a = b
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  flip h := h ▸ rfl
  cons s h := by simp at h

theorem bot_le (π : SignedPartition k) : bot ≤ π := fun a _ h => h ▸ π.refl a

/-- The signed partition joining `i` and `j` with equal signs. -/
def pair (i j : Fin k) : SignedPartition k where
  r a b := a = b ∨ (a.2 = b.2 ∧ (a.1 = i ∨ a.1 = j) ∧ (b.1 = i ∨ b.1 = j))
  refl _ := Or.inl rfl
  symm := by
    rintro a b (h | ⟨h₁, h₂, h₃⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h₁.symm, h₃, h₂⟩
  trans := by
    rintro a b c (rfl | ⟨h₁, h₂, h₃⟩) (rfl | ⟨h₄, h₅, h₆⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h₄, h₅, h₆⟩
    · exact Or.inr ⟨h₁, h₂, h₃⟩
    · exact Or.inr ⟨h₁.trans h₄, h₂, h₆⟩
  flip := by
    rintro a b (rfl | ⟨h₁, h₂, h₃⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by simp [sflip, h₁], h₂, h₃⟩
  cons s h := by
    rcases h with h | ⟨h, -⟩ <;> simp at h

theorem bot_lt_pair {i j : Fin k} (hij : i ≠ j) : bot < pair i j := by
  refine lt_of_le_of_ne (bot_le _) fun h => ?_
  have : (pair i j).r (i, false) (j, false) := Or.inr ⟨rfl, Or.inl rfl, Or.inr rfl⟩
  rw [← h] at this
  exact hij (congrArg Prod.fst this)

/-- The first `m + 1` points inside `Fin (m + 2)`. -/
def lift (a : Fin (m + 1) × Bool) : Fin (m + 2) × Bool := (a.1.castSucc, a.2)

theorem lift_injective : Function.Injective (lift (m := m)) := by
  rintro ⟨a, ε⟩ ⟨b, δ⟩ h
  simp only [lift, Prod.mk.injEq, Fin.castSucc_inj] at h
  rw [h.1, h.2]

theorem sflip_lift (a : Fin (m + 1) × Bool) : sflip (lift a) = lift (sflip a) := rfl

/-- The restriction of a signed partition of `Fin (m + 2)` to the first `m + 1` points. -/
def restrict (π : SignedPartition (m + 2)) : SignedPartition (m + 1) where
  r a b := π.r (lift a) (lift b)
  refl _ := π.refl _
  symm h := π.symm h
  trans h₁ h₂ := π.trans h₁ h₂
  flip h := π.flip h
  cons s h := π.cons s.castSucc h

theorem restrict_mono : Monotone (restrict (m := m)) := fun _ _ h _ _ => h _ _

section Merge

variable (y : SignedPartition (m + 1)) (π : SignedPartition (m + 2))

/-- `a` is joined in `π` to a point of the first `m + 1` that is `y`-related to `t`. -/
def Anchor (a : Fin (m + 2) × Bool) (t : Fin (m + 1) × Bool) : Prop :=
  ∃ s, π.r a (lift s) ∧ y.r s t

variable {y π}

theorem anchor_flip {a t} (h : Anchor y π a t) : Anchor y π (sflip a) (sflip t) := by
  obtain ⟨s, h₁, h₂⟩ := h
  exact ⟨sflip s, π.flip h₁, y.flip h₂⟩

theorem anchor_trans {a t t'} (h : Anchor y π a t) (h' : y.r t t') : Anchor y π a t' := by
  obtain ⟨s, h₁, h₂⟩ := h
  exact ⟨s, h₁, y.trans h₂ h'⟩

variable (hπ : restrict π ≤ y)
include hπ

theorem anchor_anchor {a t t'} (h : Anchor y π a t) (h' : Anchor y π a t') : y.r t t' := by
  obtain ⟨s, h₁, h₂⟩ := h
  obtain ⟨s', h₁', h₂'⟩ := h'
  exact y.trans (y.symm h₂) (y.trans (hπ s s' (π.trans (π.symm h₁) h₁')) h₂')

theorem anchor_lift_iff {a t} : Anchor y π (lift a) t ↔ y.r a t :=
  ⟨fun ⟨_, h₁, h₂⟩ => y.trans (hπ _ _ h₁) h₂, fun h => ⟨a, π.refl _, h⟩⟩

/-- `H y π`: the blocks of `y`, with the last point attached as in `π`. -/
def merge : SignedPartition (m + 2) where
  r a b := a = b ∨ ∃ t, Anchor y π a t ∧ Anchor y π b t
  refl _ := Or.inl rfl
  symm := by
    rintro a b (h | ⟨t, h₁, h₂⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨t, h₂, h₁⟩
  trans := by
    rintro a b c (rfl | ⟨t, h₁, h₂⟩) (rfl | ⟨t', h₃, h₄⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t', h₃, h₄⟩
    · exact Or.inr ⟨t, h₁, h₂⟩
    · exact Or.inr ⟨t', anchor_trans h₁ (anchor_anchor hπ h₂ h₃), h₄⟩
  flip := by
    rintro a b (rfl | ⟨t, h₁, h₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨sflip t, anchor_flip h₁, anchor_flip h₂⟩
  cons s := by
    rintro (h | ⟨t, h₁, h₂⟩)
    · simp at h
    · have h₃ : Anchor y π (s, false) (sflip t) := by
        simpa [sflip] using anchor_flip h₂
      exact y.not_r_sflip t (anchor_anchor hπ h₁ h₃)

theorem le_merge : π ≤ merge hπ := by
  intro a b h
  by_cases ha : ∃ a', a = lift a'
  · obtain ⟨a', rfl⟩ := ha
    exact Or.inr ⟨a', ⟨a', π.refl _, y.refl _⟩, ⟨a', π.symm h, y.refl _⟩⟩
  by_cases hb : ∃ b', b = lift b'
  · obtain ⟨b', rfl⟩ := hb
    exact Or.inr ⟨b', ⟨b', h, y.refl _⟩, ⟨b', π.refl _, y.refl _⟩⟩
  -- both points are the last one
  have hlast : ∀ c : Fin (m + 2) × Bool, (¬ ∃ c', c = lift c') → c.1 = Fin.last _ := by
    rintro ⟨c, ε⟩ hc
    by_contra hne
    exact hc ⟨(c.castPred hne, ε), by simp [lift]⟩
  refine Or.inl ?_
  obtain ⟨a₁, ε⟩ := a
  obtain ⟨b₁, δ⟩ := b
  have h₁ := hlast _ ha
  have h₂ := hlast _ hb
  simp only at h₁ h₂
  subst h₁ h₂
  by_contra hne
  have hδ : δ = !ε := by cases ε <;> cases δ <;> simp_all
  subst hδ
  exact π.not_r_sflip _ h

theorem restrict_merge : restrict (merge hπ) ≤ y := by
  rintro a b (h | ⟨t, h₁, h₂⟩)
  · rw [lift_injective h]
    exact y.refl _
  · exact y.trans ((anchor_lift_iff hπ).1 h₁) (y.symm ((anchor_lift_iff hπ).1 h₂))

theorem merge_mono {π' : SignedPartition (m + 2)} (hπ' : restrict π' ≤ y) (h : π ≤ π') :
    merge hπ ≤ merge hπ' := by
  rintro a b (h' | ⟨t, ⟨s, h₁, h₂⟩, ⟨s', h₃, h₄⟩⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨t, ⟨s, h _ _ h₁, h₂⟩, ⟨s', h _ _ h₃, h₄⟩⟩

theorem bot_lt_merge (hy : bot < y) : bot < merge hπ := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, y.r a b ∧ a ≠ b := by
    by_contra h
    push Not at h
    exact hy.ne (SignedPartition.ext (funext fun a => funext fun b =>
      propext ⟨fun h' => h' ▸ y.refl a, fun h' => h a b h'⟩))
  refine lt_of_le_of_lt (bot_le _) (lt_of_le_of_ne (bot_le _) fun h => ?_)
  have : (merge hπ).r (lift a) (lift b) :=
    Or.inr ⟨b, (anchor_lift_iff hπ).2 hab, (anchor_lift_iff hπ).2 (y.refl _)⟩
  rw [← h] at this
  exact hne (lift_injective this)

end Merge

/-- The signed partitions of `Fin k` other than `bot`: the intersection poset. -/
abbrev Proper (k : ℕ) := {π : SignedPartition k // bot < π}

/-- **The poset of signed partitions is highly connected**: the order complex of the signed
partitions of `Fin (n + 2)` other than `bot` is `IsConnBelow n`, i.e. `(n - 1)`-connected. -/
theorem isConnBelow_orderComplex (n : ℕ) :
    IsConnBelow n (Realization (orderComplex (Proper (n + 2)))) := by
  induction n with
  | zero =>
    rw [isConnBelow_zero]
    exact ⟨vertex _ ⟨pair 0 1, bot_lt_pair (by simp)⟩⟩
  | succ n ih =>
    let f : Proper (n + 3) →o SignedPartition (n + 2) :=
      ⟨fun π => restrict π.1, fun _ _ h => restrict_mono h⟩
    have hQ : IsConnBelow (n + 1) (Realization (orderComplex (SignedPartition (n + 2)))) := by
      have := contractibleSpace_realization_orderComplex_of_zigzag'
        (OrderHom.id : SignedPartition (n + 2) →o SignedPartition (n + 2))
        (OrderHom.const _ bot) bot le_rfl (fun π => bot_le π) le_rfl
      exact IsConnBelow.of_contractibleSpace _
    refine isConnBelow_orderComplex_of_fibers f hQ fun y => ?_
    by_cases hy : y = bot
    · subst hy
      refine Or.inr ⟨0, n, by omega, ?_, ih⟩
      rw [isConnBelow_zero]
      refine ⟨vertex _ ⟨⟨pair 0 (Fin.last _), bot_lt_pair (by simp [Fin.ext_iff])⟩, ?_⟩⟩
      rintro a b (h | ⟨hs, h₁, h₂⟩)
      · exact lift_injective h
      · obtain ⟨a₁, ε⟩ := a
        obtain ⟨b₁, δ⟩ := b
        simp only [lift, Fin.castSucc_ne_last, or_false] at h₁ h₂
        have ha : a₁ = 0 := Fin.castSucc_injective _ (by simpa using h₁)
        have hb : b₁ = 0 := Fin.castSucc_injective _ (by simpa using h₂)
        subst ha hb
        have hs' : ε = δ := hs
        rw [hs']
        rfl
    · have hy' : bot < y := lt_of_le_of_ne (bot_le y) (Ne.symm hy)
      -- the fiber over `y` is contractible
      have hbot : restrict (bot : SignedPartition (n + 3)) ≤ y := fun a b h => by
        rw [lift_injective h]
        exact y.refl _
      let c : {x : Proper (n + 3) // f x ≤ y} :=
        ⟨⟨merge hbot, bot_lt_merge hbot hy'⟩, restrict_merge hbot⟩
      let h₁ : {x : Proper (n + 3) // f x ≤ y} →o {x : Proper (n + 3) // f x ≤ y} :=
        ⟨fun x => ⟨⟨merge x.2, bot_lt_merge x.2 hy'⟩, restrict_merge x.2⟩,
          fun x x' h => merge_mono x.2 x'.2 h⟩
      have hc : ContractibleSpace (orderComplex {x : Proper (n + 3) // f x ≤ y}).Realization :=
        contractibleSpace_realization_orderComplex_of_zigzag' h₁ (OrderHom.const _ c) c
          (fun x => le_merge x.2) (fun x => merge_mono hbot x.2 (bot_le _)) le_rfl
      by_cases hup : IsEmpty {z : SignedPartition (n + 2) // y < z}
      · exact Or.inl ⟨hup, IsConnBelow.of_contractibleSpace _⟩
      · rw [not_isEmpty_iff] at hup
        refine Or.inr ⟨n + 1, 0, by omega, IsConnBelow.of_contractibleSpace _, ?_⟩
        rw [isConnBelow_zero]
        obtain ⟨z⟩ := hup
        exact ⟨vertex _ z⟩

end SignedPartition

end TopComb.Nerve
