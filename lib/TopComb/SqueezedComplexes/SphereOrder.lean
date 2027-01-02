module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
public import TopComb.SqueezedComplexes.Boundary

/-!
# An order of the facets of a squeezed sphere

Let `D` be a finite set of tuples `a : Fin t → ℕ`, and let `tot` be a total order of `D` that
extends the order of the entries. The facets of the boundary of the complex of `D` are the ridges
`facet a ∖ {a i}` and `facet a ∖ {a i + 1}` with the index set `boundaryRidges D`.

* `TopComb.Squeezed.IsLinearExtension`: the total orders of `D` that extend the order of the
  entries.
* `TopComb.Squeezed.RevLex`: the reverse lexicographic order, which compares the last entries
  first.
* `TopComb.Squeezed.ridgeLT`: **the order of the ridges.** The ridges `facet a ∖ {a i + 1}` come
  first, in the order `tot`, and for equal tuples the larger index comes first. The ridges
  `facet a ∖ {a i}` are compared by means of their last entries.
* `TopComb.Squeezed.isStrictTotalOrder_ridgeLT`: this is a strict total order on
  `boundaryRidges D`.

## References

* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Definition 3.2.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ}

/-- The relation `r` restricts to a strict total order on `S` that extends the order of the
entries. -/
structure IsLinearExtension (S : Finset (Fin t → ℕ)) (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop) :
    Prop where
  /-- The relation is irreflexive. -/
  irrefl : ∀ a ∈ S, ¬ r a a
  /-- The relation is transitive. -/
  trans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c
  /-- Any two distinct elements are comparable. -/
  total : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a
  /-- The relation extends the order of the entries. -/
  of_lt : ∀ a ∈ S, ∀ b ∈ S, a < b → r a b

theorem IsLinearExtension.mono {S T : Finset (Fin t → ℕ)} {r : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (h : IsLinearExtension S r) (hT : T ⊆ S) : IsLinearExtension T r :=
  ⟨fun a ha => h.irrefl a (hT ha), fun a ha b hb c hc => h.trans a (hT ha) b (hT hb) c (hT hc),
    fun a ha b hb => h.total a (hT ha) b (hT hb), fun a ha b hb => h.of_lt a (hT ha) b (hT hb)⟩

theorem IsLinearExtension.asymm {S : Finset (Fin t → ℕ)} {r : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (h : IsLinearExtension S r) {a b : Fin t → ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : r a b) :
    ¬ r b a := fun hba => h.irrefl a ha (h.trans a ha b hb a ha hab hba)

/-! ### The reverse lexicographic order -/

/-- **The reverse lexicographic order**: `b` is smaller than `a` if `b p < a p` for the last index
`p` at which the entries are different. -/
def RevLex {α : Type*} [LT α] (b a : Fin t → α) : Prop := ∃ p, b p < a p ∧ ∀ q, p < q → b q = a q

section RevLex

variable {α : Type*} [LinearOrder α] {a b c : Fin t → α}

theorem RevLex.irrefl (a : Fin t → α) : ¬ RevLex a a := fun ⟨_, h, _⟩ => lt_irrefl _ h

theorem RevLex.trans (h : RevLex a b) (h' : RevLex b c) : RevLex a c := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨q, h3, h4⟩ := h'
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact ⟨q, by rwa [h2 q hpq], fun u hu => (h2 u (hpq.trans hu)).trans (h4 u hu)⟩
  · exact ⟨p, h1.trans h3, fun u hu => (h2 u hu).trans (h4 u hu)⟩
  · exact ⟨p, by rwa [← h4 p hpq], fun u hu => (h2 u hu).trans (h4 u (hpq.trans hu))⟩

theorem RevLex.asymm (h : RevLex a b) : ¬ RevLex b a := fun h' => RevLex.irrefl a (h.trans h')

theorem revLex_total (h : a ≠ b) : RevLex a b ∨ RevLex b a := by
  let S := univ.filter fun p => a p ≠ b p
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image id hS
  have h1 : ∀ q, p < q → a q = b q := fun q hq => by
    by_contra hne
    exact (hmax q (mem_filter.2 ⟨mem_univ _, hne⟩)).not_gt hq
  rcases lt_or_gt_of_ne (mem_filter.1 hp).2 with h2 | h2
  · exact .inl ⟨p, h2, h1⟩
  · exact .inr ⟨p, h2, fun q hq => (h1 q hq).symm⟩

theorem revLex_of_lt (h : a < b) : RevLex a b :=
  (revLex_total h.ne).resolve_right fun ⟨p, h1, _⟩ => (h.le p).not_gt h1

end RevLex

/-- The reverse lexicographic order extends the order of the entries. -/
theorem isLinearExtension_revLex (S : Finset (Fin t → ℕ)) : IsLinearExtension S RevLex :=
  ⟨fun a _ => RevLex.irrefl a, fun _ _ _ _ _ _ h h' => h.trans h', fun _ _ _ _ h => revLex_total h,
    fun _ _ _ _ h => revLex_of_lt h⟩

/-! ### The order of the ridges -/

/-- The tuples have the same entries from the index `i` on. -/
def AgreeFrom (i : Fin t) (b a : Fin t → ℕ) : Prop := ∀ p, i ≤ p → b p = a p

/-- **The order of the facets of a squeezed sphere.** The pair `x = (a, i, false)` stands for the
ridge `facet a ∖ {a i}`, and `x = (a, i, true)` for `facet a ∖ {a i + 1}`. The relation
`ridgeLT tot y x` means that `y` comes before `x`. -/
def ridgeLT (tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (y x : (Fin t → ℕ) × Fin t × Bool) : Prop :=
  (x.2.2 = false ∧ y.2.2 = true) ∨
  (x.2.2 = true ∧ y.2.2 = true ∧ tot y.1 x.1) ∨
  (x.2.2 = true ∧ y.2.2 = true ∧ y.1 = x.1 ∧ x.2.1 < y.2.1) ∨
  (x.2.2 = false ∧ y.2.2 = false ∧ x.2.1 = y.2.1 ∧ AgreeFrom y.2.1 y.1 x.1 ∧ RevLex y.1 x.1) ∨
  (x.2.2 = false ∧ y.2.2 = false ∧ x.2.1 < y.2.1 ∧ AgreeFrom x.2.1 y.1 x.1) ∨
  (x.2.2 = false ∧ y.2.2 = false ∧ AgreeFrom y.2.1 y.1 x.1 ∧ ¬ AgreeFrom x.2.1 y.1 x.1) ∨
  (x.2.2 = false ∧ y.2.2 = false ∧ ¬ AgreeFrom x.2.1 y.1 x.1 ∧ ¬ AgreeFrom y.2.1 y.1 x.1 ∧
    RevLex x.1 y.1)

variable {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop} {x y z : (Fin t → ℕ) × Fin t × Bool}

theorem AgreeFrom.symm {i : Fin t} {a b : Fin t → ℕ} (h : AgreeFrom i b a) : AgreeFrom i a b :=
  fun p hp => (h p hp).symm

theorem AgreeFrom.mono {i j : Fin t} {a b : Fin t → ℕ} (h : AgreeFrom i b a) (hij : i ≤ j) :
    AgreeFrom j b a := fun p hp => h p (hij.trans hp)

theorem ridgeLT_true_false (hx : x.2.2 = false) (hy : y.2.2 = true) : ridgeLT tot y x :=
  .inl ⟨hx, hy⟩

theorem not_ridgeLT_false_true (hx : x.2.2 = true) (hy : y.2.2 = false) : ¬ ridgeLT tot y x := by
  simp [ridgeLT, hx, hy]

theorem ridgeLT_true_true (hx : x.2.2 = true) (hy : y.2.2 = true) :
    ridgeLT tot y x ↔ tot y.1 x.1 ∨ y.1 = x.1 ∧ x.2.1 < y.2.1 := by
  simp [ridgeLT, hx, hy]

theorem ridgeLT_false_false (hx : x.2.2 = false) (hy : y.2.2 = false) :
    ridgeLT tot y x ↔
      (x.2.1 = y.2.1 ∧ AgreeFrom y.2.1 y.1 x.1 ∧ RevLex y.1 x.1) ∨
      (x.2.1 < y.2.1 ∧ AgreeFrom x.2.1 y.1 x.1) ∨
      (AgreeFrom y.2.1 y.1 x.1 ∧ ¬ AgreeFrom x.2.1 y.1 x.1) ∨
      (¬ AgreeFrom x.2.1 y.1 x.1 ∧ ¬ AgreeFrom y.2.1 y.1 x.1 ∧ RevLex x.1 y.1) := by
  simp [ridgeLT, hx, hy]

/-- A tuple of integers that describes the order of the ridges `facet a ∖ {a i}`. -/
private def key (x : (Fin t → ℕ) × Fin t × Bool) (p : Fin t) : ℤ :=
  if x.2.1 ≤ p then -2 * x.1 p + (if x.2.1 = p then 0 else 1) else x.1 p

private theorem revLex_key (hx : x.2.2 = false) (hy : y.2.2 = false) (h : ridgeLT tot y x) :
    RevLex (key y) (key x) := by
  obtain ⟨a, i, s⟩ := x
  obtain ⟨b, j, u⟩ := y
  rcases (ridgeLT_false_false hx hy).1 h with ⟨h1, h2, p, h3, h4⟩ | h1 | h1 | ⟨h1, h2, p, h3, h4⟩
  · simp only at h1 h2 h3 h4
    subst h1
    have hp : ¬ i ≤ p := fun hp => h3.ne (h2 p hp)
    refine ⟨p, ?_, fun q hq => ?_⟩
    · simpa only [key, ite_eq_right hp, Nat.cast_lt] using h3
    · simp only [key, h4 q hq]
  all_goals simp only at h1
  · obtain ⟨h1, h2⟩ := h1
    refine ⟨j, ?_, fun q hq => ?_⟩
    · simp [key, h1.le, h1.ne, h2 j h1.le]
    · simp [key, hq.le, hq.ne, (h1.trans hq).le, (h1.trans hq).ne, h2 q (h1.trans hq).le]
  · obtain ⟨h2, h3⟩ := h1
    have h1 : i < j := not_le.1 fun hle => h3 (h2.mono hle)
    refine ⟨j, ?_, fun q hq => ?_⟩
    · simp [key, h1.le, h1.ne, h2 j le_rfl]
    · simp [key, hq.le, hq.ne, (h1.trans hq).le, (h1.trans hq).ne, h2 q hq.le]
  · simp only at h2 h3 h4
    have h5 : ∀ k, ¬ AgreeFrom k b a → k ≤ p := fun k hk => not_lt.1 fun hp =>
      hk fun q hq => (h4 q (hp.trans_le hq)).symm
    have h6 := h5 i h1
    have h7 := h5 j h2
    refine ⟨p, ?_, fun q hq => ?_⟩
    · simp only [key, ite_eq_left h6, ite_eq_left h7]
      split_ifs <;> omega
    · simp [key, (h6.trans_lt hq).le, (h7.trans_lt hq).le, (h6.trans_lt hq).ne, (h7.trans_lt hq).ne,
        h4 q hq]

private theorem ridgeLT_total_of_false (hx : x.2.2 = false) (hy : y.2.2 = false) (hxy : x ≠ y) :
    ridgeLT tot y x ∨ ridgeLT tot x y := by
  obtain ⟨a, i, s⟩ := x
  obtain ⟨b, j, u⟩ := y
  simp only at hx hy
  subst hx hy
  rw [ridgeLT_false_false rfl rfl, ridgeLT_false_false rfl rfl]
  simp only
  have hsymm : ∀ k, AgreeFrom k a b ↔ AgreeFrom k b a := fun k => ⟨.symm, .symm⟩
  rw [hsymm, hsymm]
  by_cases h1 : AgreeFrom i b a <;> by_cases h2 : AgreeFrom j b a
  · rcases lt_trichotomy i j with h3 | rfl | h3
    · exact .inl (.inr (.inl ⟨h3, h1⟩))
    · rcases revLex_total (show b ≠ a from fun e => hxy (by rw [e])) with h4 | h4
      · exact .inl (.inl ⟨rfl, h2, h4⟩)
      · exact .inr (.inl ⟨rfl, h2, h4⟩)
    · exact .inr (.inr (.inl ⟨h3, h2⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2⟩)))
  · exact .inl (.inr (.inr (.inl ⟨h2, h1⟩)))
  · rcases revLex_total (show a ≠ b from fun e => h1 (e ▸ fun _ _ => rfl)) with h4 | h4
    · exact .inl (.inr (.inr (.inr ⟨h1, h2, h4⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h2, h1, h4⟩)))

private theorem ridgeLT_iff_revLex_key (hx : x.2.2 = false) (hy : y.2.2 = false) :
    ridgeLT tot y x ↔ RevLex (key y) (key x) := by
  refine ⟨revLex_key hx hy, fun h => ?_⟩
  have hxy : x ≠ y := fun e => RevLex.irrefl _ (e ▸ h)
  exact (ridgeLT_total_of_false hx hy hxy).resolve_right fun h' => h.asymm (revLex_key hy hx h')

variable {D : Finset (Fin t → ℕ)}

/-- **The order of the ridges is a strict total order.** -/
theorem isStrictTotalOrder_ridgeLT (h : IsLinearExtension D tot) :
    IsStrictTotalOrder (boundaryRidges D) fun y x => ridgeLT tot y.1 x.1 where
  irrefl := fun ⟨x, hx⟩ hlt => by
    have hD := (mem_boundaryRidges.1 hx).1
    simp only at hlt
    cases hs : x.2.2
    · exact RevLex.irrefl _ (revLex_key hs hs hlt)
    · rcases (ridgeLT_true_true hs hs).1 hlt with h1 | h1
      · exact h.irrefl _ hD h1
      · exact lt_irrefl _ h1.2
  trans := fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz => by
    have hDx := (mem_boundaryRidges.1 hx).1
    have hDy := (mem_boundaryRidges.1 hy).1
    have hDz := (mem_boundaryRidges.1 hz).1
    simp only at hxy hyz ⊢
    cases hsz : z.2.2
    · cases hsx : x.2.2
      · have hsy : y.2.2 = false := by
          by_contra hsy
          exact not_ridgeLT_false_true (Bool.eq_true_of_not_eq_false hsy) hsx hxy
        exact (ridgeLT_iff_revLex_key hsz hsx).2
          ((revLex_key hsy hsx hxy).trans (revLex_key hsz hsy hyz))
      · exact ridgeLT_true_false hsz hsx
    · have hsy : y.2.2 = true := by
        by_contra hsy
        exact not_ridgeLT_false_true hsz (Bool.eq_false_of_not_eq_true hsy) hyz
      have hsx : x.2.2 = true := by
        by_contra hsx
        exact not_ridgeLT_false_true hsy (Bool.eq_false_of_not_eq_true hsx) hxy
      refine (ridgeLT_true_true hsz hsx).2 ?_
      rcases (ridgeLT_true_true hsy hsx).1 hxy with h1 | ⟨h1, h1'⟩ <;>
        rcases (ridgeLT_true_true hsz hsy).1 hyz with h2 | ⟨h2, h2'⟩
      · exact .inl (h.trans _ hDx _ hDy _ hDz h1 h2)
      · exact .inl (h2 ▸ h1)
      · exact .inl (h1 ▸ h2)
      · exact .inr ⟨h1.trans h2, h2'.trans h1'⟩
  trichotomous := fun ⟨x, hx⟩ ⟨y, hy⟩ h1 h2 => by
    have hDx := (mem_boundaryRidges.1 hx).1
    have hDy := (mem_boundaryRidges.1 hy).1
    simp only at h1 h2
    refine Subtype.ext ?_
    by_contra hne
    simp only at hne
    cases hsx : x.2.2 <;> cases hsy : y.2.2
    · exact (ridgeLT_total_of_false hsx hsy hne).elim h2 h1
    · exact h2 (ridgeLT_true_false hsx hsy)
    · exact h1 (ridgeLT_true_false hsy hsx)
    · by_cases he : x.1 = y.1
      · rcases lt_trichotomy x.2.1 y.2.1 with h3 | h3 | h3
        · exact h2 ((ridgeLT_true_true hsx hsy).2 (.inr ⟨he.symm, h3⟩))
        · exact hne (Prod.ext he (Prod.ext h3 (hsx.trans hsy.symm)))
        · exact h1 ((ridgeLT_true_true hsy hsx).2 (.inr ⟨he, h3⟩))
      · rcases h.total _ hDx _ hDy he with h3 | h3
        · exact h1 ((ridgeLT_true_true hsy hsx).2 (.inl h3))
        · exact h2 ((ridgeLT_true_true hsx hsy).2 (.inl h3))

/-- The order of the ridges is a strict total order on every set of ridges of the boundary. -/
theorem isStrictTotalOrder_ridgeLT_subset (h : IsLinearExtension D tot)
    {S : Finset ((Fin t → ℕ) × Fin t × Bool)} (hS : S ⊆ boundaryRidges D) :
    IsStrictTotalOrder S fun y x => ridgeLT tot y.1 x.1 :=
  have h1 := isStrictTotalOrder_ridgeLT h
  { irrefl := fun x => h1.irrefl ⟨x, hS x.2⟩
    trans := fun x y z => h1.trans ⟨x, hS x.2⟩ ⟨y, hS y.2⟩ ⟨z, hS z.2⟩
    trichotomous := fun x y h2 h3 => Subtype.ext (Subtype.mk.inj
      (h1.trichotomous ⟨x, hS x.2⟩ ⟨y, hS y.2⟩ h2 h3)) }

end TopComb.Squeezed
