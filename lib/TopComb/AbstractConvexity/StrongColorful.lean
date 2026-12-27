module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import TopComb.AbstractConvexity.StrongHelly

/-!
# Colorful Carathéodory and Tverberg theorems for bounded VC dimension

Let the family of convex sets of a convexity space have VC dimension at most `d`. Finite sets
`S 0, S 1, …` of points are called color classes; a *transversal* chooses a point from each class.

* `TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset`: **the strong colorful
  Carathéodory theorem** for `d + 1` classes: some transversal contains `⋂ i, hull (S i)` in its
  hull, and already the points of the other classes contain one class in their hull.
* `TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals`: **the colorful Tverberg
  theorem** for `d + 1` pairwise disjoint classes with at least `d (r - 1) + 1` points: there are
  `r` pairwise disjoint transversals whose hulls have a common point.
* `TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ`,
  `TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ`: the analogues for `d`
  classes with at least `(d - 1) (r - 1) + 1` points, if any `d` points in convex position have the
  hull `X`.

## The proof

Choose a transversal with maximal hull. If one of its points lies in the hull of the other points,
then by maximality the class of this point is contained in the hull of the other points; the class
is *omitted*. Otherwise the transversal is in convex position. This does not occur for more than `d`
classes, and for `d` classes the hull is `X` under the additional assumption.

For the theorems of Tverberg type choose such transversals again and again and delete the points
that are used. Suppose that the class `i` has to be omitted `b i` times, where a transversal with
hull `X` counts for all classes. The numbers of points suffice to continue until this holds for some
class `i`: a round in which the class `j` is omitted deletes no point of `S j` and at most one point
of the other classes, and a round with hull `X` deletes a point of each class, but reduces the
numbers `b j` for all other classes, of which there is at least one. A remaining point of `S i` lies
in all hulls.

## References

* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
-/

@[expose] public section

open Finset
open scoped Function

namespace TopComb.AbstractConvexity

variable {X κ : Type*} {C : Convex.ClosureSpace X} {d n r : ℕ}

/-! ### Colorful Carathéodory theorems -/

/-- **A transversal with maximal hull.** Finitely many nonempty finite sets of points have a
transversal `p` such that the following holds for each `i`: if the point `p i` lies in the hull of
the other points, then the whole set `S i` lies in the hull of the other points. -/
theorem exists_transversal_maximal [Finite κ] {S : κ → Finset X} (hS : ∀ i, (S i).Nonempty) :
    ∃ p : κ → X, (∀ i, p i ∈ S i) ∧
      ∀ i, p i ∈ C.hull (p '' {i}ᶜ) → (S i : Set X) ⊆ C.hull (p '' {i}ᶜ) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨p, hp, hmax⟩ := exists_maximalFor (fun p : κ → X => C.hull (Set.range p))
    (Fintype.piFinset S) (Fintype.piFinset_nonempty.2 hS)
  rw [Fintype.mem_piFinset] at hp
  refine ⟨p, hp, fun i hi q hq => ?_⟩
  have h1 : Function.update p i q ∈ Fintype.piFinset S := Fintype.mem_piFinset.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hq
    · simpa [hj] using hp j
  have h2 : C.hull (Set.range p) ⊆ C.hull (p '' {i}ᶜ) := by
    refine C.hull_min ?_ (C.hull_mem _)
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    · exact hi
    · exact C.subset_hull _ ⟨j, hj, rfl⟩
  have h3 : p '' {i}ᶜ ⊆ Set.range (Function.update p i q) := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, Function.update_of_ne hj _ _⟩
  exact h2 (hmax h1 (h2.trans (C.hull_mono h3)) (C.subset_hull _ ⟨i, by simp⟩))

/-- If no point of a family lies in the hull of the other points, then the points are different and
in convex position. -/
theorem injective_and_convexPosition {p : κ → X} (h : ∀ i, p i ∉ C.hull (p '' {i}ᶜ)) :
    Function.Injective p ∧ ConvexPosition C (Set.range p) := by
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact h i (C.subset_hull _ ⟨j, Ne.symm hne, hij.symm⟩)
  refine ⟨hinj, ?_⟩
  rintro _ ⟨i, rfl⟩ hi
  refine h i (C.hull_mono ?_ hi)
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact ⟨j, fun hji => hj (congrArg p hji), rfl⟩

/-- The hull of a transversal that contains a class in the hull of its other points contains the
intersection of the hulls of the classes. -/
theorem iInter_hull_subset_of_subset {S : κ → Finset X} {p : κ → X} {i : κ}
    (h : (S i : Set X) ⊆ C.hull (p '' {i}ᶜ)) :
    ⋂ j, C.hull (S j : Set X) ⊆ C.hull (Set.range p) :=
  (Set.iInter_subset _ i).trans
    ((C.hull_min h (C.hull_mem _)).trans (C.hull_mono (Set.image_subset_range p _)))

/-- One of more than `d` classes is contained in the hull of a transversal of the other classes, if
the convex sets have VC dimension at most `d`. -/
theorem VCDimLE.exists_transversal_subset_hull [Fintype κ] (h : VCDimLE C.sets d)
    (hκ : d < Fintype.card κ) {S : κ → Finset X} (hS : ∀ i, (S i).Nonempty) :
    ∃ p : κ → X, (∀ i, p i ∈ S i) ∧ ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ) := by
  classical
  obtain ⟨p, hp, hmax⟩ := exists_transversal_maximal (C := C) hS
  refine ⟨p, hp, ?_⟩
  by_contra! hcon
  obtain ⟨hinj, hpos⟩ := injective_and_convexPosition (C := C) (p := p)
    fun i hi => hcon i (hmax i hi)
  have := vcDimLE_iff_forall_convexPosition.1 h (univ.image p) (by simpa using hpos)
  rw [card_image_of_injective _ hinj, card_univ] at this
  omega

/-- **The strong colorful Carathéodory theorem** (Theorem 3.13 of arXiv:2607.29403). Let the family
of convex sets have VC dimension at most `d`, and let `S 0, …, S d` be nonempty finite sets of
points. There is a transversal `p` whose hull contains the intersection of the hulls of the sets
`S i`. Moreover, for some `i` the hull of the points `p j`, `j ≠ i`, contains `S i`. -/
theorem VCDimLE.exists_transversal_iInter_hull_subset (h : VCDimLE C.sets d)
    {S : Fin (d + 1) → Finset X} (hS : ∀ i, (S i).Nonempty) :
    ∃ p : Fin (d + 1) → X, (∀ i, p i ∈ S i) ∧
      ⋂ i, C.hull (S i : Set X) ⊆ C.hull (Set.range p) ∧
      ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ) := by
  obtain ⟨p, hp, i, hi⟩ := h.exists_transversal_subset_hull (by simp) hS
  exact ⟨p, hp, iInter_hull_subset_of_subset hi, i, hi⟩

/-- For `d` classes there is a transversal with hull `X`, or a class is contained in the hull of a
transversal of the other classes, if any `d` points in convex position have the hull `X`. -/
theorem exists_transversal_of_hull_eq_univ [Fintype κ] (hκ : Fintype.card κ = d)
    (hX : ∀ T : Finset X, #T = d → ConvexPosition C (T : Set X) → C.hull (T : Set X) = Set.univ)
    {S : κ → Finset X} (hS : ∀ i, (S i).Nonempty) :
    ∃ p : κ → X, (∀ i, p i ∈ S i) ∧
      (C.hull (Set.range p) = Set.univ ∨ ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ)) := by
  classical
  obtain ⟨p, hp, hmax⟩ := exists_transversal_maximal (C := C) hS
  refine ⟨p, hp, or_iff_not_imp_right.2 fun hcon => ?_⟩
  rw [not_exists] at hcon
  obtain ⟨hinj, hpos⟩ := injective_and_convexPosition (C := C) (p := p)
    fun i hi => hcon i (hmax i hi)
  simpa using hX (univ.image p) (by rw [card_image_of_injective _ hinj, card_univ, hκ])
    (by simpa using hpos)

/-- **A strong colorful Carathéodory theorem for `d` classes** (Theorem 3.15 of arXiv:2607.29403).
Let any `d` points in convex position have the hull `X`, and let `S 0, …, S (d - 1)` be nonempty
finite sets of points. There is a transversal whose hull contains the intersection of the hulls of
the sets `S i`. Moreover, if no transversal has the hull `X`, then for some transversal `p` and
some `i` the hull of the points `p j`, `j ≠ i`, contains `S i`. The assumption implies that the
convex sets have VC dimension at most `d`. -/
theorem exists_transversal_iInter_hull_subset_of_hull_eq_univ
    (hX : ∀ T : Finset X, #T = d → ConvexPosition C (T : Set X) → C.hull (T : Set X) = Set.univ)
    {S : Fin d → Finset X} (hS : ∀ i, (S i).Nonempty) :
    (∃ p : Fin d → X, (∀ i, p i ∈ S i) ∧
      ⋂ i, C.hull (S i : Set X) ⊆ C.hull (Set.range p)) ∧
    ((¬ ∃ p : Fin d → X, (∀ i, p i ∈ S i) ∧ C.hull (Set.range p) = Set.univ) →
      ∃ p : Fin d → X, (∀ i, p i ∈ S i) ∧ ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ)) := by
  obtain ⟨p, hp, h | ⟨i, hi⟩⟩ := exists_transversal_of_hull_eq_univ (Fintype.card_fin d) hX hS
  · exact ⟨⟨p, hp, h ▸ Set.subset_univ _⟩, fun hcon => (hcon ⟨p, hp, h⟩).elim⟩
  · exact ⟨⟨p, hp, iInter_hull_subset_of_subset hi⟩, fun _ => ⟨p, hp, i, hi⟩⟩

/-! ### Rounds -/

variable (C) in
/-- `HasRounds C S i n`: there are `n` choices `T k` of points from the classes `S j`, where a
choice with `¬ E k` contains no point of the class `S i`, such that no point is used twice, and
some point of `S i` lies in the hulls of all the choices. -/
def HasRounds (S : κ → Finset X) (i : κ) (n : ℕ) : Prop :=
  ∃ (T : Fin n → κ → X) (E : Fin n → Prop), (∀ k j, (j ≠ i ∨ E k) → T k j ∈ S j) ∧
    (∀ j k l, (j ≠ i ∨ E k) → (j ≠ i ∨ E l) → T k j = T l j → k = l) ∧
    ∃ z ∈ S i, ∀ k, z ∈ C.hull (T k '' {j | j ≠ i ∨ E k})

/-- Rounds with points of smaller classes. -/
theorem HasRounds.mono {S S' : κ → Finset X} {i : κ} (h : HasRounds C S' i n)
    (hS : ∀ j, S' j ⊆ S j) : HasRounds C S i n := by
  obtain ⟨T, E, h1, h2, z, hz, h3⟩ := h
  exact ⟨T, E, fun k j hj => hS j (h1 k j hj), h2, z, hS i hz, h3⟩

/-- A single round. -/
theorem hasRounds_one {S : κ → Finset X} {i : κ} {p : κ → X} {e : Prop} (hp : ∀ j, p j ∈ S j)
    {z : X} (hz : z ∈ S i) (h : z ∈ C.hull (p '' {j | j ≠ i ∨ e})) : HasRounds C S i 1 :=
  ⟨fun _ => p, fun _ => e, fun _ j _ => hp j, fun _ _ _ _ _ _ => Subsingleton.elim _ _, z, hz,
    fun _ => h⟩

/-- One more round `p`, whose points do not belong to the classes that are used in the other
rounds. -/
theorem HasRounds.cons [DecidableEq X] {S S' : κ → Finset X} {i : κ} (h : HasRounds C S' i n)
    {p : κ → X} {e : Prop} (hp : ∀ j, p j ∈ S j) (hS : ∀ j, S' j ⊆ S j)
    (hS' : ∀ j, (j ≠ i ∨ e) → S' j ⊆ (S j).erase (p j))
    (hz : ∀ z ∈ S' i, z ∈ C.hull (p '' {j | j ≠ i ∨ e})) : HasRounds C S i (n + 1) := by
  obtain ⟨T, E, h1, h2, z, hzS, h3⟩ := h
  have hne (j k) (hj : j ≠ i ∨ e) (hk : j ≠ i ∨ E k) : T k j ≠ p j :=
    ne_of_mem_erase (hS' j hj (h1 k j hk))
  refine ⟨Fin.cons p T, Fin.cons e E, fun k j hj => ?_, fun j k l hk hl hkl => ?_, z, hS i hzS,
    fun k => ?_⟩
  · cases k using Fin.cases with
    | zero => exact hp j
    | succ k => exact hS j (h1 k j hj)
  · cases k using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => rfl
      | succ l => exact (hne j l hk hl hkl.symm).elim
    | succ k =>
      cases l using Fin.cases with
      | zero => exact (hne j k hl hk hkl).elim
      | succ l => exact congrArg Fin.succ (h2 j k l hk hl hkl)
  · cases k using Fin.cases with
    | zero => exact hz z hzS
    | succ k => exact h3 k

/-- **Complete transversals from rounds.** If the class `S i` has at least `n` points, then the
rounds in which it is omitted can be completed. -/
theorem HasRounds.exists_transversals {S : κ → Finset X} {i : κ} (h : HasRounds C S i n)
    (hn : n ≤ #(S i)) : ∃ T : Fin n → κ → X, (∀ k j, T k j ∈ S j) ∧
      (∀ j, Function.Injective fun k => T k j) ∧ (⋂ k, C.hull (Set.range (T k))).Nonempty := by
  classical
  obtain ⟨T, E, h1, h2, z, -, h3⟩ := h
  -- the points of `S i` that are used, and `n` points of `S i` that contain them
  have hinj : Set.InjOn (fun k => T k i) ({k | E k} : Finset (Fin n)) := fun k hk l hl hkl =>
    h2 i k l (Or.inr (by simpa using hk)) (Or.inr (by simpa using hl)) hkl
  obtain ⟨t, ht, htS, htc⟩ := exists_subsuperset_card_eq
    (s := ({k | E k} : Finset (Fin n)).image fun k => T k i) (t := S i) (n := n)
    (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact h1 k i (Or.inr (by simpa using hk)))
    (card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))) hn
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (by rw [Fintype.card_fin, htc]) ht hinj
  have hT (k j) (hj : j ≠ i ∨ E k) : Function.update (T k) i (g k) j = T k j := by
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact hg k (by simpa using hj)
    · rw [Function.update_of_ne hji]
  refine ⟨fun k => Function.update (T k) i (g k), fun k j => ?_, fun j k l hkl => ?_, z,
    Set.mem_iInter.2 fun k => C.hull_mono ?_ (h3 k)⟩
  · rcases eq_or_ne j i with rfl | hji
    · simpa using htS (g k).2
    · dsimp only
      rw [hT k j (Or.inl hji)]
      exact h1 k j (Or.inl hji)
  · rcases eq_or_ne j i with rfl | hji
    · simpa [Subtype.coe_inj] using hkl
    · simp only [hT _ j (Or.inl hji)] at hkl
      exact h2 j k l (Or.inl hji) (Or.inl hji) hkl
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hT k j hj⟩

/-- **The construction of rounds.** Let there be at least two classes, and suppose that classes with
at least one point have a transversal with hull `X`, or a transversal such that one class is
contained in the hull of the points from the other classes. If `b i ≥ 1` for all `i` and the class
`S i` has more than `∑_{j ≠ i} (b j - 1)` points, then for some `i` there are `b i` rounds. -/
theorem exists_hasRounds [Fintype κ] [DecidableEq κ] (hκ : 2 ≤ Fintype.card κ)
    (H : ∀ S : κ → Finset X, (∀ i, (S i).Nonempty) → ∃ p : κ → X, (∀ i, p i ∈ S i) ∧
      (C.hull (Set.range p) = Set.univ ∨ ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ)))
    (b : κ → ℕ) (hb : ∀ i, 1 ≤ b i) (S : κ → Finset X)
    (hS : ∀ i, ∑ j ∈ univ.erase i, (b j - 1) < #(S i)) : ∃ i, HasRounds C S i (b i) := by
  classical
  induction hN : ∑ i, b i using Nat.strong_induction_on generalizing b S with
  | _ N ih =>
  subst hN
  have hS0 (i) : (S i).Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (hS i))
  have h0κ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp, hfull | ⟨i, hi⟩⟩ := H S hS0
  · -- a transversal with hull `X`
    by_cases h1 : ∃ i, b i = 1
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨z, hz⟩ := hS0 i
      refine ⟨i, hi ▸ hasRounds_one (e := True) hp hz ?_⟩
      simp [hfull]
    · push Not at h1
      have hb2 (i) : 2 ≤ b i := by
        have := hb i
        have := h1 i
        omega
      obtain ⟨i, hr⟩ := ih (∑ i, (b i - 1)) (sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
          have := hb i
          omega) (fun i => b i - 1) (fun i => by
          have := hb2 i
          omega) (fun i => (S i).erase (p i)) (fun i => by
          rw [card_erase_of_mem (hp i)]
          have h2 : ∑ j ∈ univ.erase i, (b j - 1) =
              ∑ j ∈ univ.erase i, (b j - 1 - 1) + (Fintype.card κ - 1) := by
            rw [← card_univ, ← card_erase_of_mem (mem_univ i), card_eq_sum_ones, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            have := hb2 j
            omega
          have := hS i
          omega) rfl
      refine ⟨i, ?_⟩
      have h3 := hr.cons (S := S) (e := True) hp (fun j => erase_subset _ _)
        (fun j _ => subset_rfl) fun z _ => by simp [hfull]
      rwa [Nat.sub_add_cancel (hb i)] at h3
  · -- the class `i` is omitted
    have hset : {i}ᶜ = {j | j ≠ i ∨ False} := by
      ext j
      simp
    rw [hset] at hi
    rcases (hb i).eq_or_lt with hbi | hbi
    · obtain ⟨z, hz⟩ := hS0 i
      exact ⟨i, hbi ▸ hasRounds_one hp hz (hi hz)⟩
    have hsum (j) (hj : j ≠ i) : ∑ l ∈ univ.erase j, (b l - 1) =
        ∑ l ∈ univ.erase j, (Function.update b i (b i - 1) l - 1) + 1 := by
      have hij : i ∈ univ.erase j := mem_erase.2 ⟨hj.symm, mem_univ i⟩
      rw [← sum_erase_add _ _ hij, ← sum_erase_add _ _ hij, Function.update_self,
        sum_congr rfl fun l hl => by rw [← Function.update_of_ne (ne_of_mem_erase hl) (b i - 1) b]]
      omega
    have hS'S (j) : (if j = i then S j else (S j).erase (p j)) ⊆ S j := by
      split_ifs
      · exact subset_rfl
      · exact erase_subset _ _
    obtain ⟨i', hr⟩ := ih (∑ j, Function.update b i (b i - 1) j)
      (sum_lt_sum (fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]) ⟨i, mem_univ i, by
        rw [Function.update_self]
        omega⟩) (Function.update b i (b i - 1)) (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          omega
        · simpa [hj] using hb j) (fun j => if j = i then S j else (S j).erase (p j)) (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [ite_eq_left rfl, sum_congr rfl fun l hl => by
            rw [Function.update_of_ne (ne_of_mem_erase hl)]]
          exact hS j
        · rw [ite_eq_right hj, card_erase_of_mem (hp j)]
          have := hS j
          have := hsum j hj
          omega) rfl
    rcases eq_or_ne i' i with rfl | hi'
    · refine ⟨i', ?_⟩
      have h3 := hr.cons (S := S) (e := False) hp hS'S (fun j hj => by
        rw [ite_eq_right (by simpa using hj)]) fun z hz => hi (by simpa using hz)
      rwa [Function.update_self, Nat.sub_add_cancel (hb i')] at h3
    · rw [Function.update_of_ne hi'] at hr
      exact ⟨i', hr.mono hS'S⟩

/-- **Disjoint transversals with a common point.** The conclusion of the colorful Tverberg theorems
for at least two classes with more than `(c - 1) (r - 1)` points, where `c` is the number of
classes. The classes need not be disjoint; no point of a class is used twice for this class. -/
theorem exists_transversals_of_forall [Fintype κ] (hκ : 2 ≤ Fintype.card κ)
    (H : ∀ S : κ → Finset X, (∀ i, (S i).Nonempty) → ∃ p : κ → X, (∀ i, p i ∈ S i) ∧
      (C.hull (Set.range p) = Set.univ ∨ ∃ i, (S i : Set X) ⊆ C.hull (p '' {i}ᶜ)))
    {S : κ → Finset X} (hS : ∀ i, (Fintype.card κ - 1) * (r - 1) + 1 ≤ #(S i)) :
    ∃ T : Fin r → κ → X, (∀ k j, T k j ∈ S j) ∧ (∀ j, Function.Injective fun k => T k j) ∧
      (⋂ k, C.hull (Set.range (T k))).Nonempty := by
  classical
  obtain ⟨i₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨z, -⟩ : (S i₀).Nonempty := card_pos.1 (by have := hS i₀; omega)
    exact ⟨Fin.elim0, fun k => k.elim0, fun _ k => k.elim0, z, Set.mem_iInter.2 fun k => k.elim0⟩
  obtain ⟨i, hi⟩ := exists_hasRounds hκ H (fun _ => r) (fun _ => hr) S fun i => by
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul]
    exact hS i
  refine hi.exists_transversals (le_trans ?_ (hS i))
  have : 1 * (r - 1) ≤ (Fintype.card κ - 1) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Transversals of pairwise disjoint classes are disjoint if no point is used twice for the same
class. -/
theorem pairwise_disjoint_range_of_injective {S : κ → Finset X} (hd : Pairwise (Disjoint on S))
    {T : Fin r → κ → X} (hT : ∀ k j, T k j ∈ S j) (hinj : ∀ j, Function.Injective fun k => T k j) :
    Pairwise (Disjoint on fun k => Set.range (T k)) := by
  intro k l hkl
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  rcases eq_or_ne i j with rfl | hij
  · exact hkl (hinj i hj).symm
  · exact disjoint_left.1 (hd hij) (hT k i) (hj ▸ hT l j)

/-- **The colorful Tverberg theorem** (Theorem 3.14 of arXiv:2607.29403). Let the family of convex
sets have VC dimension at most `d`, and let `S 0, …, S d` be pairwise disjoint finite sets of points
with at least `d (r - 1) + 1` elements. There are `r` pairwise disjoint transversals of these sets
whose hulls have a common point. -/
theorem VCDimLE.exists_disjoint_transversals (h : VCDimLE C.sets d) {S : Fin (d + 1) → Finset X}
    (hd : Pairwise (Disjoint on S)) (hS : ∀ i, d * (r - 1) + 1 ≤ #(S i)) :
    ∃ T : Fin r → Fin (d + 1) → X, (∀ k j, T k j ∈ S j) ∧
      Pairwise (Disjoint on fun k => Set.range (T k)) ∧
      (⋂ k, C.hull (Set.range (T k))).Nonempty := by
  obtain ⟨x, -⟩ : (S 0).Nonempty := card_pos.1 (by have := hS 0; omega)
  have : Nonempty X := ⟨x⟩
  have hd0 := h.pos
  obtain ⟨T, hT, hinj, hz⟩ := exists_transversals_of_forall (C := C) (r := r) (S := S)
    (by simpa using Nat.succ_le_of_lt hd0) (fun S hS => by
      obtain ⟨p, hp, hi⟩ := h.exists_transversal_subset_hull (by simp) hS
      exact ⟨p, hp, Or.inr hi⟩) (by simpa using hS)
  exact ⟨T, hT, pairwise_disjoint_range_of_injective hd hT hinj, hz⟩

/-- **A colorful Tverberg theorem for `d` classes** (Theorem 3.16 of arXiv:2607.29403, for `d ≥ 2`).
Let any `d` points in convex position have the hull `X`, and let `S 0, …, S (d - 1)` be pairwise
disjoint finite sets of points with at least `(d - 1) (r - 1) + 1` elements. There are `r` pairwise
disjoint transversals of these sets whose hulls have a common point. For `d = 1` the convexity with
the only convex sets `∅` and `X` and a set `S 0` with one point show that the assumption `d ≥ 2`
is needed. The assumption implies that the convex sets have VC dimension at most `d`. -/
theorem exists_disjoint_transversals_of_hull_eq_univ (hd2 : 2 ≤ d)
    (hX : ∀ T : Finset X, #T = d → ConvexPosition C (T : Set X) → C.hull (T : Set X) = Set.univ)
    {S : Fin d → Finset X} (hd : Pairwise (Disjoint on S))
    (hS : ∀ i, (d - 1) * (r - 1) + 1 ≤ #(S i)) :
    ∃ T : Fin r → Fin d → X, (∀ k j, T k j ∈ S j) ∧
      Pairwise (Disjoint on fun k => Set.range (T k)) ∧
      (⋂ k, C.hull (Set.range (T k))).Nonempty := by
  obtain ⟨T, hT, hinj, hz⟩ := exists_transversals_of_forall (C := C) (r := r) (S := S)
    (by simpa using hd2)
    (fun S hS => exists_transversal_of_hull_eq_univ (Fintype.card_fin d) hX hS) (by simpa using hS)
  exact ⟨T, hT, pairwise_disjoint_range_of_injective hd hT hinj, hz⟩

end TopComb.AbstractConvexity
