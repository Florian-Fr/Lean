module

public import TopComb.GraphComplexes.MatchingGenerators
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# A cocycle modulo three on matching complexes

Let `W` be a linearly ordered set with `3 m + 1` elements. There is a cocycle `F` with values in
`ℤ/3` on the chains with `m` edges of the matching complex on `W` such that, for each list `l` of
the elements of `W`, the value of `F` on the cycle `(ab - ac) * (de - df) * ⋯` of `l` is the sign of
the permutation that sorts `l` (`TopComb.GraphComplexes.exists_isSignCocycle`). In particular these
cycles are not boundaries.

The cocycle is constructed by induction. Let `p, q ∈ W`, and let `G i` be the cocycle on
`W \ {p, q, i}`. The cocycle `F` is `∓ G i` on the faces that contain `{p, i}` or `{q, i}`, but not
both `p` and `q`. On `W \ {p, q, i, j}` the cocycles `G i` and `G j` agree up to sign on the cycles,
because both of them have as values the signs of permutations. Therefore the difference is a
coboundary, and this gives the value of `F` on the faces that contain `{p, i}` and `{q, j}`. The
values on the cycles of all lists follow from the behaviour of these cycles under the exchange of
two elements, `TopComb.GraphComplexes.exists_bd_eq_tripleCycle_add`. This makes the induction in
the exact sequence of S. Bouc explicit.

## References

* S. Bouc, *Homologie de certains ensembles de 2-sous-groupes des groupes symétriques*,
  J. Algebra 150 (1992), 158–186.
* J. Shareshian and M. L. Wachs, *Torsion in the matching complex and chessboard complex*,
  Adv. Math. 212 (2007), 525–570, arXiv:math/0409054.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.GraphComplexes

open SetChain

/-- A property of the lists of the elements of `W` that is preserved by the exchange of two adjacent
elements holds for all lists if it holds for one. -/
theorem list_induction_swap {V : Type*} [DecidableEq V] {W : Finset V} {P : List V → Prop}
    (h : ∀ l₁ u v l₂, (l₁ ++ u :: v :: l₂).Nodup → (l₁ ++ u :: v :: l₂).toFinset = W →
      P (l₁ ++ u :: v :: l₂) → P (l₁ ++ v :: u :: l₂))
    {l l' : List V} (hl : l.Nodup) (hlW : l.toFinset = W) (hl' : l'.Nodup)
    (hlW' : l'.toFinset = W) (hP : P l) : P l' := by
  have key : ∀ {l l' : List V}, l.Perm l' → ∀ p, (p ++ l).Nodup → (p ++ l).toFinset = W →
      P (p ++ l) → P (p ++ l') := by
    intro l l' hp
    induction hp with
    | nil => exact fun p _ _ h => h
    | cons a _ ih =>
      intro p h1 h2 h3
      have := ih (p ++ [a]) (by simpa using h1) (by simpa using h2) (by simpa using h3)
      simpa using this
    | swap a b l => exact fun p h1 h2 h3 => h p b a l h1 h2 h3
    | trans hp _ ih₁ ih₂ =>
      intro p h1 h2 h3
      exact ih₂ p ((hp.append_left p).nodup_iff.1 h1)
        (by rw [← h2, List.toFinset_eq_of_perm _ _ (hp.append_left p)]) (ih₁ p h1 h2 h3)
  exact key (List.perm_of_nodup_nodup_toFinset_eq hl hl' (hlW.trans hlW'.symm)) [] hl hlW hP

variable {V : Type} {E : Type*} [LinearOrder E] [LinearOrder V] {ρ : E ≃ Finset V}

variable (ρ) in
/-- A cocycle on the chains with `m` edges of the matching complex on `W` whose values on the
cycles of the lists of the elements of `W` are the signs of the lists. -/
structure IsSignCocycle (F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3) (W : Finset V) (m : ℕ) :
    Prop where
  /-- The cochain vanishes on all sets that are not faces with `m` edges. -/
  apply_single : ∀ s, s ∉ faces (matchingFaces ρ W) m → F (single s 1) = 0
  /-- The cochain is a cocycle. -/
  apply_bd : ∀ c, supp (ZMod 3) (matchingFaces ρ W) (m + 1) c → F (bd (ZMod 3) c) = 0
  /-- The values on the cycles of the lists. -/
  apply_tripleCycle : ∀ l : List V, l.Nodup → l.toFinset = W →
    F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W

/-- A cochain with the last two properties can be changed outside the faces. -/
theorem exists_isSignCocycle_of (F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3) {W : Finset V} {m : ℕ}
    (hW : #W = 3 * m + 1)
    (h₁ : ∀ c, supp (ZMod 3) (matchingFaces ρ W) (m + 1) c → F (bd (ZMod 3) c) = 0)
    (h₂ : ∀ l : List V, l.Nodup → l.toFinset = W →
      F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W) :
    ∃ F, IsSignCocycle ρ F W m := by
  classical
  let G : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3 := linearCombination (ZMod 3)
    fun s => if s ∈ faces (matchingFaces ρ W) m then F (single s 1) else 0
  have hG : ∀ c, supp (ZMod 3) (matchingFaces ρ W) m c → G c = F c := fun c hc =>
    map_congr_of_support fun s hs => by
      rw [linearCombination_single, one_smul, ite_eq_left
          (show s ∈ faces _ m from (supp_iff _).1 hc s hs)]
  refine ⟨G, fun s hs => ?_, fun c hc => ?_, fun l hl hlW => ?_⟩
  · rw [linearCombination_single, ite_eq_right hs, smul_zero]
  · rw [hG _ (supp_bd _ matchingFaces_down hc), h₁ c hc]
  · rw [hG _ (supp_tripleCycle (r := 1) hl (by rw [← List.toFinset_card_of_nodup hl, hlW, hW])
      (by omega) fun x hx => hlW ▸ List.mem_toFinset.2 hx), h₂ l hl hlW]

/-- For `3 m + 1 ≥ 7`, a cocycle has the correct values on the cycles of all lists if it has the
correct value for one list. -/
theorem apply_tripleCycle_of_two_le {F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3} {W : Finset V}
    {m : ℕ} (hm : 2 ≤ m) (hW : #W = 3 * m + 1)
    (h₁ : ∀ c, supp (ZMod 3) (matchingFaces ρ W) (m + 1) c → F (bd (ZMod 3) c) = 0)
    {l₀ : List V} (hl₀ : l₀.Nodup) (hlW₀ : l₀.toFinset = W)
    (h₀ : F (tripleCycle ρ (ZMod 3) l₀) = oriented (ZMod 3) l₀ W) {l : List V} (hl : l.Nodup)
    (hlW : l.toFinset = W) : F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W := by
  refine list_induction_swap (P := fun l => F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W)
    (fun l₁ u v l₂ hl hlW h => ?_) hl₀ hlW₀ hl hlW h₀
  obtain ⟨y, hy, hby⟩ := exists_bd_eq_tripleCycle_add (ρ := ρ) (R := ZMod 3) (W := W) hm hl
    (by rw [← List.toFinset_card_of_nodup hl, hlW, hW]) fun x hx => hlW ▸ List.mem_toFinset.2 hx
  have h2 := h₁ y hy
  rw [hby, map_add, h] at h2
  rw [eq_neg_of_add_eq_zero_right h2, oriented_swap, Finsupp.neg_apply, neg_neg]

/-- The case of four elements. -/
theorem apply_tripleCycle_of_card_eq_four {F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3}
    {W : Finset V} (hW : #W = 4)
    (h₁ : ∀ c, supp (ZMod 3) (matchingFaces ρ W) 2 c → F (bd (ZMod 3) c) = 0) {p q i j : V}
    (hl₀ : [p, q, i, j].Nodup) (hlW₀ : [p, q, i, j].toFinset = W)
    (h₀ : F (tripleCycle ρ (ZMod 3) [p, q, i, j]) = oriented (ZMod 3) [p, q, i, j] W)
    (h₀' : F (tripleCycle ρ (ZMod 3) [p, q, j, i]) = oriented (ZMod 3) [p, q, j, i] W)
    {l : List V} (hl : l.Nodup) (hlW : l.toFinset = W) :
    F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W := by
  have three : ∀ x : ZMod 3, x + x + x = 0 := by decide
  let g : V → V → ZMod 3 := fun a b => F (cone (ZMod 3) (pairEdge ρ a b) (single ∅ 1))
  have hg : ∀ a b c d, F (tripleCycle ρ (ZMod 3) [a, b, c, d]) = g a b - g a c := by
    intro a b c d
    rw [tripleCycle_cons, tripleCycle_singleton, map_sub]
  have hcomm : ∀ a b, g a b = g b a := fun a b => by simp only [g, pairEdge_comm a b]
  -- disjoint edges have the same value
  have hdis : ∀ {a b c d : V}, [a, b, c, d].Nodup → [a, b, c, d].toFinset = W →
      g a b = g c d := by
    intro a b c d hl hlW
    have hmem : ∀ x ∈ [a, b, c, d], x ∈ W := fun x hx => hlW ▸ List.mem_toFinset.2 hx
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      List.nodup_nil, and_true, not_false_eq_true] at hl
    simp only [List.forall_mem_cons] at hmem
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hl
    obtain ⟨ha, hb, hc, hd, -⟩ := hmem
    have h2 := h₁ (cone (ZMod 3) (pairEdge ρ a b) (cone (ZMod 3) (pairEdge ρ c d) (single ∅ 1)))
      (supp_cone hab ha hb (supp_cone hcd (by simp [hc, Ne.symm hac, Ne.symm hbc])
        (by simp [hd, Ne.symm had, Ne.symm hbd])
        (single_mem_supported _ _ ⟨empty_mem_matchingFaces _, card_empty⟩)))
    simp only [bd_cone_eq, bd_single_one, bdFace, sum_empty, map_zero, sub_zero, map_sub] at h2
    exact (sub_eq_zero.1 h2).symm
  -- the sum over the edges at a point vanishes
  have hstar : ∀ {a b c d : V}, [a, b, c, d].Nodup → [a, b, c, d].toFinset = W →
      g a b + g a c + g a d = 0 := by
    intro a b c d hl hlW
    refine list_induction_swap (P := fun l => ∀ a b c d, l = [a, b, c, d] →
      g a b + g a c + g a d = 0) (fun l₁ u v l₂ hl hlW h => ?_) hl₀ hlW₀ hl hlW ?_ a b c d rfl
    · intro a b c d hl'
      match l₁, l₂, hl' with
      | [], [c, d], rfl =>
        have h2 := h u v c d rfl
        have h3 : g u c = g v d := hdis (by simp at hl ⊢; tauto) (by
          rw [← hlW]; ext x; simp; tauto)
        have h4 : g u d = g v c := hdis (by simp at hl ⊢; tauto) (by
          rw [← hlW]; ext x; simp; tauto)
        rw [← hcomm u v, ← h3, ← h4, ← h2]
        ring
      | [a], [d], rfl =>
        rw [← h a u v d rfl]
        ring
      | [a, b], [], rfl =>
        rw [← h a b u v rfl]
        ring
      | _ :: _ :: _ :: l, l₂, h =>
        have := congrArg List.length h
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at this
        omega
    · rintro a b c d ⟨⟩
      rw [hg] at h₀ h₀'
      rw [show oriented (ZMod 3) [p, q, j, i] = -oriented (ZMod 3) [p, q, i, j] from
        oriented_swap _ [p, q] j i [], Finsupp.neg_apply] at h₀'
      linear_combination three (g p q) - h₀ - h₀'
  refine list_induction_swap (P := fun l => F (tripleCycle ρ (ZMod 3) l) = oriented (ZMod 3) l W)
    (fun l₁ u v l₂ hl hlW h => ?_) hl₀ hlW₀ hl hlW h₀
  have hlen : (l₁ ++ u :: v :: l₂).length = 4 := by rw [← List.toFinset_card_of_nodup hl, hlW, hW]
  rw [oriented_swap, Finsupp.neg_apply, ← h, ← add_eq_zero_iff_eq_neg]
  match l₁, l₂, hlen with
  | [], [c, d], _ =>
    simp only [List.nil_append] at hl hlW ⊢
    have h2 := hstar hl hlW
    have h3 : g u d = g v c := hdis (by simp at hl ⊢; tauto) (by
      rw [← hlW]; ext x; simp; tauto)
    rw [hg, hg, ← hcomm u v, ← h3]
    linear_combination three (g u v) - h2
  | [a], [d], _ =>
    simp only [List.cons_append, List.nil_append]
    rw [hg, hg]
    ring
  | [a, b], [], _ =>
    simp only [List.cons_append, List.nil_append] at hl hlW ⊢
    rw [hg, hg]
    linear_combination three (g a b) - hstar hl hlW
  | _ :: _ :: _ :: l, _, h => simp only [List.cons_append, List.length_cons,
      List.length_append] at h; omega

/-- The oriented simplex of a list with three elements in front. -/
theorem oriented_cons_cons_cons_apply (p q i : V) (l : List V) (W : Finset V) :
    oriented (ZMod 3) (p :: q :: i :: l) W = cone (ZMod 3) p (cone (ZMod 3) q
      (cone (ZMod 3) i (single l.toFinset 1))) W * oriented (ZMod 3) l l.toFinset := by
  rw [oriented_cons, oriented_cons, oriented_cons, oriented_eq_smul (ZMod 3) l]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, single_eq_same, mul_one]
  exact mul_comm _ _

/-- Exchanging the third and the last element of a list. -/
theorem oriented_swap_last (p q i j : V) (l : List V) :
    oriented (ZMod 3) (p :: q :: i :: (l ++ [j])) =
      -oriented (ZMod 3) (p :: q :: j :: (l ++ [i])) := by
  have h : oriented (ZMod 3) (i :: (l ++ [j])) = -oriented (ZMod 3) (j :: (l ++ [i])) := by
    rw [oriented_cons, oriented_append_cons, oriented_cons _ j (l ++ [i]), oriented_append_cons]
    simp only [map_smul, oriented_cons, List.append_nil]
    rw [cone_cone, smul_neg]
  rw [oriented_cons, oriented_cons, h, oriented_cons _ p, oriented_cons _ q, map_neg, map_neg]

/-- The value of a cocycle on the boundary of a chain with one further vertex `q`. -/
theorem apply_bd_eq_sum {F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3} {W : Finset V} {m : ℕ}
    (hF : IsSignCocycle ρ F W m) {q : V} (hq : q ∉ W) {y : Finset E →₀ ZMod 3}
    (hy : supp (ZMod 3) (matchingFaces ρ (insert q W)) (m + 1) y) :
    F (bd (ZMod 3) y) = ∑ j ∈ W, F (coef (ZMod 3) (pairEdge ρ q j) y) := by
  have h1 := sub_sum_cone_mem (p := q) (T := W) hy hq subset_rfl
  rw [erase_insert hq] at h1
  have h2 := hF.apply_bd _ h1
  -- faces with an edge at `q` are not faces on `W`
  have h3 : ∀ j, ∀ x, F (cone (ZMod 3) (pairEdge ρ q j) x) = 0 := by
    intro j x
    have h4 : F (cone (ZMod 3) (pairEdge ρ q j) x) =
        (0 : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3) (cone (ZMod 3) (pairEdge ρ q j) x) :=
      map_congr_of_support fun s hs => by
        obtain ⟨t, -, -, rfl⟩ := exists_of_cone_apply_ne_zero _ hs
        rw [LinearMap.zero_apply]
        exact hF.apply_single _ fun h => pairEdge_notMem h.1 hq (mem_insert_self _ _)
    rw [h4, LinearMap.zero_apply]
  rw [map_sub, map_sum, map_sub, map_sum, sub_eq_zero] at h2
  rw [h2]
  refine sum_congr rfl fun j _ => ?_
  rw [bd_cone_eq, map_sub, h3, sub_zero]

variable [Fintype V]

/-- **The inductive step**: cocycles on the sets `W \ {p, q, i}` give a cocycle on `W` with the
correct value on the cycles of the lists that begin with `p` and `q`. -/
theorem exists_cocycle_step {W : Finset V} {m : ℕ} (hW : #W = 3 * m + 4) {p q : V} (hp : p ∈ W)
    (hq : q ∈ W) (hpq : p ≠ q) {G : V → (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3}
    (hG : ∀ i ∈ W \ {p, q}, IsSignCocycle ρ (G i) ((W \ {p, q}).erase i) m) :
    ∃ F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3,
      (∀ c, supp (ZMod 3) (matchingFaces ρ W) (m + 2) c → F (bd (ZMod 3) c) = 0) ∧
      ∀ i l, (p :: q :: i :: l).Nodup → (p :: q :: i :: l).toFinset = W →
        F (tripleCycle ρ (ZMod 3) (p :: q :: i :: l)) =
          oriented (ZMod 3) (p :: q :: i :: l) W := by
  set T := W \ {p, q} with hT
  have hmemT : ∀ {i}, i ∈ T ↔ i ∈ W ∧ i ≠ p ∧ i ≠ q := by intro i; simp [hT]
  have hpT : p ∉ T := by simp [hmemT]
  have hqT : q ∉ T := by simp [hmemT]
  have hTcard : #T = 3 * m + 2 := by
    rw [hT, card_sdiff_of_subset (by simp [insert_subset_iff, hp, hq]), card_pair hpq]
    omega
  -- the sign of the elements `p, q, i` in front of the other elements
  let ε : V → ZMod 3 := fun i => cone (ZMod 3) p (cone (ZMod 3) q
      (cone (ZMod 3) i (single (T.erase i) 1))) W
  have hε : ∀ i l, l.toFinset = T.erase i → oriented (ZMod 3) (p :: q :: i :: l) W =
      ε i * oriented (ZMod 3) l (T.erase i) := by
    intro i l hl
    rw [oriented_cons_cons_cons_apply, hl]
  -- on the cycles of `W \ {p, q, i, j}`, the cocycles `G i` and `G j` agree up to sign
  have hker : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ∀ x, supp (ZMod 3) (matchingFaces ρ ((T.erase i).erase j)) m x → bd (ZMod 3) x = 0 →
        (ε i • G i + ε j • G j) x = 0 := by
    intro i hi j hj hij x hx hbx
    have hcard : #((T.erase i).erase j) = 3 * m := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩), card_erase_of_mem hi]
      omega
    refine (Submodule.mem_bot (ZMod 3)).1 (tripleSpan_le_comap (ε i • G i + ε j • G j) ⊥
      (fun l hl hlU => ?_) (fun y hy => ?_) (mem_tripleSpan_of_cycle (.inl hcard) hx hbx))
    · have hmem : ∀ x, x ∈ l ↔ x ≠ j ∧ x ≠ i ∧ x ∈ T := fun x => by
        rw [← List.mem_toFinset, hlU, mem_erase, mem_erase]
      have hlen : l.length = 3 * m := by rw [← List.toFinset_card_of_nodup hl, hlU, hcard]
      have h1 : ∀ a b, (a = i ∧ b = j ∨ a = j ∧ b = i) →
          ε a * G a (tripleCycle ρ (ZMod 3) l) =
            oriented (ZMod 3) (p :: q :: a :: (l ++ [b])) W := by
        intro a b hab
        have ha : a ∈ T := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
        have hbl : b ∉ l := by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hmem]
        have hlb : (l ++ [b]).toFinset = T.erase a := by
          ext x
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hmem, mem_erase]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases h : x = b
            · simp [h, hij.symm, hj]
            · simp [h]
          · by_cases h : x = b
            · simp [h, hij, hi]
            · simp [h]
        rw [hε a _ hlb, ← tripleCycle_append_singleton hlen b,
          (hG a ha).apply_tripleCycle _ (List.nodup_append.2 ⟨hl, List.nodup_singleton b, by
            rintro x hx y hy rfl
            exact hbl (List.mem_singleton.1 hy ▸ hx)⟩) hlb]
      rw [Submodule.mem_bot, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, h1 i j (.inl ⟨rfl, rfl⟩), h1 j i (.inr ⟨rfl, rfl⟩),
        oriented_swap_last, Finsupp.neg_apply, neg_add_cancel]
    · rw [Submodule.mem_bot, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        (hG i hi).apply_bd y (supp_matchingFaces_mono (erase_subset _ _) hy),
        (hG j hj).apply_bd y (supp_matchingFaces_mono (erase_subset_erase _ (erase_subset _ _)) hy)]
      simp
  -- the difference is a coboundary
  have hh : ∀ i j, ∃ k : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3, i ∈ T → j ∈ T → i ≠ j →
      ∀ x, supp (ZMod 3) (matchingFaces ρ ((T.erase i).erase j)) m x →
        k (bd (ZMod 3) x) = (ε i • G i + ε j • G j) x := by
    intro i j
    by_cases h : i ∈ T ∧ j ∈ T ∧ i ≠ j
    · obtain ⟨k, hk⟩ := exists_factor (Finsupp.supported (ZMod 3) (ZMod 3)
        (faces (matchingFaces ρ ((T.erase i).erase j)) m)) (bd (ZMod 3)) (ε i • G i + ε j • G j)
        (hker i h.1 j h.2.1 h.2.2)
      exact ⟨k, fun _ _ _ => hk⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose k hk using hh
  let F : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    ∑ i ∈ T, (ε i • G i ∘ₗ coef (ZMod 3) (pairEdge ρ q i) -
      ε i • G i ∘ₗ coef (ZMod 3) (pairEdge ρ p i)) -
    ∑ i ∈ T, ∑ j ∈ T, k i j ∘ₗ coef (ZMod 3) (pairEdge ρ q j) ∘ₗ coef (ZMod 3) (pairEdge ρ p i)
  have hF : ∀ x, F x = ∑ i ∈ T, (ε i * G i (coef (ZMod 3) (pairEdge ρ q i) x) -
      ε i * G i (coef (ZMod 3) (pairEdge ρ p i) x)) -
      ∑ i ∈ T, ∑ j ∈ T, k i j (coef (ZMod 3) (pairEdge ρ q j)
        (coef (ZMod 3) (pairEdge ρ p i) x)) := by
    intro x
    simp [F, LinearMap.sum_apply]
  refine ⟨F, fun c hc => ?_, fun i l hl hlW => ?_⟩
  · -- the cocycle condition
    set a : V → V → (Finset E →₀ ZMod 3) := fun i j =>
      coef (ZMod 3) (pairEdge ρ q j) (coef (ZMod 3) (pairEdge ρ p i) c) with ha
    have haii : ∀ i, a i i = 0 := fun i => by
      rw [ha]
      simp only [pairEdge_comm q i]
      exact coef_of_avoids (avoids_of_supp (supp_coef p i hc) q (by simp))
    have h1 : ∀ i ∈ T, G i (bd (ZMod 3) (coef (ZMod 3) (pairEdge ρ p i) c)) =
        ∑ j ∈ T, G i (a i j) := by
      intro i hi
      rw [apply_bd_eq_sum (hG i hi) (q := q) (by simp [hqT])
        (supp_matchingFaces_mono (fun x hx => by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_erase, hmemT] at hx ⊢
          tauto) (supp_coef p i hc)), ← add_sum_erase T _ hi, haii, map_zero, zero_add]
    have h2 : ∀ i ∈ T, G i (bd (ZMod 3) (coef (ZMod 3) (pairEdge ρ q i) c)) =
        -∑ j ∈ T, G i (a j i) := by
      intro i hi
      rw [apply_bd_eq_sum (hG i hi) (q := p) (by simp [hpT])
        (supp_matchingFaces_mono (fun x hx => by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_erase, hmemT] at hx ⊢
          tauto) (supp_coef q i hc)), ← add_sum_erase T _ hi, haii, map_zero, zero_add,
          ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [coef_coef, map_neg]
    have h3 : ∀ i ∈ T, ∀ j ∈ T, k i j (bd (ZMod 3) (a i j)) =
        ε i * G i (a i j) + ε j * G j (a i j) := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        simp [haii]
      · rw [hk i j hi hj hij _ (supp_matchingFaces_mono (fun x hx => by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_erase, hmemT] at hx ⊢
          tauto) (supp_coef q j (supp_coef p i hc)))]
        simp [ha]
    rw [hF]
    simp only [coef_bd, map_neg, neg_neg]
    rw [sum_congr rfl fun i hi => by rw [h1 i hi, h2 i hi],
      sum_congr (s₂ := T) rfl fun i hi => sum_congr (s₂ := T) rfl fun j hj => h3 i hi j hj]
    simp only [neg_neg, mul_neg, sub_neg_eq_add, sum_add_distrib, Finset.mul_sum]
    rw [sum_comm (f := fun i j => ε i * G i (a j i))]
    ring
  · -- the values on the cycles
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨⟨-, hpi, hpl⟩, ⟨hqi, hql⟩, hil, hl⟩ := hl
    have hmem : ∀ x, x ∈ W ↔ x = p ∨ x = q ∨ x = i ∨ x ∈ l := fun x => by
      rw [← hlW]; simp
    have hi : i ∈ T := hmemT.2 ⟨(hmem i).2 (by simp), Ne.symm hpi, Ne.symm hqi⟩
    have hlT : l.toFinset = T.erase i := by
      ext x
      rw [List.mem_toFinset, mem_erase, hmemT, hmem]
      constructor
      · intro hx
        exact ⟨fun h => hil (h ▸ hx), by simp [hx], fun h => hpl (h ▸ hx), fun h => hql (h ▸ hx)⟩
      · tauto
    have hsupp : supp (ZMod 3) (matchingFaces ρ (T.erase i)) m (tripleCycle ρ (ZMod 3) l) :=
      supp_tripleCycle (r := 1) hl (by
        rw [← List.toFinset_card_of_nodup hl, hlT, card_erase_of_mem hi]; omega) (by omega)
        fun x hx => hlT ▸ List.mem_toFinset.2 hx
    have hpv : ∀ j, Avoids (ZMod 3) (pairEdge ρ p j) (tripleCycle ρ (ZMod 3) l) := fun j =>
      avoids_of_supp hsupp j (by simp [hpT])
    have hqv : ∀ j, Avoids (ZMod 3) (pairEdge ρ q j) (tripleCycle ρ (ZMod 3) l) := fun j =>
      avoids_of_supp hsupp j (by simp [hqT])
    have h1 : ∀ j ∈ T, coef (ZMod 3) (pairEdge ρ p j)
        (tripleCycle ρ (ZMod 3) (p :: q :: i :: l)) =
          if j = i then -tripleCycle ρ (ZMod 3) l else 0 := by
      intro j hj
      have hj := hmemT.1 hj
      rw [tripleCycle_cons, map_sub, coef_cone_apply (hpv j), coef_cone_apply (hpv j),
        ite_eq_right (pairEdge_ne_left hj.2.2 hj.2.1), zero_sub]
      split_ifs with h2 h3 h3
      · rfl
      · exact absurd h2 (pairEdge_ne_left h3 hj.2.1)
      · exact absurd (h3 ▸ rfl) h2
      · exact neg_zero
    have h2 : ∀ j ∈ T, coef (ZMod 3) (pairEdge ρ q j)
        (tripleCycle ρ (ZMod 3) (p :: q :: i :: l)) = 0 := by
      intro j hj
      have hj := hmemT.1 hj
      have h3 : ∀ x, pairEdge ρ q j ≠ pairEdge ρ p x := fun x =>
        (pairEdge_ne hpq hj.2.1.symm).symm
      rw [tripleCycle_cons, map_sub, coef_cone_apply (hqv j), coef_cone_apply (hqv j),
        ite_eq_right (h3 q), ite_eq_right (h3 i), sub_zero]
    rw [hF, sum_eq_single_of_mem i hi, h1 i hi, h2 i hi, ite_eq_left rfl, sum_eq_zero, hε i l hlT]
    · simp [(hG i hi).apply_tripleCycle l hl hlT]
    · intro j hj
      refine sum_eq_zero fun j' hj' => ?_
      rw [h1 j hj]
      split_ifs
      · rw [map_neg, coef_of_avoids (hqv j'), neg_zero, map_zero]
      · rw [map_zero, map_zero]
    · intro j hj hji
      rw [h1 j hj, h2 j hj, ite_eq_right hji]
      simp

/-- **A cocycle modulo three.** If `W` has `3 m + 1` elements, the matching complex on `W` has a
cocycle with values in `ℤ/3` whose value on the cycle `(ab - ac) * (de - df) * ⋯` of each list of
the elements of `W` is the sign of the list. -/
theorem exists_isSignCocycle {m : ℕ} {W : Finset V} (hW : #W = 3 * m + 1) :
    ∃ F, IsSignCocycle ρ F W m := by
  induction m generalizing W with
  | zero =>
    obtain ⟨w, rfl⟩ := card_eq_one.1 hW
    refine exists_isSignCocycle_of (lapply ∅) hW (fun c hc => ?_) fun l hl hlW => ?_
    · have : c = 0 := by
        ext s
        by_contra hs
        obtain ⟨h1, h2⟩ := (supp_iff _).1 hc s hs
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #s by omega)
        have h3 := card_le_card (h1.1 x hx).1
        rw [(h1.1 x hx).2, card_singleton] at h3
        omega
      rw [this, map_zero, map_zero]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1
        ((List.toFinset_card_of_nodup hl).symm.trans (by rw [hlW, card_singleton]))
      have h1 := oriented_of_pairwise (ZMod 3) (List.pairwise_singleton (· < ·) a)
      rw [h1, hlW, tripleCycle_singleton]
      simp
  | succ m ih =>
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < #W by omega)
    have hTcard : #(W \ {p, q}) = 3 * m + 2 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hp, hq]), card_pair hpq]
      omega
    have hG : ∀ i, ∃ G : (Finset E →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3, i ∈ W \ {p, q} →
        IsSignCocycle ρ G ((W \ {p, q}).erase i) m := by
      intro i
      by_cases hi : i ∈ W \ {p, q}
      · obtain ⟨G, hG⟩ := ih (W := (W \ {p, q}).erase i) (by rw [card_erase_of_mem hi]; omega)
        exact ⟨G, fun _ => hG⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose G hG using hG
    obtain ⟨F, hF, hFl⟩ := exists_cocycle_step (by omega) hp hq hpq hG
    refine exists_isSignCocycle_of F hW hF fun l hl hlW => ?_
    -- a list that begins with `p` and `q`
    have hl₀ : (p :: q :: (W \ {p, q}).toList).Nodup := by
      simp [hpq, nodup_toList]
    have hlW₀ : (p :: q :: (W \ {p, q}).toList).toFinset = W := by
      ext x
      by_cases h1 : x = p
      · simp [h1, hp]
      by_cases h2 : x = q
      · simp [h2, hq]
      simp [h1, h2]
    have hlen : (W \ {p, q}).toList.length = 3 * m + 2 := by rw [length_toList, hTcard]
    match m, hlen with
    | 0, hlen =>
      obtain ⟨i, j, hij⟩ := List.length_eq_two.1 hlen
      rw [hij] at hl₀ hlW₀
      refine apply_tripleCycle_of_card_eq_four hW hF hl₀ hlW₀ (hFl i [j] hl₀ hlW₀)
        (hFl j [i] ?_ ?_) hl hlW
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hl₀ ⊢
        tauto
      · rw [← hlW₀]; ext x; simp only [List.mem_toFinset, List.mem_cons]; tauto
    | m + 1, hlen =>
      obtain ⟨i, l', hil⟩ := List.exists_cons_of_length_eq_add_one hlen
      rw [hil] at hl₀ hlW₀
      exact apply_tripleCycle_of_two_le (by omega) hW hF hl₀ hlW₀ (hFl i l' hl₀ hlW₀) hl hlW

end TopComb.GraphComplexes
