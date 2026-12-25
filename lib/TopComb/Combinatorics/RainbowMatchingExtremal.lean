module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TopComb.Combinatorics.RainbowMatching

/-!
# Uniqueness of the extreme case in Drisko's theorem

By Drisko's theorem `2n - 1` matchings of size `n` in a bipartite graph have a rainbow matching of
size `n`. This file determines the families of `2n - 2` matchings of size `n` without a rainbow
matching of size `n`, `n ≥ 2`: the edges form a cycle of length `2n`, `n - 1` of the matchings
consist of the even edges of the cycle and the other `n - 1` ones of the odd edges. This is
`TopComb.exists_cycle_of_not_exists_rainbowMatching`, a conjecture of A. A. Drisko and a theorem of
R. Aharoni, D. Kotlar and R. Ziv. By `TopComb.not_exists_rainbowMatching_of_cycle` these families
have no rainbow matching of size `n`.

It implies the description of the extreme case of the theorem of Erdős, Ginzburg and Ziv:
`TopComb.forall_sum_ne_zero_iff` determines the families of `2n - 2` elements of `ℤ/n` without `n`
members of sum zero.

The proof considers a rainbow matching `e` with `n - 1` colors `I` and a further edge `x₀`, disjoint
from it, of a color `g₀ ∈ I`. The process of `TopComb.RainbowMatching.Reach` adds exactly one index
in every step, and as long as `g₀` is not reached, the added index does not depend on the color.
-/

@[expose] public section

open Finset

namespace TopComb

variable {A B ι : Type*}

namespace RainbowMatching

variable {M : ι → Finset (A × B)} {I J K R U : Finset ι} {e f : ι → A × B} {n : ℕ} {g₀ : ι}
  {x₀ : A × B}

theorem Active.mono {R' : Finset ι} {a : A} (h : Active I e R a) (hR : R ⊆ R') :
    Active I e R' a := fun i hi hia => hR (h i hi hia)

theorem next_mono {N : Finset (A × B)} {R' : Finset ι} (hR : R ⊆ R') :
    next I e N R ⊆ next I e N R' := fun g hg => by
  obtain ⟨hgI, a, ha, haN⟩ := mem_next.mp hg
  exact mem_next.mpr ⟨hgI, a, ha.mono hR, haN⟩

/-- Two rainbow matchings with different colors and without common vertices form one. -/
theorem exists_isRainbowMatching_union [DecidableEq ι] (he : IsRainbowMatching M I e)
    (hf : IsRainbowMatching M J f) (hIJ : Disjoint I J)
    (h1 : ∀ i ∈ I, ∀ j ∈ J, (e i).1 ≠ (f j).1) (h2 : ∀ i ∈ I, ∀ j ∈ J, (e i).2 ≠ (f j).2) :
    ∃ g, IsRainbowMatching M (I ∪ J) g ∧ #(I ∪ J) = #I + #J := by
  have hgI : ∀ i ∈ I, (if i ∈ I then e i else f i) = e i := fun i hi => ite_eq_left hi
  have hgJ : ∀ j ∈ J, (if j ∈ I then e j else f j) = f j := fun j hj =>
    ite_eq_right (disjoint_right.mp hIJ hj)
  refine ⟨fun i => if i ∈ I then e i else f i, ⟨fun i hi => ?_, fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_⟩, card_union_of_disjoint hIJ⟩
  · rcases mem_union.mp hi with hi | hi
    · simpa only [hgI i hi] using he.mem i hi
    · simpa only [hgJ i hi] using hf.mem i hi
  all_goals
    simp only at hij
    rcases mem_union.mp (mem_coe.mp hi) with hi | hi <;>
      rcases mem_union.mp (mem_coe.mp hj) with hj | hj
  · rw [hgI i hi, hgI j hj] at hij
    exact he.fst_injOn hi hj hij
  · rw [hgI i hi, hgJ j hj] at hij
    exact absurd hij (h1 i hi j hj)
  · rw [hgJ i hi, hgI j hj] at hij
    exact absurd hij.symm (h1 j hj i hi)
  · rw [hgJ i hi, hgJ j hj] at hij
    exact hf.fst_injOn hi hj hij
  · rw [hgI i hi, hgI j hj] at hij
    exact he.snd_injOn hi hj hij
  · rw [hgI i hi, hgJ j hj] at hij
    exact absurd hij (h2 i hi j hj)
  · rw [hgJ i hi, hgI j hj] at hij
    exact absurd hij.symm (h2 j hj i hi)
  · rw [hgJ i hi, hgJ j hj] at hij
    exact hf.snd_injOn hi hj hij

/-- The edges of a matching that is contained in sufficiently many `M u` can be colored. -/
theorem exists_isRainbowMatching_of_subset [Nonempty (A × B)] {W : Finset (A × B)}
    (hW : IsBipartiteMatching W) (hWU : ∀ u ∈ U, W ⊆ M u) (hc : #W ≤ #U) :
    ∃ J ⊆ U, ∃ f, IsRainbowMatching M J f ∧ #J = #W ∧ ∀ j ∈ J, f j ∈ W := by
  classical
  obtain ⟨J, hJU, hJ⟩ := exists_subset_card_eq hc
  let φ : J ≃ W := Fintype.equivOfCardEq (by simp [hJ])
  let f : ι → A × B := fun i => if h : i ∈ J then φ ⟨i, h⟩ else Classical.arbitrary _
  have hf : ∀ i (h : i ∈ J), f i = φ ⟨i, h⟩ := fun i h => dite_eq_left h
  have hfW : ∀ i ∈ J, f i ∈ W := fun i h => by rw [hf i h]; exact (φ ⟨i, h⟩).2
  have hinj : Set.InjOn f J := fun i hi j hj hij => by
    rw [hf i hi, hf j hj] at hij
    exact congrArg Subtype.val (φ.injective (Subtype.ext hij))
  refine ⟨J, hJU, f, ⟨fun i hi => hWU i (hJU hi) (hfW i hi), fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_⟩, hJ, hfW⟩
  · exact hinj hi hj (hW.1 (hfW i hi) (hfW j hj) hij)
  · exact hinj hi hj (hW.2 (hfW i hi) (hfW j hj) hij)

/-- A rainbow matching `e` with `n - 1` colors `I`, a further edge `x₀` of a color `g₀ ∈ I` that is
disjoint from it, and `n - 1` colors `U` that are not used, in a family of matchings of size `n`
without a rainbow matching of size `n`. -/
structure IsDoubled (M : ι → Finset (A × B)) (n : ℕ) (I U : Finset ι) (e : ι → A × B) (g₀ : ι)
    (x₀ : A × B) : Prop where
  isMatching : ∀ i, IsBipartiteMatching (M i)
  card_eq : ∀ i, #(M i) = n
  card_ne : ∀ J f, IsRainbowMatching M J f → #J ≠ n
  isRainbow : IsRainbowMatching M I e
  disj : Disjoint I U
  card_I : #I + 1 = n
  card_U : #U + 1 = n
  mem_I : g₀ ∈ I
  mem_M : x₀ ∈ M g₀
  fst_ne : ∀ i ∈ I, (e i).1 ≠ x₀.1
  snd_ne : ∀ i ∈ I, (e i).2 ≠ x₀.2

namespace IsDoubled

variable [DecidableEq ι]

/-- The two edges of the color `g₀` can be interchanged. -/
theorem swap (h : IsDoubled M n I U e g₀ x₀) :
    IsDoubled M n I U (Function.update e g₀ x₀) g₀ (e g₀) := by
  have hE := isRainbowMatching_insert (h.isRainbow.mono (erase_subset g₀ I)) (notMem_erase g₀ I)
    h.mem_M (fun k hk => h.fst_ne k (mem_of_mem_erase hk))
    fun k hk => h.snd_ne k (mem_of_mem_erase hk)
  rw [insert_erase h.mem_I] at hE
  refine ⟨h.isMatching, h.card_eq, h.card_ne, hE, h.disj, h.card_I, h.card_U, h.mem_I,
    h.isRainbow.mem _ h.mem_I, fun i hi => ?_, fun i hi => ?_⟩
  all_goals
    by_cases hig : i = g₀
    · rw [hig, Function.update_self]
      first | exact (h.fst_ne g₀ h.mem_I).symm | exact (h.snd_ne g₀ h.mem_I).symm
    · rw [Function.update_of_ne hig]
      intro h'
      first
        | exact hig (h.isRainbow.fst_injOn hi h.mem_I h')
        | exact hig (h.isRainbow.snd_injOn hi h.mem_I h')

/-- The edge `x₀` does not belong to a matching of an unused color. -/
theorem notMem (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) : x₀ ∉ M k := fun hx => by
  have hkI := disjoint_right.mp h.disj hk
  refine h.card_ne _ _ (isRainbowMatching_insert h.isRainbow hkI hx h.fst_ne h.snd_ne) ?_
  rw [card_insert_of_notMem hkI, h.card_I]

theorem notMem' (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) : e g₀ ∉ M k :=
  h.swap.notMem hk

/-- All edges of unused colors at active vertices end at second components of the matching. -/
theorem exists_snd_eq (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) {k : ι} (hk : k ∈ U)
    (hkK : k ∉ K) {x : A × B} (hx : x ∈ M k) (hact : Active I e R x.1) :
    ∃ i ∈ I, (e i).2 = x.2 := by
  by_contra! hnot
  obtain ⟨I', e', h1, h2⟩ := hR.augment
    (fun h' => (mem_union.mp h').elim (disjoint_right.mp h.disj hk) hkK) hx hact hnot
  exact h.card_ne I' e' h1 (h2.trans h.card_I)

theorem card_lt_card_next (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) (hRI : R ⊆ I)
    {k : ι} (hk : k ∈ U) (hkK : k ∉ K) : #R < #(next I e (M k) R) := by
  have h1 := card_add_card_le_card_next_add_card (h.isMatching k) hRI fun x hx hact =>
    h.exists_snd_eq hR hk hkK hx hact
  have h2 := h.card_eq k
  have h3 := h.card_I
  omega

theorem reach_insert (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) {k : ι} (hk : k ∈ U)
    (hkK : k ∉ K) : Reach M I e (insert k K) (R ∪ next I e (M k) R) :=
  hR.step fun h' => (mem_union.mp h').elim (disjoint_right.mp h.disj hk) hkK

/-- The process adds at most one index in every step. -/
theorem card_le (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) (hRI : R ⊆ I)
    (hK : K ⊆ U) : #R ≤ #K := by
  induction hd : #U - #K generalizing K R with
  | zero =>
    have h1 := card_le_card hRI
    have h2 := h.card_I
    have h3 := h.card_U
    omega
  | succ d ih =>
    obtain ⟨k, hk, hkK⟩ : ∃ k ∈ U, k ∉ K := by
      by_contra! hcon
      have := card_le_card (show U ⊆ K from hcon)
      omega
    have h1 := ih (h.reach_insert hR hk hkK) (union_subset hRI next_subset)
      (insert_subset hk hK) (by rw [card_insert_of_notMem hkK]; omega)
    rw [card_insert_of_notMem hkK] at h1
    have h2 := h.card_lt_card_next hR hRI hk hkK
    have h3 := card_le_card (subset_union_right (s₁ := R) (s₂ := next I e (M k) R))
    omega

/-- If the process has added one index in every step, then this holds for the next step. -/
theorem subset_next (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) (hRI : R ⊆ I)
    (hK : K ⊆ U) (hc : #R = #K) {k : ι} (hk : k ∈ U) (hkK : k ∉ K) :
    R ⊆ next I e (M k) R ∧ #(next I e (M k) R) = #R + 1 ∧
      Reach M I e (insert k K) (next I e (M k) R) := by
  have h1 := h.reach_insert hR hk hkK
  have h2 := h.card_le h1 (union_subset hRI next_subset) (insert_subset hk hK)
  rw [card_insert_of_notMem hkK] at h2
  have h3 := h.card_lt_card_next hR hRI hk hkK
  have h4 : next I e (M k) R = R ∪ next I e (M k) R :=
    eq_of_subset_of_card_le subset_union_right (by omega)
  refine ⟨h4 ▸ subset_union_left, ?_, h4 ▸ h1⟩
  rw [← h4] at h2
  omega

/-- Every first component of the matching is covered by all unused colors. -/
theorem exists_mem_fst (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) {i : ι} (hi : i ∈ I) :
    ∃ x ∈ M k, x.1 = (e i).1 := by
  have h1 := h.subset_next (reach_empty h.isRainbow) (empty_subset _) (empty_subset _) rfl hk
    (notMem_empty k)
  by_contra! hcon
  -- The set `{i}` could be reached without a color.
  have h2 : ∀ x ∈ M k, Active I e {i} x.1 → ∃ j ∈ I, (e j).2 = x.2 := fun x hx hact => by
    refine h.exists_snd_eq (reach_empty h.isRainbow) hk (notMem_empty k) hx fun j hj hjx => ?_
    obtain rfl := mem_singleton.mp (hact j hj hjx)
    exact absurd hjx.symm (hcon x hx)
  have h3 := card_add_card_le_card_next_add_card (h.isMatching k) (singleton_subset_iff.mpr hi) h2
  have h4 : next I e (M k) {i} ⊆ next I e (M k) ∅ := fun g hg => by
    obtain ⟨hgI, a, ha, hag⟩ := mem_next.mp hg
    refine mem_next.mpr ⟨hgI, a, fun j hj hja => ?_, hag⟩
    obtain rfl := mem_singleton.mp (ha j hj hja)
    exact absurd hja.symm (hcon _ hag)
  have h5 := card_le_card h4
  have h6 := h.card_eq k
  have h7 := h.card_I
  rw [card_singleton] at h3
  rw [h1.2.1, card_empty] at h5
  omega

/-- If the addition of `x` to `R` adds `x` to `next I e N R`, then `e x` is an edge in `N`. -/
private theorem mem_of_mem_next_insert {N : Finset (A × B)} {x : ι}
    (hx : x ∈ next I e N (insert x R)) (hxR : x ∉ next I e N R) : e x ∈ N := by
  obtain ⟨hxI, a, ha, hax⟩ := mem_next.mp hx
  by_cases h : (e x).1 = a
  · rw [← h] at hax
    exact hax
  · refine absurd (mem_next.mpr ⟨hxI, a, fun i hi hia => ?_, hax⟩) hxR
    exact (mem_insert.mp (ha i hi hia)).resolve_left fun h' => h (h' ▸ hia)

/-- **Independence of the color.** As long as `g₀` is not reached, the next index is the same for
all unused colors. -/
theorem next_eq_next (h : IsDoubled M n I U e g₀ x₀) (hR : Reach M I e K R) (hRI : R ⊆ I)
    (hK : K ⊆ U) (hc : #R = #K) (hg : g₀ ∉ R) {k k' : ι} (hk : k ∈ U) (hkK : k ∉ K) (hk' : k' ∈ U)
    (hkK' : k' ∉ K) : next I e (M k) R = next I e (M k') R := by
  induction hd : #I - #R using Nat.strong_induction_on generalizing K R k k' with
  | _ d ih =>
  by_contra hne
  have hkk : k ≠ k' := fun h' => hne (h' ▸ rfl)
  -- The first step with one of the colors and the second one with the other color.
  have key : ∀ l ∈ U, l ∉ K → ∀ l' ∈ U, l' ∉ K → l ≠ l' →
      next I e (M l) R ≠ next I e (M l') R → ∃ x ∈ I, x ∉ R ∧ x ≠ g₀ ∧
        next I e (M l) R = insert x R ∧ Reach M I e (insert l K) (insert x R) ∧
        next I e (M l') (insert x R) = next I e (M l) R ∪ next I e (M l') R := by
    intro l hl hlK l' hl' hlK' hll hne
    obtain ⟨h1, h2, h3⟩ := h.subset_next hR hRI hK hc hl hlK
    obtain ⟨h1', h2', -⟩ := h.subset_next hR hRI hK hc hl' hlK'
    obtain ⟨x, hx, hxR⟩ : ∃ x ∈ next I e (M l) R, x ∉ R := by
      by_contra! hcon
      have := card_le_card (show next I e (M l) R ⊆ R from hcon)
      omega
    have h4 : next I e (M l) R = insert x R := by
      refine (eq_of_subset_of_card_le (insert_subset hx h1) ?_).symm
      rw [h2, card_insert_of_notMem hxR]
    have hxI := next_subset hx
    rw [h4] at h3
    have hK' : insert l K ⊆ U := insert_subset hl hK
    have hl'' : l' ∉ insert l K := fun h' => (mem_insert.mp h').elim (fun h' => hll h'.symm) hlK'
    obtain ⟨h5, h6, -⟩ := h.subset_next h3 (insert_subset hxI hRI) hK'
      (by rw [card_insert_of_notMem hxR, card_insert_of_notMem hlK, hc]) hl' hl''
    have h7 : next I e (M l) R ∪ next I e (M l') R ⊆ next I e (M l') (insert x R) :=
      union_subset (h4 ▸ h5) (next_mono (subset_insert _ _))
    have h8 : #(next I e (M l) R) < #(next I e (M l) R ∪ next I e (M l') R) := by
      refine card_lt_card (subset_union_left.ssubset_of_ne fun h' => hne ?_)
      exact (eq_of_subset_of_card_le (union_eq_left.mp h'.symm) (by omega)).symm
    have h9 := (eq_of_subset_of_card_le h7 (by
      rw [card_insert_of_notMem hxR] at h6
      omega)).symm
    refine ⟨x, hxI, hxR, fun hxg => ?_, h4, h3, h9⟩
    subst hxg
    refine h.notMem' hl' (mem_of_mem_next_insert (h5 (mem_insert_self _ _)) fun hx' => hne ?_)
    rw [h4]
    refine eq_of_subset_of_card_le (insert_subset hx' h1') ?_
    rw [h2', card_insert_of_notMem hxR]
  obtain ⟨x, hxI, hxR, hxg, hx1, hx2, hx3⟩ := key k hk hkK k' hk' hkK' hkk hne
  obtain ⟨y, hyI, hyR, hyg, hy1, hy2, hy3⟩ := key k' hk' hkK' k hk hkK hkk.symm (Ne.symm hne)
  have hxy : x ≠ y := fun h' => hne (by rw [hx1, hy1, h'])
  -- There is a third color.
  have hcard : #R + 3 ≤ #I := by
    have h1 : insert g₀ (insert x (insert y R)) ⊆ I :=
      insert_subset h.mem_I (insert_subset hxI (insert_subset hyI hRI))
    have h2 := card_le_card h1
    rwa [card_insert_of_notMem (by simp [hg, hxg.symm, hyg.symm]),
      card_insert_of_notMem (by simp [hxR, hxy]), card_insert_of_notMem hyR] at h2
  obtain ⟨l, hl, hl'⟩ : ∃ l ∈ U, l ∉ insert k (insert k' K) := by
    by_contra! hcon
    have h1 := card_le_card (show U ⊆ insert k (insert k' K) from hcon)
    have h2 := card_insert_le k (insert k' K)
    have h3 := card_insert_le k' K
    have h4 := h.card_I
    have h5 := h.card_U
    omega
  simp only [mem_insert, not_or] at hl'
  obtain ⟨hlk, hlk', hlK⟩ := hl'
  have h1 : next I e (M k') (insert x R) = next I e (M l) (insert x R) :=
    ih (#I - #(insert x R)) (by rw [card_insert_of_notMem hxR]; omega) hx2
      (insert_subset hxI hRI) (insert_subset hk hK)
      (by rw [card_insert_of_notMem hxR, card_insert_of_notMem hkK, hc])
      (by simp [hg, hxg.symm]) hk' (by simp [hkK', hkk.symm]) hl (by simp [hlk, hlK]) rfl
  have h2 : next I e (M k) (insert y R) = next I e (M l) (insert y R) :=
    ih (#I - #(insert y R)) (by rw [card_insert_of_notMem hyR]; omega) hy2
      (insert_subset hyI hRI) (insert_subset hk' hK)
      (by rw [card_insert_of_notMem hyR, card_insert_of_notMem hkK', hc])
      (by simp [hg, hyg.symm]) hk (by simp [hkK, hkk]) hl (by simp [hlk', hlK]) rfl
  have h3 : next I e (M l) (insert x R) = next I e (M l) (insert y R) := by
    rw [← h1, ← h2, hx3, hy3, union_comm]
  -- The edge of color `l` at the first component of `e x` leads to a contradiction.
  obtain ⟨p, hp, hpx⟩ := h.exists_mem_fst hl hxI
  have hact : Active I e (insert x R) p.1 := fun i hi hip => by
    rw [h.isRainbow.fst_injOn hi hxI (hip.trans hpx)]
    exact mem_insert_self _ _
  obtain ⟨g, hgI, hgp⟩ := h.exists_snd_eq hx2 hl (by simp [hlk, hlK]) hp hact
  have h4 : g ∈ next I e (M l) (insert y R) := by
    rw [← h3]
    exact mem_next.mpr ⟨hgI, p.1, hact, by rw [hgp]; exact hp⟩
  obtain ⟨-, a, ha, hag⟩ := mem_next.mp h4
  have h5 : (a, (e g).2) = p := (h.isMatching l).2 hag hp hgp
  have h6 := ha x hxI (hpx.symm.trans (congrArg Prod.fst h5).symm)
  exact (mem_insert.mp h6).elim hxy hxR

/-- The first component of `x₀` is covered by all unused colors. -/
theorem exists_mem_fst₀ (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) :
    ∃ x ∈ M k, x.1 = x₀.1 := by
  simpa using h.swap.exists_mem_fst hk h.mem_I

/-- The matchings of the unused colors have no edge outside of the first components of the edges
`e i`, `i ∈ I`, and `x₀`. -/
theorem fst_eq_of_active (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) {x : A × B}
    (hx : x ∈ M k) (hact : Active I e ∅ x.1) : x.1 = x₀.1 := by
  have hR := reach_empty h.isRainbow
  obtain ⟨y, hy, hyx⟩ := h.exists_mem_fst₀ hk
  have hya : Active I e ∅ y.1 := fun i hi hiy => absurd (hiy.trans hyx) (h.fst_ne i hi)
  obtain ⟨i, hi, hix⟩ := h.exists_snd_eq hR hk (notMem_empty k) hx hact
  obtain ⟨j, hj, hjy⟩ := h.exists_snd_eq hR hk (notMem_empty k) hy hya
  have h1 := (h.subset_next hR (empty_subset _) (empty_subset _) rfl hk (notMem_empty k)).2.1
  have h2 : i = j := card_le_one.mp h1.le i (mem_next.mpr ⟨hi, x.1, hact, by rw [hix]; exact hx⟩) j
    (mem_next.mpr ⟨hj, y.1, hya, by rw [hjy]; exact hy⟩)
  rw [← hyx, (h.isMatching k).2 hx hy (hix.symm.trans (h2 ▸ hjy))]

private theorem next_eq_next_of_forall (h : IsDoubled M n I U e g₀ x₀) (hRI : R ⊆ I) (hg : g₀ ∉ R)
    (hR : ∀ K ⊆ U, #K = #R → Reach M I e K R) {k k' : ι} (hk : k ∈ U) (hk' : k' ∈ U) :
    next I e (M k) R = next I e (M k') R := by
  have h1 := h.card_I
  have h2 := h.card_U
  have h3 : #R < #I := card_lt_card (hRI.ssubset_of_ne fun h' => hg (h' ▸ h.mem_I))
  by_cases hc : #R + 2 ≤ #U
  · have h4 := le_card_sdiff {k, k'} U
    have h5 := card_le_two (a := k) (b := k')
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := U \ {k, k'}) (n := #R) (by omega)
    refine h.next_eq_next (hR K (hK.trans sdiff_subset) hKc) hRI (hK.trans sdiff_subset) hKc.symm
      hg hk (fun h' => ?_) hk' fun h' => ?_
    · simpa using (mem_sdiff.mp (hK h')).2
    · simpa using (mem_sdiff.mp (hK h')).2
  · have h4 : ∀ l ∈ U, next I e (M l) R = I := fun l hl => by
      obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := U.erase l) (n := #R)
        (by rw [card_erase_of_mem hl]; omega)
      have hKU := hK.trans (erase_subset _ _)
      have h5 := (h.subset_next (hR K hKU hKc) hRI hKU hKc.symm hl
        fun h' => notMem_erase l U (hK h')).2.1
      exact eq_of_subset_of_card_le next_subset (by omega)
    rw [h4 k hk, h4 k' hk']

/-- The index `g₀` can be reached such that all edges at active vertices are common to all unused
colors and lead to `g₀` or to an index that was reached before. -/
theorem exists_common (h : IsDoubled M n I U e g₀ x₀) :
    ∃ R ⊆ I, g₀ ∉ R ∧ (∀ k ∈ U, ∀ k' ∈ U, ∀ x ∈ M k, Active I e R x.1 → x ∈ M k') ∧
      ∀ k ∈ U, ∀ x ∈ M k, Active I e R x.1 → ∃ g ∈ insert g₀ R, (e g).2 = x.2 := by
  suffices key : ∀ d, ∀ R ⊆ I, #I - #R = d → g₀ ∉ R → (∀ K ⊆ U, #K = #R → Reach M I e K R) →
      (∀ k ∈ U, ∀ k' ∈ U, ∀ x ∈ M k, Active I e R x.1 → x ∈ M k') →
      ∃ R ⊆ I, g₀ ∉ R ∧ (∀ k ∈ U, ∀ k' ∈ U, ∀ x ∈ M k, Active I e R x.1 → x ∈ M k') ∧
        ∀ k ∈ U, ∀ x ∈ M k, Active I e R x.1 → ∃ g ∈ insert g₀ R, (e g).2 = x.2 by
    have h0 : ∀ K ⊆ U, #K = #(∅ : Finset ι) → Reach M I e K ∅ := fun K _ hK => by
      rw [card_eq_zero.mp (hK.trans card_empty)]
      exact reach_empty h.isRainbow
    refine key _ ∅ (empty_subset _) rfl (notMem_empty _) h0 fun k hk k' hk' x hx hact => ?_
    obtain ⟨y, hy, hyx⟩ := h.exists_mem_fst₀ hk'
    have hyx' : y.1 = x.1 := hyx.trans (h.fst_eq_of_active hk hx hact).symm
    have hR := reach_empty h.isRainbow
    obtain ⟨i, hi, hix⟩ := h.exists_snd_eq hR hk (notMem_empty k) hx hact
    obtain ⟨j, hj, hjy⟩ := h.exists_snd_eq hR hk' (notMem_empty k') hy (hyx' ▸ hact)
    have h1 := (h.subset_next hR (empty_subset _) (empty_subset _) rfl hk' (notMem_empty k')).2.1
    have h2 : i ∈ next I e (M k') ∅ := by
      rw [h.next_eq_next_of_forall (empty_subset _) (notMem_empty _) h0 hk' hk]
      exact mem_next.mpr ⟨hi, x.1, hact, by rw [hix]; exact hx⟩
    have h3 : i = j := card_le_one.mp h1.le i h2 j
      (mem_next.mpr ⟨hj, y.1, hyx' ▸ hact, by rw [hjy]; exact hy⟩)
    have h4 : y = x := Prod.ext hyx' (hjy.symm.trans (h3 ▸ hix))
    exact h4 ▸ hy
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R hRI hd hg hR hC
  have h1 := h.card_I
  have h2 := h.card_U
  have h3 : #R < #I := card_lt_card (hRI.ssubset_of_ne fun h' => hg (h' ▸ h.mem_I))
  -- The next set for every color.
  have hstep : ∀ l ∈ U, ∀ K ⊆ U, l ∉ K → #K = #R → R ⊆ next I e (M l) R ∧
      #(next I e (M l) R) = #R + 1 ∧ Reach M I e (insert l K) (next I e (M l) R) :=
    fun l hl K hK hlK hKc => h.subset_next (hR K hK hKc) hRI hK hKc.symm hl hlK
  obtain ⟨u, hu⟩ : U.Nonempty := card_pos.mp (by omega)
  have hsame : ∀ l ∈ U, next I e (M l) R = next I e (M u) R := fun l hl =>
    h.next_eq_next_of_forall hRI hg hR hl hu
  obtain ⟨K₀, hK₀, hK₀c⟩ := exists_subset_card_eq (s := U.erase u) (n := #R)
    (by rw [card_erase_of_mem hu]; omega)
  obtain ⟨hs1, hs2, -⟩ := hstep u hu K₀ (hK₀.trans (erase_subset _ _))
    (fun h' => notMem_erase u U (hK₀ h')) hK₀c
  by_cases hgn : g₀ ∈ next I e (M u) R
  · refine ⟨R, hRI, hg, hC, fun k hk x hx hact => ?_⟩
    have h5 : insert g₀ R = next I e (M k) R := by
      rw [hsame k hk]
      refine eq_of_subset_of_card_le (insert_subset hgn hs1) ?_
      rw [hs2, card_insert_of_notMem hg]
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := U.erase k) (n := #R)
      (by rw [card_erase_of_mem hk]; omega)
    obtain ⟨g, hgI, hgx⟩ := h.exists_snd_eq (hR K (hK.trans (erase_subset _ _)) hKc) hk
      (fun h' => notMem_erase k U (hK h')) hx hact
    exact ⟨g, h5 ▸ mem_next.mpr ⟨hgI, x.1, hact, by rw [hgx]; exact hx⟩, hgx⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = next I e (M u) R := ⟨_, rfl⟩
  rw [← hR'] at hs1 hs2 hgn
  have hR'I : R' ⊆ I := hR' ▸ next_subset
  have h4 : #R' < #I := card_lt_card (hR'I.ssubset_of_ne fun h' => hgn (h' ▸ h.mem_I))
  have hGood : ∀ K ⊆ U, #K = #R' → Reach M I e K R' := fun K hK hKc => by
    obtain ⟨l, hl⟩ : K.Nonempty := card_pos.mp (by omega)
    have h5 := (hstep l (hK hl) (K.erase l) ((erase_subset _ _).trans hK) (notMem_erase _ _)
      (by rw [card_erase_of_mem hl]; omega)).2.2
    rwa [insert_erase hl, hsame l (hK hl), ← hR'] at h5
  refine ih (#I - #R') (by omega) R' hR'I rfl hgn hGood fun k hk k' hk' x hx hact => ?_
  by_cases hxR : Active I e R x.1
  · exact hC k hk k' hk' x hx hxR
  unfold Active at hxR
  push Not at hxR
  obtain ⟨z, hz, hzx, hzR⟩ := hxR
  obtain ⟨y, hy, hyz⟩ := h.exists_mem_fst hk' hz
  have hyx : y.1 = x.1 := hyz.trans hzx
  -- The second component at the vertex of `e z` belongs to the last index.
  have hlast : ∀ l ∈ U, ∀ w ∈ M l, w.1 = x.1 →
      ∃ g ∈ next I e (M u) R', g ∉ R' ∧ (e g).2 = w.2 := fun l hl w hw hwx => by
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := U.erase l) (n := #R')
      (by rw [card_erase_of_mem hl]; omega)
    have hwa : Active I e R' w.1 := hwx ▸ hact
    obtain ⟨g, hg, hgw⟩ := h.exists_snd_eq (hGood K (hK.trans (erase_subset _ _)) hKc) hl
      (fun h' => notMem_erase l U (hK h')) hw hwa
    refine ⟨g, ?_, fun hgR => ?_, hgw⟩
    · rw [h.next_eq_next_of_forall hR'I hgn hGood hu hl]
      exact mem_next.mpr ⟨hg, w.1, hwa, by rw [hgw]; exact hw⟩
    · rw [hR', ← hsame l hl] at hgR
      obtain ⟨-, a, ha, hag⟩ := mem_next.mp hgR
      have h5 := (h.isMatching l).2 hag hw hgw
      exact hzR (ha z hz (hzx.trans (hwx.symm.trans (congrArg Prod.fst h5).symm)))
  obtain ⟨g, hg1, hg2, hgx⟩ := hlast k hk x hx rfl
  obtain ⟨g', hg1', hg2', hgy⟩ := hlast k' hk' y hy hyx
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := U.erase u) (n := #R')
    (by rw [card_erase_of_mem hu]; omega)
  have hKU := hK.trans (erase_subset _ _)
  obtain ⟨h5, h6, -⟩ := h.subset_next (hGood K hKU hKc) hR'I hKU hKc.symm hu
    fun h' => notMem_erase u U (hK h')
  have h7 : #(next I e (M u) R' \ R') ≤ 1 := by
    rw [card_sdiff_of_subset h5]
    omega
  have h8 : g = g' := card_le_one.mp h7 g (mem_sdiff.mpr ⟨hg1, hg2⟩) g' (mem_sdiff.mpr ⟨hg1', hg2'⟩)
  have h9 : y = x := Prod.ext hyx (hgy.symm.trans (h8 ▸ hgx))
  exact h9 ▸ hy

/-- **The unused colors have the same matching**, and all its second components are second
components of the edges `e i`, `i ∈ I`, and `x₀`. -/
theorem eq_and_snd (h : IsDoubled M n I U e g₀ x₀) {k : ι} (hk : k ∈ U) :
    (∀ k' ∈ U, M k = M k') ∧ ∀ x ∈ M k, x.2 = x₀.2 ∨ ∃ i ∈ I, (e i).2 = x.2 := by
  classical
  obtain ⟨R, hRI, hgR, hC, hN⟩ := h.exists_common
  obtain ⟨R', hRI', hgR', hC', hN'⟩ := h.swap.exists_common
  have hg := h.mem_I
  have hupd : ∀ {i}, i ≠ g₀ → Function.update e g₀ x₀ i = e i := fun hi =>
    Function.update_of_ne hi _ _
  let Z := insert g₀ (R ∪ R')
  have hZI : Z ⊆ I := insert_subset hg (union_subset hRI hRI')
  let W := {x ∈ M k | x.1 = x₀.1 ∨ ∃ i ∈ Z, (e i).1 = x.1}
  -- Every edge in `W` belongs to one of the two processes.
  have hact : ∀ x ∈ W, Active I e R x.1 ∨ Active I (Function.update e g₀ x₀) R' x.1 := by
    intro x hx
    rcases (mem_filter.mp hx).2 with hx | ⟨i, hi, hix⟩
    · exact Or.inl fun j hj hjx => absurd (hjx.trans hx) (h.fst_ne j hj)
    have hiI := hZI hi
    by_cases hiR : i ∈ R
    · exact Or.inl fun j hj hjx => h.isRainbow.fst_injOn hj hiI (hjx.trans hix.symm) ▸ hiR
    refine Or.inr fun j hj hjx => ?_
    by_cases hjg : j = g₀
    · rw [hjg, Function.update_self] at hjx
      exact absurd (hix.trans hjx.symm) (h.fst_ne i hiI)
    · rw [hupd hjg] at hjx
      obtain rfl : j = i := h.isRainbow.fst_injOn hj hiI (hjx.trans hix.symm)
      simpa [Z, hjg, hiR] using hi
  have hWcommon : ∀ x ∈ W, ∀ k' ∈ U, x ∈ M k' := fun x hx k' hk' => by
    have hxM := (mem_filter.mp hx).1
    exact (hact x hx).elim (hC k hk k' hk' x hxM) (hC' k hk k' hk' x hxM)
  have hWsnd : ∀ x ∈ W, x.2 = x₀.2 ∨ ∃ i ∈ Z, (e i).2 = x.2 := fun x hx => by
    have hxM := (mem_filter.mp hx).1
    rcases hact x hx with ha | ha
    · obtain ⟨g, hg, hgx⟩ := hN k hk x hxM ha
      exact Or.inr ⟨g, insert_subset_insert _ subset_union_left hg, hgx⟩
    · obtain ⟨g, hg, hgx⟩ := hN' k hk x hxM ha
      by_cases hgg : g = g₀
      · rw [hgg, Function.update_self] at hgx
        exact Or.inl hgx.symm
      · rw [hupd hgg] at hgx
        exact Or.inr ⟨g, insert_subset_insert _ subset_union_right hg, hgx⟩
  have hWM : W ⊆ M k := filter_subset _ _
  have hWm : IsBipartiteMatching W := ⟨(h.isMatching k).1.mono (coe_subset.mpr hWM),
    (h.isMatching k).2.mono (coe_subset.mpr hWM)⟩
  -- The number of edges in `W`.
  have hWc : #W = #Z + 1 := by
    have h1 : W.image Prod.fst = insert x₀.1 (Z.image fun i => (e i).1) := by
      ext a
      simp only [mem_image, mem_insert]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (mem_filter.mp hx).2
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · obtain ⟨x, hx, hxa⟩ := h.exists_mem_fst₀ hk
          exact ⟨x, mem_filter.mpr ⟨hx, Or.inl hxa⟩, hxa⟩
        · obtain ⟨x, hx, hxa⟩ := h.exists_mem_fst hk (hZI hi)
          exact ⟨x, mem_filter.mpr ⟨hx, Or.inr ⟨i, hi, hxa.symm⟩⟩, hxa⟩
    rw [← card_image_of_injOn hWm.1, h1, card_insert_of_notMem, card_image_of_injOn]
    · exact h.isRainbow.fst_injOn.mono (coe_subset.mpr hZI)
    · intro h'
      obtain ⟨i, hi, hix⟩ := mem_image.mp h'
      exact h.fst_ne i (hZI hi) hix
  have h1 := h.card_I
  have h2 := h.card_U
  have hZ : Z = I := by
    by_contra hne
    have h3 : #Z < #I := card_lt_card (hZI.ssubset_of_ne hne)
    have : Nonempty (A × B) := ⟨x₀⟩
    obtain ⟨J, hJU, f, hf, hJ, hfW⟩ := exists_isRainbowMatching_of_subset (M := M) (U := U) hWm
      (fun u hu x hx => hWcommon x hx u hu) (by omega)
    have h4 : ∀ i ∈ I \ Z, ∀ j ∈ J, (e i).1 ≠ (f j).1 := fun i hi j hj hij => by
      obtain ⟨hiI, hiZ⟩ := mem_sdiff.mp hi
      rcases (mem_filter.mp (hfW j hj)).2 with hx | ⟨l, hl, hlx⟩
      · exact h.fst_ne i hiI (hij.trans hx)
      · exact hiZ (h.isRainbow.fst_injOn hiI (hZI hl) (hij.trans hlx.symm) ▸ hl)
    have h5 : ∀ i ∈ I \ Z, ∀ j ∈ J, (e i).2 ≠ (f j).2 := fun i hi j hj hij => by
      obtain ⟨hiI, hiZ⟩ := mem_sdiff.mp hi
      rcases hWsnd _ (hfW j hj) with hx | ⟨l, hl, hlx⟩
      · exact h.snd_ne i hiI (hij.trans hx)
      · exact hiZ (h.isRainbow.snd_injOn hiI (hZI hl) (hij.trans hlx.symm) ▸ hl)
    obtain ⟨g, hg1, hg2⟩ := exists_isRainbowMatching_union (h.isRainbow.mono sdiff_subset) hf
      (h.disj.mono sdiff_subset hJU) h4 h5
    refine h.card_ne _ _ hg1 ?_
    have := card_sdiff_add_card_eq_card hZI
    omega
  have hWe : W = M k := eq_of_subset_of_card_le hWM (by rw [h.card_eq, hWc, hZ, h1])
  refine ⟨fun k' hk' => ?_, fun x hx => hZ ▸ hWsnd x (hWe ▸ hx)⟩
  refine eq_of_subset_of_card_le (fun x hx => hWcommon x (hWe ▸ hx) k' hk') ?_
  rw [h.card_eq, h.card_eq]

end IsDoubled

end RainbowMatching

open RainbowMatching

/-- Auxiliary statement for `exists_cycle_of_not_exists_rainbowMatching`: the family consists of
two matchings, `n - 1` times each. -/
theorem RainbowMatching.exists_two_matchings [Fintype ι] {M : ι → Finset (A × B)} {n : ℕ}
    (hn : 2 ≤ n) (hι : Fintype.card ι = 2 * n - 2) (hM : ∀ i, IsBipartiteMatching (M i))
    (hc : ∀ i, #(M i) = n) (hno : ¬ ∃ I e, IsRainbowMatching M I e ∧ #I = n) :
    ∃ I : Finset ι, #I + 1 = n ∧ ∃ E N : Finset (A × B), (∀ i ∈ I, M i = E) ∧ (∀ i ∉ I, M i = N) ∧
      (∀ x ∈ E, ∃ y ∈ N, y.1 = x.1) ∧ ∀ y ∈ N, ∃ x ∈ E, x.2 = y.2 := by
  classical
  have hno' : ∀ J f, IsRainbowMatching M J f → #J ≠ n := fun J f h1 h2 => hno ⟨J, f, h1, h2⟩
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- Add a copy of `M i₀` to the family.
  let M' : Option ι → Finset (A × B) := fun o => M (o.getD i₀)
  obtain ⟨I', e', he', hI'⟩ := exists_rainbowMatching_of_card (M := M') (n := n)
    (fun o => hM _) (by omega) (fun o => (hc _).ge) (by rw [Fintype.card_option]; omega)
  have hsome : ∀ o ∈ I', ∀ o' ∈ I', o.getD i₀ = o'.getD i₀ → o ≠ o' →
      (o = none ∧ o' = some i₀) ∨ (o = some i₀ ∧ o' = none) := by
    rintro (_ | i) - (_ | j) - h1 h2 <;> simp_all
  have hboth : none ∈ I' ∧ some i₀ ∈ I' := by
    by_contra hcon
    have hinj : Set.InjOn (fun o : Option ι => o.getD i₀) I' := fun o ho o' ho' h1 => by
      by_contra h2
      rcases hsome o ho o' ho' h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcon ⟨ho, ho'⟩
      · exact hcon ⟨ho', ho⟩
    have h1 : ∀ i ∈ I'.image (fun o => o.getD i₀), ∃ o ∈ I', o.getD i₀ = i := fun i hi =>
      mem_image.mp hi
    choose! s hs hsi using h1
    refine hno' (I'.image fun o => o.getD i₀) (fun i => e' (s i)) ⟨fun i hi => ?_,
      fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩ (by rw [card_image_of_injOn hinj, hI'])
    · have h2 := he'.mem _ (hs i hi)
      simp only [M', hsi i hi] at h2
      exact h2
    · rw [← hsi i hi, ← hsi j hj, he'.fst_injOn (hs i hi) (hs j hj) hij]
    · rw [← hsi i hi, ← hsi j hj, he'.snd_injOn (hs i hi) (hs j hj) hij]
  let I : Finset ι := {i | some i ∈ I'}
  have hI : ∀ {i}, i ∈ I ↔ some i ∈ I' := by simp [I]
  have hIc : #I + 1 = n := by
    have h1 : I.map Function.Embedding.some = I'.erase none := by
      ext (_ | i) <;> simp [hI]
    have h2 := congrArg card h1
    rw [card_map, card_erase_of_mem hboth.1, hI'] at h2
    omega
  have hUc : #Iᶜ + 1 = n := by
    rw [card_compl, hι]
    omega
  have hne : ∀ i : ι, some i ≠ none := fun i => Option.some_ne_none i
  have h : IsDoubled M n I Iᶜ (fun i => e' (some i)) i₀ (e' none) :=
    ⟨hM, hc, hno', ⟨fun i hi => he'.mem _ (hI.mp hi),
      fun i hi j hj hij => Option.some_injective _ (he'.fst_injOn (hI.mp hi) (hI.mp hj) hij),
      fun i hi j hj hij => Option.some_injective _ (he'.snd_injOn (hI.mp hi) (hI.mp hj) hij)⟩,
      disjoint_compl_right, hIc, hUc, hI.mpr hboth.2, he'.mem _ hboth.1,
      fun i hi hij => hne i (he'.fst_injOn (hI.mp hi) hboth.1 hij),
      fun i hi hij => hne i (he'.snd_injOn (hI.mp hi) hboth.1 hij)⟩
  obtain ⟨u, hu⟩ : (Iᶜ).Nonempty := card_pos.mp (by omega)
  obtain ⟨hN, hNsnd⟩ := h.eq_and_snd hu
  -- The same argument with an edge of `M u` that is left out.
  obtain ⟨y₀, hy₀⟩ : (M u).Nonempty := card_pos.mp (by rw [hc]; omega)
  have hsub : (M u).erase y₀ ⊆ M u := erase_subset _ _
  have hem : IsBipartiteMatching ((M u).erase y₀) :=
    ⟨(hM u).1.mono (coe_subset.mpr hsub), (hM u).2.mono (coe_subset.mpr hsub)⟩
  have hcc : #((M u).erase y₀) = #Iᶜ := by
    rw [card_erase_of_mem hy₀, hc]
    omega
  have : Nonempty (A × B) := ⟨y₀⟩
  obtain ⟨J, hJU, f, hf, hJ, hfW⟩ := exists_isRainbowMatching_of_subset (M := M) (U := Iᶜ) hem
    (fun v hv => hN v hv ▸ hsub) hcc.le
  obtain rfl : J = Iᶜ := eq_of_subset_of_card_le hJU (by rw [hJ, hcc])
  have h' : IsDoubled M n Iᶜ I f u y₀ :=
    ⟨hM, hc, hno', hf, disjoint_compl_left, hUc, hIc, hu, hy₀,
      fun i hi hij => notMem_erase y₀ (M u) <| by
        have h1 := (hM u).1 (hsub (hfW i hi)) hy₀ hij
        exact h1 ▸ hfW i hi,
      fun i hi hij => notMem_erase y₀ (M u) <| by
        have h1 := (hM u).2 (hsub (hfW i hi)) hy₀ hij
        exact h1 ▸ hfW i hi⟩
  have hi₀ : i₀ ∈ I := h.mem_I
  have hE : ∀ i ∈ I, M i = M i₀ := fun i hi => (h'.eq_and_snd hi).1 i₀ hi₀
  have hmem : ∀ i ∈ I, e' (some i) ∈ M i₀ := fun i hi => hE i hi ▸ h.isRainbow.mem i hi
  refine ⟨I, hIc, M i₀, M u, hE, fun i hi => (hN i (mem_compl.mpr hi)).symm, fun x hx => ?_,
    fun y hy => ?_⟩
  · -- All edges of `M i₀` occur in the doubled rainbow matching.
    have h1 : insert (e' none) (I.image fun i => e' (some i)) = M i₀ := by
      refine eq_of_subset_of_card_le (insert_subset h.mem_M ?_) ?_
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact hmem i hi
      · rw [card_insert_of_notMem, h.isRainbow.isBipartiteMatching_image.2, hc, hIc]
        intro hx
        obtain ⟨i, hi, hix⟩ := mem_image.mp hx
        exact h.fst_ne i hi (congrArg Prod.fst hix)
    rw [← h1] at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h.exists_mem_fst₀ hu
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact h.exists_mem_fst hu hi
  · rcases hNsnd y hy with hy | ⟨i, hi, hiy⟩
    · exact ⟨_, h.mem_M, hy.symm⟩
    · exact ⟨_, hmem i hi, hiy⟩

/-- **Uniqueness of the extreme case in Drisko's theorem**, Theorem 1.4 of R. Aharoni, D. Kotlar and
R. Ziv, *Uniqueness of the extreme cases in theorems of Drisko and Erdős–Ginzburg–Ziv* (2015),
arXiv:1511.05775. Let `n ≥ 2` and let `M i` be `2n - 2` matchings of size `n` in a bipartite graph
without a rainbow matching of size `n`. Then there is a cycle of length `2n` with the vertices
`a 0, b 0, a 1, b 1, …`, indexed by `ℤ/n`, such that `n - 1` of the matchings consist of the edges
`(a j, b j)` and the other `n - 1` ones consist of the edges `(a j, b (j + 1))`. -/
theorem exists_cycle_of_not_exists_rainbowMatching [Fintype ι] {M : ι → Finset (A × B)} {n : ℕ}
    (hn : 2 ≤ n) (hι : Fintype.card ι = 2 * n - 2) (hM : ∀ i, IsBipartiteMatching (M i))
    (hc : ∀ i, #(M i) = n) (hno : ¬ ∃ I e, IsRainbowMatching M I e ∧ #I = n) :
    ∃ (I : Finset ι) (a : ZMod n → A) (b : ZMod n → B), #I = n - 1 ∧
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i ∈ I, ∀ x, x ∈ M i ↔ ∃ j, x = (a j, b j)) ∧
      ∀ i ∉ I, ∀ x, x ∈ M i ↔ ∃ j, x = (a j, b (j + 1)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨I, hI, E, N, hE, hN, hEN, hNE⟩ := exists_two_matchings hn hι hM hc hno
  have hUc : #Iᶜ + 1 = n := by
    rw [card_compl, hι]
    omega
  obtain ⟨i₁, hi₁⟩ : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨i₂, hi₂⟩ : (Iᶜ).Nonempty := card_pos.mp (by omega)
  have hEm : IsBipartiteMatching E := hE i₁ hi₁ ▸ hM i₁
  have hNm : IsBipartiteMatching N := hN i₂ (mem_compl.mp hi₂) ▸ hM i₂
  have hEc : #E = n := hE i₁ hi₁ ▸ hc i₁
  have hNc : #N = n := hN i₂ (mem_compl.mp hi₂) ▸ hc i₂
  choose! q hqN hq using hEN
  choose! p hpE hp using hNE
  -- Two steps on the union of the two matchings.
  let φ : E → E := fun x => ⟨p (q x), hpE _ (hqN x x.2)⟩
  have hφ2 : ∀ x : E, (φ x : A × B).2 = (q x).2 := fun x => hp _ (hqN x x.2)
  have hq' : ∀ x : E, q x = ((x : A × B).1, (φ x : A × B).2) := fun x =>
    Prod.ext (hq x x.2) (hφ2 x).symm
  have hφ : Function.Injective φ := fun x y hxy => by
    have h1 : (q x).2 = (q y).2 := by rw [← hφ2, ← hφ2, hxy]
    have h2 := hNm.2 (hqN x x.2) (hqN y y.2) h1
    exact Subtype.ext (hEm.1 x.2 y.2 (by rw [← hq x x.2, ← hq y y.2, h2]))
  let σ : Equiv.Perm E := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ)
  have hσ : ∀ x, σ x = φ x := fun _ => rfl
  obtain ⟨z, hz⟩ : E.Nonempty := card_pos.mp (by omega)
  have : Nonempty (A × B) := ⟨z⟩
  -- A proper invariant set of edges gives a rainbow matching of size `n`.
  have hinv : ∀ S : Finset E, S.Nonempty → (∀ x ∈ S, φ x ∈ S) → S = univ := by
    intro S hS hSφ
    by_contra hne
    have hS1 : #S < n := by
      have := card_lt_card (ssubset_univ_iff.mpr hne)
      rwa [card_univ, Fintype.card_coe, hEc] at this
    have hS0 := card_pos.mpr hS
    have hinjq : Set.InjOn (fun x : E => q x) S := fun x _ y _ hxy =>
      hφ (Subtype.ext (by simp only [φ]; exact congrArg p hxy))
    have hWN : S.image (fun x : E => q x) ⊆ N := fun y hy => by
      obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      exact hqN x x.2
    have hVE : Sᶜ.map (Function.Embedding.subtype _) ⊆ E := fun y hy => by
      obtain ⟨x, -, rfl⟩ := mem_map.mp hy
      exact x.2
    have hVc : #(Sᶜ.map (Function.Embedding.subtype _)) = n - #S := by
      rw [card_map, card_compl, Fintype.card_coe, hEc]
    obtain ⟨J, hJ, f, hf, hJc, hfW⟩ := exists_isRainbowMatching_of_subset (M := M) (U := Iᶜ)
      (W := S.image fun x : E => q x)
      ⟨hNm.1.mono (coe_subset.mpr hWN), hNm.2.mono (coe_subset.mpr hWN)⟩
      (fun u hu => hN u (mem_compl.mp hu) ▸ hWN) (by rw [card_image_of_injOn hinjq]; omega)
    obtain ⟨J', hJ', f', hf', hJc', hfV⟩ := exists_isRainbowMatching_of_subset (M := M) (U := I)
      (W := Sᶜ.map (Function.Embedding.subtype _))
      ⟨hEm.1.mono (coe_subset.mpr hVE), hEm.2.mono (coe_subset.mpr hVE)⟩
      (fun u hu => hE u hu ▸ hVE) (by rw [hVc]; omega)
    have h4 : ∀ i ∈ J', ∀ j ∈ J, (f' i).1 ≠ (f j).1 := fun i hi j hj hij => by
      obtain ⟨x, hx, hxi⟩ := mem_map.mp (hfV i hi)
      obtain ⟨y, hy, hyj⟩ := mem_image.mp (hfW j hj)
      rw [← hxi, ← hyj, hq y y.2] at hij
      exact mem_compl.mp hx (Subtype.ext (hEm.1 x.2 y.2 hij) ▸ hy)
    have h5 : ∀ i ∈ J', ∀ j ∈ J, (f' i).2 ≠ (f j).2 := fun i hi j hj hij => by
      obtain ⟨x, hx, hxi⟩ := mem_map.mp (hfV i hi)
      obtain ⟨y, hy, hyj⟩ := mem_image.mp (hfW j hj)
      rw [← hxi, ← hyj, ← hφ2 y] at hij
      exact mem_compl.mp hx (Subtype.ext (hEm.2 x.2 (φ y).2 hij) ▸ hSφ y hy)
    obtain ⟨g, hg1, hg2⟩ := exists_isRainbowMatching_union hf' hf
      (disjoint_compl_right.mono hJ' hJ) h4 h5
    refine hno ⟨_, g, hg1, ?_⟩
    rw [hg2, hJc, hJc', hVc, card_image_of_injOn hinjq]
    omega
  have hcyc : σ.IsCycleOn (univ : Finset E) := by
    refine ⟨by simpa using σ.bijective, fun x _ y _ => ?_⟩
    have h1 := hinv {w | σ.SameCycle x w} ⟨x, mem_filter.mpr ⟨mem_univ _, .refl _ _⟩⟩ fun w hw =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.apply_right⟩
    exact (mem_filter.mp (h1 ▸ mem_univ y)).2
  have hcard : #(univ : Finset E) = n := by rw [card_univ, Fintype.card_coe, hEc]
  -- The parametrization of the cycle.
  let c : ZMod n → E := fun j => (σ ^ j.val) ⟨z, hz⟩
  have hpow : ∀ k l : ℕ, (σ ^ k) ⟨z, hz⟩ = (σ ^ l) ⟨z, hz⟩ ↔ (k : ZMod n) = l := fun k l => by
    rw [hcyc.pow_apply_eq_pow_apply (mem_univ _), hcard, ZMod.natCast_eq_natCast_iff]
  have hc1 : ∀ j, c (j + 1) = φ (c j) := fun j => by
    rw [← hσ, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact (hpow _ _).mpr (by simp)
  have hcinj : Function.Injective c := fun j k hjk => by simpa using (hpow _ _).mp hjk
  have hcsurj : Function.Surjective c := ((Fintype.bijective_iff_injective_and_card c).mpr
    ⟨hcinj, by rw [ZMod.card, Fintype.card_coe, hEc]⟩).2
  refine ⟨I, fun j => (c j : A × B).1, fun j => (c j : A × B).2, by omega,
    fun j k hjk => hcinj (Subtype.ext (hEm.1 (c j).2 (c k).2 hjk)),
    fun j k hjk => hcinj (Subtype.ext (hEm.2 (c j).2 (c k).2 hjk)), fun i hi x => ?_,
    fun i hi x => ?_⟩
  · rw [hE i hi]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hcsurj ⟨x, hx⟩
      exact ⟨j, by simp only [hj]⟩
    · rintro ⟨j, rfl⟩
      exact (c j).2
  · have h1 : ∀ j, ((c j : A × B).1, (c (j + 1) : A × B).2) = q (c j) := fun j => by
      rw [hc1, hq']
    simp only [h1]
    rw [hN i hi]
    constructor
    · intro hx
      have h2 : (univ : Finset E).image (fun x : E => q x) = N := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · obtain ⟨x, -, rfl⟩ := mem_image.mp hy
          exact hqN x x.2
        · rw [card_image_of_injective _ fun x y hxy => hφ (Subtype.ext (congrArg p hxy)), hcard,
            hNc]
      obtain ⟨w, -, rfl⟩ := mem_image.mp (h2 ▸ hx)
      obtain ⟨j, rfl⟩ := hcsurj w
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact hqN _ (c j).2

/-- **The extreme case in Drisko's theorem for matchings**, Example 1.3 of R. Aharoni, D. Kotlar and
R. Ziv (2015), arXiv:1511.05775. If at most `n - 1` matchings consist of the edges `(a j, b j)`,
`j ∈ ℤ/n`, of a cycle of length `2n` and at most `n - 1` ones of the other edges
`(a j, b (j + 1))`, then there is no rainbow matching of size `n`. -/
theorem not_exists_rainbowMatching_of_cycle [Fintype ι] [DecidableEq ι] {M : ι → Finset (A × B)}
    {n : ℕ} [NeZero n] {I : Finset ι} (hI : #I < n) (hI' : #Iᶜ < n) {a : ZMod n → A}
    {b : ZMod n → B} (hM : ∀ i ∈ I, ∀ x ∈ M i, ∃ j, x = (a j, b j))
    (hM' : ∀ i ∉ I, ∀ x ∈ M i, ∃ j, x = (a j, b (j + 1))) :
    ¬ ∃ J e, IsRainbowMatching M J e ∧ #J = n := by
  rintro ⟨J, e, he, hJ⟩
  have h1 : ∀ i ∈ J, ∃ j, e i = (a j, b (j + if i ∈ I then 0 else 1)) := fun i hi => by
    by_cases h : i ∈ I
    · simpa [h] using hM i h _ (he.mem i hi)
    · simpa [h] using hM' i h _ (he.mem i hi)
  choose! j hj using h1
  -- Both components give a bijection onto `ℤ/n`.
  have hsum : ∀ t : ι → ZMod n, Set.InjOn t J → ∑ i ∈ J, t i = ∑ x : ZMod n, x := fun t ht => by
    rw [← sum_image (f := fun x => x) ht, eq_univ_of_card (J.image t)]
    rw [card_image_of_injOn ht, hJ, ZMod.card]
  have h2 := hsum j fun i hi k hk hik => he.fst_injOn hi hk <| by
    simp only
    rw [hj i hi, hj k hk, hik]
  have h3 := hsum (fun i => j i + if i ∈ I then 0 else 1) fun i hi k hk hik =>
    he.snd_injOn hi hk <| by
      simp only at hik ⊢
      rw [hj i hi, hj k hk]
      simp only [hik]
  rw [sum_add_distrib, h2, add_eq_left] at h3
  have h4 : ((#(J \ I) : ℕ) : ZMod n) = 0 := by
    rw [← h3, card_eq_sum_ones, Nat.cast_sum, sdiff_eq_filter, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ I <;> simp [h]
  have h5 : #(J \ I) ≤ #Iᶜ := card_le_card fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have h6 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h4) (by omega)
  have h7 := card_le_card (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h6))
  omega

/-- **The extreme case in the theorem of Erdős, Ginzburg and Ziv**, Theorem 5.1 of R. Aharoni,
D. Kotlar and R. Ziv (2015), arXiv:1511.05775, with earlier proofs by several authors. A family of
`2n - 2` elements of `ℤ/n`, `n ≥ 2`, has no `n` members of sum zero if and only if `n - 1` members
are equal to an element `x`, the other `n - 1` ones are equal to an element `y`, and `y - x` is a
unit. -/
theorem forall_sum_ne_zero_iff [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (hι : Fintype.card ι = 2 * n - 2) (a : ι → ZMod n) :
    (∀ J : Finset ι, #J = n → ∑ i ∈ J, a i ≠ 0) ↔
      ∃ (I : Finset ι) (x y : ZMod n), #I = n - 1 ∧ (∀ i ∈ I, a i = x) ∧ (∀ i ∉ I, a i = y) ∧
        IsUnit (y - x) := by
  classical
  have : NeZero n := ⟨by omega⟩
  -- The sum of `n` members that take at most two values.
  have hsum : ∀ (I J : Finset ι) (x y : ZMod n), (∀ i ∈ I, a i = x) → (∀ i ∉ I, a i = y) →
      #J = n → ∑ i ∈ J, a i = #(J \ I) * (y - x) := by
    intro I J x y hx hy hJ
    have h1 : ∀ i ∈ J, a i = x + if i ∉ I then y - x else 0 := fun i _ => by
      by_cases h : i ∈ I
      · simp [h, hx i h]
      · simp [h, hy i h]
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, hJ, ← sum_filter, ← sdiff_eq_filter,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
  constructor
  · intro h
    let M : ι → Finset (ZMod n × ZMod n) := fun i => univ.image fun t => (t, t + a i)
    have hMi : ∀ i x, x ∈ M i ↔ x.2 = x.1 + a i := fun i x => by
      constructor
      · intro hx
        obtain ⟨t, -, rfl⟩ := mem_image.mp hx
        rfl
      · intro hx
        exact mem_image.mpr ⟨x.1, mem_univ _, Prod.ext rfl hx.symm⟩
    have hno : ¬ ∃ J e, IsRainbowMatching M J e ∧ #J = n := by
      rintro ⟨J, e, he, hJ⟩
      have h1 : ∀ t : ι → ZMod n, Set.InjOn t J → ∑ i ∈ J, t i = ∑ x : ZMod n, x := fun t ht => by
        rw [← sum_image (f := fun x => x) ht, eq_univ_of_card (J.image t)]
        rw [card_image_of_injOn ht, hJ, ZMod.card]
      have h2 := h1 _ he.snd_injOn
      rw [sum_congr rfl fun i hi => (hMi i _).mp (he.mem i hi), sum_add_distrib,
        h1 _ he.fst_injOn, add_eq_left] at h2
      exact h J hJ h2
    obtain ⟨I, hI, E, N, hE, hN, -, -⟩ := exists_two_matchings hn hι (fun i =>
      ⟨fun x hx y hy hxy => Prod.ext hxy (by rw [(hMi i x).mp hx, (hMi i y).mp hy, hxy]),
        fun x hx y hy hxy => Prod.ext
          (add_right_cancel (((hMi i x).mp hx).symm.trans (hxy.trans ((hMi i y).mp hy)))) hxy⟩)
      (fun i => by
        rw [card_image_of_injective _ fun s t hst => congrArg Prod.fst hst, card_univ, ZMod.card])
      hno
    have hIc : #Iᶜ + 1 = n := by
      rw [card_compl, hι]
      omega
    obtain ⟨i₁, hi₁⟩ : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨i₂, hi₂⟩ : (Iᶜ).Nonempty := card_pos.mp (by omega)
    have hval : ∀ i j, M i = M j → a i = a j := fun i j hij => by
      have h1 := (hMi j (0, 0 + a i)).mp (hij ▸ (hMi i (0, 0 + a i)).mpr rfl)
      simpa using h1
    have hx : ∀ i ∈ I, a i = a i₁ := fun i hi => hval _ _ ((hE i hi).trans (hE i₁ hi₁).symm)
    have hy : ∀ i ∉ I, a i = a i₂ := fun i hi =>
      hval _ _ ((hN i hi).trans (hN i₂ (mem_compl.mp hi₂)).symm)
    refine ⟨I, a i₁, a i₂, by omega, hx, hy, ?_⟩
    have hinj : Function.Injective fun m : ZMod n => m * (a i₂ - a i₁) := by
      refine (injective_iff_map_eq_zero (AddMonoidHom.mulRight (a i₂ - a i₁))).mpr fun m hm => ?_
      by_contra hm0
      have h1 : 0 < m.val := Nat.pos_of_ne_zero fun h' => hm0 ((ZMod.val_eq_zero m).mp h')
      have h2 := ZMod.val_lt m
      obtain ⟨J₁, hJ₁, hJ₁c⟩ := exists_subset_card_eq (s := Iᶜ) (n := m.val) (by omega)
      obtain ⟨J₂, hJ₂, hJ₂c⟩ := exists_subset_card_eq (s := I) (n := n - m.val) (by omega)
      have h3 : Disjoint J₁ J₂ := disjoint_compl_left.mono hJ₁ hJ₂
      have h4 : (J₁ ∪ J₂) \ I = J₁ := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hJ₂, union_empty]
        exact sdiff_eq_self_of_disjoint (disjoint_compl_left.mono_left hJ₁)
      refine h (J₁ ∪ J₂) (by rw [card_union_of_disjoint h3]; omega) ?_
      rw [hsum I _ _ _ hx hy (by rw [card_union_of_disjoint h3]; omega), h4, hJ₁c, ZMod.natCast_val,
        ZMod.cast_id]
      exact hm
    obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.mp hinj) 1
    exact IsUnit.of_mul_eq_one_right m hm
  · rintro ⟨I, x, y, hI, hx, hy, hu⟩ J hJ h0
    rw [hsum I J x y hx hy hJ, hu.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at h0
    have h1 : #(J \ I) ≤ #Iᶜ := card_le_card fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
    rw [card_compl, hι] at h1
    have h2 := card_le_card (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h0 (by omega))))
    omega

end TopComb
