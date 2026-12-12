module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.List.Rotate
public import TopComb.GroupTheory.FreeAbelianDeficiency
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# 3-presentations and normal forms

Definition 3.1 and Lemma 3.2 of arXiv:2109.11952 (F. Frick, M. Superdock).

A *3-presentation* of a group `G` is a presentation `⟨S | R⟩ ≅ G` whose relators are words
`g^a h^b i^c` of at most three syllables (`Word3`), together with a fixed isomorphism
`φ : ⟨S | R⟩ ≅ G` (`ThreePres`). A word is in *normal form* if its generators are distinct and its
exponents nonzero. Lemma 3.2: every word of at most three syllables is conjugate in the free group
to a word in normal form, which is unique up to cyclic rotation of its syllables (`lemma_3_2`).

The generators of the normal form of `r` are the generators whose exponent sum in `r` is nonzero
(`Word3.supp`, `gens_eq_supp_of_isConj`). The uniqueness of the cyclic order of three syllables is
detected in the free nilpotent group of class two (`TopComb.Heis`).
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb

/-- A word `g₁^{a₁} ⋯ g_k^{a_k}` of at most three syllables, given by its list of syllables
`(gᵢ, aᵢ)`. -/
structure Word3 (α : Type*) where
  /-- The syllables `(g, a)` of the word, read from left to right. -/
  syl : List (α × ℤ)
  len_le : syl.length ≤ 3
deriving DecidableEq

variable {α : Type*}

/-- The product `∏ gᵢ^{aᵢ}` of a list of syllables in the free group. -/
def sylProd (l : List (α × ℤ)) : FreeGroup α :=
  (l.map fun p => FreeGroup.of p.1 ^ p.2).prod

@[simp] theorem sylProd_nil : sylProd ([] : List (α × ℤ)) = 1 := rfl

@[simp] theorem sylProd_cons (p : α × ℤ) (l : List (α × ℤ)) :
    sylProd (p :: l) = FreeGroup.of p.1 ^ p.2 * sylProd l := by
  simp [sylProd]

namespace Word3

/-- The element of the free group represented by a word. -/
def toFreeGroup (w : Word3 α) : FreeGroup α := sylProd w.syl

/-- Definition 3.1: a word is in normal form if its generators are distinct and its exponents are
nonzero. -/
def IsNormal (w : Word3 α) : Prop :=
  (w.syl.map Prod.fst).Nodup ∧ ∀ p ∈ w.syl, p.2 ≠ 0

/-- The generators occurring in a word. -/
def gens [DecidableEq α] (w : Word3 α) : Finset α :=
  (w.syl.map Prod.fst).toFinset

/-- The exponent sum of the generator `x` in the word `w`. -/
def expSum [DecidableEq α] (w : Word3 α) (x : α) : ℤ :=
  ((w.syl.filter fun p => p.1 = x).map Prod.snd).sum

/-- The generators with nonzero exponent sum; by `gens_eq_supp_of_isConj` these are the
generators of the normal form (Lemma 3.2), so this is the generator set used for the dimension of
a relation (Definition 3.6) and for `R[S']` (Definition 3.11). -/
def supp [DecidableEq α] (w : Word3 α) : Finset α :=
  w.gens.filter fun x => w.expSum x ≠ 0

end Word3

/-- Definition 3.1 of arXiv:2109.11952: a 3-presentation `φ : ⟨S | R⟩ ≅ G`, with finite generator
type `S`, a finite set `R` of words of at most three syllables, and a fixed isomorphism `φ`. -/
structure ThreePres (G : Type*) [Group G] where
  /-- The generators. -/
  S : Type
  [fintype : Fintype S]
  [decEq : DecidableEq S]
  /-- The relators. -/
  R : Finset (Word3 S)
  /-- The isomorphism `⟨S | R⟩ ≅ G`. -/
  φ : PresentedGroup (Word3.toFreeGroup '' (R : Set (Word3 S))) ≃* G

attribute [instance] ThreePres.fintype ThreePres.decEq

section Existence

theorem isConj_of_eq {G : Type*} [Monoid G] {a b : G} (h : a = b) : IsConj a b :=
  h ▸ IsConj.refl a

/-- A normal word for a single syllable. -/
theorem exists_isNormal_one (g : α) (a : ℤ) :
    ∃ w : Word3 α, w.IsNormal ∧ w.toFreeGroup = FreeGroup.of g ^ a := by
  by_cases ha : a = 0
  · exact ⟨⟨[], by simp⟩, ⟨by simp, by simp⟩, by simp [Word3.toFreeGroup, ha]⟩
  · exact ⟨⟨[(g, a)], by simp⟩, ⟨by simp, by simp [ha]⟩, by simp [Word3.toFreeGroup]⟩

/-- A normal word for two syllables. -/
theorem exists_isNormal_two (g h : α) (a b : ℤ) :
    ∃ w : Word3 α, w.IsNormal ∧ w.toFreeGroup = FreeGroup.of g ^ a * FreeGroup.of h ^ b := by
  by_cases ha : a = 0
  · simpa [ha] using exists_isNormal_one h b
  by_cases hb : b = 0
  · simpa [hb] using exists_isNormal_one g a
  by_cases hgh : g = h
  · subst hgh
    simpa [← zpow_add] using exists_isNormal_one g (a + b)
  · exact ⟨⟨[(g, a), (h, b)], by simp⟩, ⟨by simp [hgh], by simp [ha, hb]⟩,
      by simp [Word3.toFreeGroup]⟩

/-- Lemma 3.2, existence: every word of at most three syllables is conjugate in the free group to
a word in normal form. -/
theorem exists_isNormal_isConj (r : Word3 α) :
    ∃ w : Word3 α, w.IsNormal ∧ IsConj r.toFreeGroup w.toFreeGroup := by
  obtain ⟨l, hl⟩ := r
  match l, hl with
  | [], _ => exact ⟨⟨[], by simp⟩, ⟨by simp, by simp⟩, IsConj.refl _⟩
  | [(g, a)], _ =>
    obtain ⟨w, hw, hw'⟩ := exists_isNormal_one g a
    exact ⟨w, hw, isConj_of_eq (by rw [hw']; simp [Word3.toFreeGroup])⟩
  | [(g, a), (h, b)], _ =>
    obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g h a b
    exact ⟨w, hw, isConj_of_eq (by rw [hw']; simp [Word3.toFreeGroup])⟩
  | [(g, a), (h, b), (i, c)], _ =>
    have hr : Word3.toFreeGroup ⟨[(g, a), (h, b), (i, c)], by simp⟩ =
        FreeGroup.of g ^ a * FreeGroup.of h ^ b * FreeGroup.of i ^ c := by
      simp [Word3.toFreeGroup, mul_assoc]
    by_cases ha : a = 0
    · obtain ⟨w, hw, hw'⟩ := exists_isNormal_two h i b c
      exact ⟨w, hw, isConj_of_eq (by rw [hw', hr]; simp [ha])⟩
    by_cases hb : b = 0
    · obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g i a c
      exact ⟨w, hw, isConj_of_eq (by rw [hw', hr]; simp [hb])⟩
    by_cases hc : c = 0
    · obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g h a b
      exact ⟨w, hw, isConj_of_eq (by rw [hw', hr]; simp [hc])⟩
    by_cases hgh : g = h
    · subst hgh
      obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g i (a + b) c
      exact ⟨w, hw, isConj_of_eq (by rw [hw', hr, zpow_add])⟩
    by_cases hhi : h = i
    · subst hhi
      obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g h a (b + c)
      exact ⟨w, hw, isConj_of_eq (by rw [hw', hr, zpow_add, mul_assoc])⟩
    by_cases hgi : g = i
    · subst hgi
      -- `g^a h^b g^c` is conjugate to `g^{a+c} h^b`
      obtain ⟨w, hw, hw'⟩ := exists_isNormal_two g h (a + c) b
      refine ⟨w, hw, ?_⟩
      rw [hw', hr, isConj_iff]
      refine ⟨FreeGroup.of g ^ c, ?_⟩
      rw [zpow_add]
      group
    · exact ⟨⟨[(g, a), (h, b), (i, c)], by simp⟩,
        ⟨by simp [hgh, hhi, hgi], by simp [ha, hb, hc]⟩, IsConj.refl _⟩
  | _ :: _ :: _ :: _ :: _, hl => exact absurd hl (by simp)

end Existence

section ExpSum

variable [DecidableEq α]

/-- The abelianization `F(S) → ℤ^S`. -/
def abZ : FreeGroup α →* Multiplicative (α → ℤ) :=
  FreeGroup.lift fun s => Multiplicative.ofAdd (Pi.single s 1)

theorem abZ_sylProd (l : List (α × ℤ)) (x : α) :
    Multiplicative.toAdd (abZ (sylProd l)) x = ((l.filter fun p => p.1 = x).map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sylProd_cons, map_mul, toAdd_mul, Pi.add_apply, ih, List.filter_cons]
    by_cases hp : p.1 = x
    · subst hp; simp [abZ]
    · simp [abZ, hp, Ne.symm hp]

theorem expSum_eq_of_isConj {r w : Word3 α} (h : IsConj r.toFreeGroup w.toFreeGroup) (x : α) :
    r.expSum x = w.expSum x := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have := congrArg (fun y => Multiplicative.toAdd (abZ y) x) hc
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply] at this
  simp only [Word3.expSum, ← abZ_sylProd]
  change _ = Multiplicative.toAdd (abZ w.toFreeGroup) x
  rw [← this]
  simp [Word3.toFreeGroup]

theorem sum_filter_of_nodup {l : List (α × ℤ)} (hnd : (l.map Prod.fst).Nodup) {p : α × ℤ}
    (hp : p ∈ l) : ((l.filter fun q => q.1 = p.1).map Prod.snd).sum = p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · have : (l.filter fun q' => q'.1 = p.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q' hq' hq'p
        exact hnd.1 (List.mem_map.mpr ⟨q', hq', by simpa using hq'p⟩)
      simp [this]
    · have hne : q.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hp)
      simp [hne, ih hnd.2 hp]

/-- In a normal word the exponent sum of the generator of a syllable is its exponent. -/
theorem expSum_of_mem {w : Word3 α} (hw : w.IsNormal) {p : α × ℤ} (hp : p ∈ w.syl) :
    w.expSum p.1 = p.2 :=
  sum_filter_of_nodup hw.1 hp

theorem expSum_eq_zero_of_notMem {w : Word3 α} {x : α} (hx : x ∉ w.syl.map Prod.fst) :
    w.expSum x = 0 := by
  have : (w.syl.filter fun q => q.1 = x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq hqx
    exact hx (List.mem_map.mpr ⟨q, hq, by simpa using hqx⟩)
  simp [Word3.expSum, this]

/-- The syllables of a normal word are determined by its exponent sums. -/
theorem mem_syl_iff {w : Word3 α} (hw : w.IsNormal) (p : α × ℤ) :
    p ∈ w.syl ↔ w.expSum p.1 = p.2 ∧ p.2 ≠ 0 := by
  refine ⟨fun hp => ⟨expSum_of_mem hw hp, hw.2 p hp⟩, fun ⟨h1, h2⟩ => ?_⟩
  by_cases hx : p.1 ∈ w.syl.map Prod.fst
  · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hx
    have := expSum_of_mem hw hq
    rw [hqp, h1] at this
    exact (Prod.ext hqp.symm this : p = q) ▸ hq
  · exact absurd (h1 ▸ expSum_eq_zero_of_notMem hx) h2

/-- The generators of a normal word conjugate to `r` are the generators with nonzero exponent sum
in `r`. -/
theorem gens_eq_supp_of_isConj {r w : Word3 α} (hw : w.IsNormal)
    (h : IsConj r.toFreeGroup w.toFreeGroup) : w.gens = r.supp := by
  ext x
  simp only [Word3.gens, Word3.supp, List.mem_toFinset, Finset.mem_filter, expSum_eq_of_isConj h]
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, by rw [expSum_of_mem hw hp]; exact hw.2 p hp⟩
    by_contra hr
    have h0 := expSum_eq_zero_of_notMem hr
    rw [expSum_eq_of_isConj h, expSum_of_mem hw hp] at h0
    exact hw.2 p hp h0
  · rintro ⟨-, hx⟩
    by_contra hw'
    exact hx (expSum_eq_zero_of_notMem hw')

end ExpSum

section Uniqueness

variable [DecidableEq α]

omit [DecidableEq α] in
theorem heisCocycle_single_single {n : ℕ} (k : Fin n) (s t : ℚ) :
    heisCocycle (Pi.single k s) (Pi.single k t) = 0 := by
  funext q
  have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  simp only [heisCocycle, Pi.zero_apply]
  by_cases h : q.1.1 = k
  · have h2 : q.1.2 ≠ k := fun h2 => hq (h.trans h2.symm)
    simp [h2]
  · simp [h]

omit [DecidableEq α] in
/-- The image of `x^a`, for a basis vector `x = eₖ`, in the free class-two nilpotent group. -/
theorem heis_zpow_single {n : ℕ} (k : Fin n) (a : ℤ) :
    (⟨Pi.single k 1, 0⟩ : Heis n) ^ a = ⟨Pi.single k (a : ℚ), 0⟩ := by
  have hnat : ∀ m : ℕ, (⟨Pi.single k 1, 0⟩ : Heis n) ^ m = ⟨Pi.single k (m : ℚ), 0⟩ := by
    intro m
    induction m with
    | zero => exact Heis.ext (by simp) (by simp)
    | succ m ih =>
      rw [pow_succ, ih]
      refine Heis.ext ?_ ?_
      · rw [Heis.mul_x, ← Pi.single_add]; push_cast; rfl
      · rw [Heis.mul_a, heisCocycle_single_single]; simp
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · simpa using hnat m
  · rw [zpow_neg, zpow_natCast, hnat]
    refine Heis.ext ?_ ?_
    · rw [Heis.inv_x, ← Pi.single_neg]; push_cast; rfl
    · rw [Heis.inv_a, heisCocycle_single_single]; simp

/-- The words `g^a h^b i^c` and `g^a i^c h^b`, with distinct generators and nonzero exponents, are
not conjugate in the free group. -/
theorem not_isConj_swap {g h i : α} (hgh : g ≠ h) (hhi : h ≠ i) (hgi : g ≠ i) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ IsConj (FreeGroup.of g ^ a * FreeGroup.of h ^ b * FreeGroup.of i ^ c)
      (FreeGroup.of g ^ a * FreeGroup.of i ^ c * FreeGroup.of h ^ b) := by
  intro hconj
  -- map `g, h, i` to the basis vectors `e₀, e₁, e₂` of the free nilpotent group `Heis 3`
  let e : α → Heis 3 := fun x =>
    if x = g then ⟨Pi.single 0 1, 0⟩ else if x = h then ⟨Pi.single 1 1, 0⟩
      else if x = i then ⟨Pi.single 2 1, 0⟩ else 1
  let ρ : FreeGroup α →* Heis 3 := FreeGroup.lift e
  have hg : ρ (FreeGroup.of g) = ⟨Pi.single 0 1, 0⟩ := by simp [ρ, e]
  have hh : ρ (FreeGroup.of h) = ⟨Pi.single 1 1, 0⟩ := by simp [ρ, e, Ne.symm hgh]
  have hi : ρ (FreeGroup.of i) = ⟨Pi.single 2 1, 0⟩ := by simp [ρ, e, Ne.symm hgi, Ne.symm hhi]
  obtain ⟨y, hy⟩ := isConj_iff.mp (ρ.map_isConj hconj)
  simp only [map_mul, map_zpow, hg, hh, hi, heis_zpow_single] at hy
  -- compare the central coordinates at the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`
  have h01 := congrFun (congrArg Heis.a hy) ⟨(0, 1), by decide⟩
  have h02 := congrFun (congrArg Heis.a hy) ⟨(0, 2), by decide⟩
  have h12 := congrFun (congrArg Heis.a hy) ⟨(1, 2), by decide⟩
  simp [heisCocycle] at h01 h02 h12
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have key : (a : ℚ) * b * c = 0 := by linear_combination (a : ℚ) * h12 + c * h01 - b * h02
  simp_all

/-- Lemma 3.2, uniqueness: two normal words conjugate in the free group are cyclic rotations of
each other. -/
theorem isRotated_of_isNormal_of_isConj {w w' : Word3 α} (hw : w.IsNormal) (hw' : w'.IsNormal)
    (h : IsConj w.toFreeGroup w'.toFreeGroup) : w'.syl ~r w.syl := by
  have hperm : w'.syl.Perm w.syl := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.of_map _ hw'.1)
      (List.Nodup.of_map _ hw.1) ?_
    ext p
    simp only [List.mem_toFinset, mem_syl_iff hw, mem_syl_iff hw', expSum_eq_of_isConj h]
  obtain ⟨l, hl⟩ := w
  obtain ⟨l', hl'⟩ := w'
  simp only at hperm ⊢
  match l, hl, hw, h, hperm with
  | [], _, _, _, hperm => rw [List.perm_nil.mp hperm]
  | [p], _, _, _, hperm => rw [List.perm_singleton.mp hperm]
  | [p, q], _, _, _, hperm =>
    have := List.mem_permutations.mpr hperm
    simp [List.permutations] at this
    rcases this with rfl | rfl
    · exact List.IsRotated.refl _
    · exact ⟨1, rfl⟩
  | [(g, a), (h₁, b), (i, c)], _, hw, h, hperm =>
    have := List.mem_permutations.mpr hperm
    simp [List.permutations, List.permutationsAux, List.permutationsAux.rec] at this
    have hnd := hw.1
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    have hne : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 :=
      ⟨hw.2 (g, a) (by simp), hw.2 (h₁, b) (by simp), hw.2 (i, c) (by simp)⟩
    have hW : Word3.toFreeGroup ⟨[(g, a), (h₁, b), (i, c)], by simp⟩ =
        FreeGroup.of g ^ a * FreeGroup.of h₁ ^ b * FreeGroup.of i ^ c := by
      simp [Word3.toFreeGroup, mul_assoc]
    -- the odd permutations are rotations of `g^a i^c h^b`, which is not conjugate to `w`
    have hodd : ¬ IsConj (FreeGroup.of g ^ a * FreeGroup.of h₁ ^ b * FreeGroup.of i ^ c)
        (FreeGroup.of g ^ a * FreeGroup.of i ^ c * FreeGroup.of h₁ ^ b) :=
      not_isConj_swap hnd.1.1 hnd.2 hnd.1.2 hne.1 hne.2.1 hne.2.2
    rw [hW] at h
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.IsRotated.refl _
    · refine absurd (h.trans ?_) hodd
      rw [isConj_iff]
      exact ⟨(FreeGroup.of h₁ ^ b)⁻¹, by
        simp only [Word3.toFreeGroup, sylProd_cons, sylProd_nil, mul_one]; group⟩
    · refine absurd (h.trans ?_) hodd
      rw [isConj_iff]
      exact ⟨FreeGroup.of g ^ a, by
        simp only [Word3.toFreeGroup, sylProd_cons, sylProd_nil, mul_one]; group⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd (by simpa [Word3.toFreeGroup, mul_assoc] using h) hodd
  | _ :: _ :: _ :: _ :: _, hl, _, _, _ => exact absurd hl (by simp)

/-- **Lemma 3.2 of arXiv:2109.11952.** Every word of at most three syllables is conjugate in the
free group to a word in normal form, unique up to cyclic rotation of its syllables. -/
theorem lemma_3_2 (r : Word3 α) :
    ∃ w : Word3 α, w.IsNormal ∧ IsConj r.toFreeGroup w.toFreeGroup ∧
      ∀ w' : Word3 α, w'.IsNormal → IsConj r.toFreeGroup w'.toFreeGroup → w'.syl ~r w.syl := by
  obtain ⟨w, hw, hrw⟩ := exists_isNormal_isConj r
  exact ⟨w, hw, hrw, fun w' hw' hrw' =>
    isRotated_of_isNormal_of_isConj hw hw' (hrw.symm.trans hrw')⟩

end Uniqueness

end FreeAbelianPi1
