module

public import TopComb.SubwordComplexes.IncreasingSubwords
public import PaperLib.Order.Interval.ShellablePoset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Grade

/-!
# A Coxeter group as a poset with the Bruhat order

For a Coxeter system `cs : CoxeterSystem M W` the type `TopComb.BruhatPoset cs` is the group `W`
with the Bruhat order `cs.BruhatLE` as a partial order.

* `TopComb.BruhatPoset.instGradeOrder`: **the Bruhat order is graded by the length.** The covering
  relations are described by `TopComb.BruhatPoset.covBy_iff`.
* `TopComb.BruhatPoset.instLocallyFiniteOrder`: intervals are finite. For finite `W` there is a
  greatest element (`TopComb.BruhatPoset.exists_isGreatest`).
* `TopComb.BruhatPoset.isThinPoset`: **the Bruhat order is thin**: if `u < v` and
  `ℓ v = ℓ u + 2`, there are exactly two elements between `u` and `v`.

The last statement is obtained from subword complexes: if `Q` is a reduced word for `v`, then
`Δ(Q, u)` is a 1-ball, that is, a path, and the elements between `u` and `v` correspond to its two
end points.

## References

* A. Björner, F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005.
* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259.
-/

@[expose] public section

open Finset CoxeterSystem PreAbstractSimplicialComplex

namespace TopComb

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- **The Coxeter group `W` as a poset with the Bruhat order.** -/
def BruhatPoset (_ : CoxeterSystem M W) : Type _ := W

namespace BruhatPoset

variable {cs : CoxeterSystem M W} {u v x : BruhatPoset cs}

variable (cs) in
/-- The element of the Bruhat order given by a group element. -/
def of : W ≃ BruhatPoset cs := Equiv.refl W

/-- The group element given by an element of the Bruhat order. -/
def val : BruhatPoset cs ≃ W := Equiv.refl W

@[simp] theorem val_of (w : W) : val (of cs w) = w := rfl

@[simp] theorem of_val (u : BruhatPoset cs) : of cs (val u) = u := rfl

instance : PartialOrder (BruhatPoset cs) where
  le u v := cs.BruhatLE (val u) (val v)
  le_refl u := cs.bruhatLE_refl (val u)
  le_trans _ _ _ h h' := BruhatLE.trans (cs := cs) h h'
  le_antisymm _ _ h h' := val.injective (BruhatLE.antisymm (cs := cs) h h')

theorem le_iff : u ≤ v ↔ cs.BruhatLE (val u) (val v) := Iff.rfl

instance : OrderBot (BruhatPoset cs) where
  bot := of cs 1
  bot_le u := cs.one_bruhatLE (val u)

@[simp] theorem val_bot : val (⊥ : BruhatPoset cs) = 1 := rfl

theorem length_strictMono (h : u < v) : cs.length (val u) < cs.length (val v) :=
  BruhatLE.length_lt_of_ne (cs := cs) h.le fun e => h.ne (val.injective e)

/-- The chain property: below `v` and above `u < v` there is an element of length `ℓ v - 1`. -/
theorem exists_length_add_one_eq (h : u < v) :
    ∃ x, u ≤ x ∧ x < v ∧ cs.length (val x) + 1 = cs.length (val v) := by
  obtain ⟨z, h₁, h₂, h₃⟩ := BruhatLE.exists_bruhatStep_of_ne (cs := cs) (le_iff.1 h.le)
    fun e => h.ne (val.injective e)
  refine ⟨of cs z, h₁, lt_of_le_of_ne h₂.bruhatLE fun e => ?_, h₃⟩
  rw [← e, val_of] at h₃
  omega

/-- **The covering relations of the Bruhat order.** -/
theorem covBy_iff : u ⋖ v ↔ u ≤ v ∧ cs.length (val u) + 1 = cs.length (val v) := by
  constructor
  · intro h
    obtain ⟨x, h₁, h₂, h₃⟩ := exists_length_add_one_eq h.lt
    rcases h₁.eq_or_lt with rfl | h₁
    · exact ⟨h.le, h₃⟩
    · exact absurd h₂ (h.2 h₁)
  · rintro ⟨h₁, h₂⟩
    refine ⟨lt_of_le_of_ne h₁ (by rintro rfl; omega), fun x h₃ h₄ => ?_⟩
    have h₅ := length_strictMono h₃
    have h₆ := length_strictMono h₄
    omega

/-- **The Bruhat order is graded** by the length. -/
noncomputable instance instGradeOrder : GradeOrder ℕ (BruhatPoset cs) where
  grade u := cs.length (val u)
  grade_strictMono _ _ h := length_strictMono h
  covBy_grade _ _ h := Order.covBy_iff_add_one_eq.2 (covBy_iff.1 h).2

@[simp] theorem grade_eq : grade ℕ u = cs.length (val u) := rfl

theorem finite_Iic (v : BruhatPoset cs) : (Set.Iic v).Finite := by
  obtain ⟨ω, hω, h⟩ := cs.exists_isReduced (val v)
  refine ((ω.sublists.map cs.wordProd).finite_toSet.image (of cs)).subset fun u hu => ?_
  obtain ⟨σ, hσ, h'⟩ := BruhatLE.exists_sublist_wordProd_eq (cs := cs) (le_iff.1 hu) ω h.symm
  exact ⟨val u, List.mem_map.2 ⟨σ, List.mem_sublists.2 hσ, h'⟩, rfl⟩

noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (BruhatPoset cs) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ v => (finite_Iic v).subset fun _ h => h.2

/-- A finite Coxeter group has a greatest element in the Bruhat order. -/
theorem exists_isGreatest [Finite W] : ∃ v : BruhatPoset cs, IsTop v := by
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨Q, hQ⟩ : ∃ Q : List B, ∀ w : W, ∃ σ : List B, σ.Sublist Q ∧ cs.wordProd σ = w := by
    have (s : Finset W) : ∃ Q : List B, ∀ w ∈ s, ∃ σ : List B, σ.Sublist Q ∧ cs.wordProd σ = w := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨[], by simp⟩
      | insert a s _ ih =>
        obtain ⟨Q, hQ⟩ := ih
        obtain ⟨σ, -, hσ⟩ := cs.exists_isReduced a
        refine ⟨σ ++ Q, fun w hw => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact ⟨σ, List.sublist_append_left _ _, hσ.symm⟩
        · obtain ⟨τ, h₁, h₂⟩ := hQ w hw
          exact ⟨τ, h₁.trans (List.sublist_append_right _ _), h₂⟩
    exact (this univ).imp fun Q h w => h w (mem_univ w)
  refine ⟨of cs (cs.demazureProd Q), fun u => ?_⟩
  exact cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.2 (hQ (val u))

/-- Every element has a reduced word of the form `subword q S`. -/
theorem exists_subword (cs : CoxeterSystem M W) (w : W) : ∃ (n : ℕ) (q : Fin n → B),
    cs.IsReduced (SubwordComplex.subword q univ) ∧
      cs.wordProd (SubwordComplex.subword q univ) = w := by
  obtain ⟨ω, hω, h⟩ := cs.exists_isReduced w
  have : SubwordComplex.subword ω.get univ = ω := by
    rw [SubwordComplex.subword, Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_get]
  exact ⟨ω.length, ω.get, this.symm ▸ hω, this.symm ▸ h.symm⟩

open SubwordComplex in
/-- **The Bruhat order is thin**: if `u < v` and the lengths differ by two, there are exactly two
elements between `u` and `v`. -/
theorem isThinPoset : Order.IsThinPoset (BruhatPoset cs) := by
  classical
  refine Order.isThinPoset_iff_covBy_natCard_eq_two.2 fun u v huv => ?_
  obtain ⟨hle, hg⟩ := Order.exists_covBy_covBy_iff_le_grade_add_two.1 huv
  rw [grade_eq, grade_eq] at hg
  obtain ⟨n, q, hr, hv⟩ := exists_subword cs (val v)
  have hc := card_eq_length hr
  rw [hv] at hc
  have hS : (univ : Finset (Fin n)).card = cs.length (val u) + 1 + 1 := by omega
  have hD := cs.demazureProd_eq_wordProd_of_isReduced hr
  rw [hv] at hD
  -- the subword complex is a path with two end points
  have hball := isCombinatorialBall_subwordComplex hS (cs := cs) (q := q) (hD ▸ le_iff.1 hle)
    (fun h => by rw [← hD, h] at hg; omega)
  obtain ⟨V, hV, hK⟩ := IsCombinatorialSphere.zero_iff.1
    (open PaperLib.PreAbstractSimplicialComplex in
      IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hball le_rfl)
  have key (a : Fin n) : a ∈ V ↔ cs.IsReduced (subword q (univ.erase a)) ∧
      cs.BruhatLE (val u) (cs.wordProd (subword q (univ.erase a))) := by
    have h₁ : a ∈ V ↔ ({a} : Finset (Fin n)) ∈ simplexBoundary V := by
      rw [mem_simplexBoundary]
      refine ⟨fun h => ⟨singleton_nonempty a, (singleton_subset_iff.2 h).ssubset_of_ne
        fun h' => ?_⟩, fun h => singleton_subset_iff.1 h.2.subset⟩
      rw [← h', card_singleton] at hV
      omega
    have hc' := card_erase_add_one (mem_univ a)
    rw [h₁, ← hK, mem_pseudomanifoldBoundary_iff hS, mem_subwordComplex_iff,
      sdiff_singleton_eq_erase]
    constructor
    · rintro ⟨⟨-, -, h₂⟩, h₃⟩
      have h₄ : cs.IsReduced (subword q (univ.erase a)) := by
        rw [← cs.length_demazureProd_eq_length_iff, length_subword]
        refine le_antisymm ((cs.length_demazureProd_le _).trans_eq (length_subword _)) ?_
        have : cs.length (val u) < cs.length (cs.demazureProd (subword q (univ.erase a))) :=
          h₂.length_lt_of_ne h₃.symm
        omega
      exact ⟨h₄, cs.demazureProd_eq_wordProd_of_isReduced h₄ ▸ h₂⟩
    · rintro ⟨h₂, h₃⟩
      rw [cs.demazureProd_eq_wordProd_of_isReduced h₂]
      refine ⟨⟨singleton_nonempty a, subset_univ _, h₃⟩, fun h₄ => ?_⟩
      have := card_eq_length h₂
      rw [h₄] at this
      omega
  have hset : {x | u ⋖ x ∧ x ⋖ v} =
      (fun a => of cs (cs.wordProd (subword q (univ.erase a)))) '' (V : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := covBy_iff.1 h₂
      obtain ⟨T, hT, hr', h₅⟩ := exists_isReduced_subword_eq (hD ▸ le_iff.1 h₃ :
        cs.BruhatLE (val x) (cs.demazureProd (subword q univ)))
      have h₆ := card_eq_length hr'
      rw [h₅] at h₆
      have h₇ : (univ \ T).card = 1 := by
        have := card_sdiff_add_card_eq_card hT
        omega
      obtain ⟨a, ha⟩ := card_eq_one.1 h₇
      have h₈ : univ.erase a = T := by
        rw [← sdiff_singleton_eq_erase, ← ha, Finset.sdiff_sdiff_eq_self hT]
      refine ⟨a, (key a).2 (h₈.symm ▸ ⟨hr', h₅ ▸ le_iff.1 h₁.le⟩), ?_⟩
      change of cs (cs.wordProd (subword q (univ.erase a))) = x
      rw [h₈, h₅, of_val]
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h₁, h₂⟩ := (key a).1 ha
      have h₃ := card_eq_length h₁
      have h₄ := card_erase_add_one (mem_univ a)
      refine ⟨covBy_iff.2 ⟨h₂, ?_⟩, covBy_iff.2 ⟨?_, ?_⟩⟩
      · rw [val_of]
        omega
      · rw [le_iff, val_of, ← hD]
        exact bruhatLE_demazureProd_subword_iff.2 ⟨_, erase_subset _ _, rfl⟩
      · rw [val_of]
        omega
  change Nat.card ({x | u ⋖ x ∧ x ⋖ v} : Set (BruhatPoset cs)) = 2
  rw [hset, Nat.card_coe_set_eq, Set.InjOn.ncard_image, Set.ncard_coe_finset, hV]
  intro a ha b _ hab
  exact eq_of_wordProd_erase_eq hr (mem_univ a) (mem_univ b) ((key a).1 ha).1 hab

end BruhatPoset

end TopComb
