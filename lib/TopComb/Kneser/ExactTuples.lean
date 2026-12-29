module

public import TopComb.Connectivity.GlueCover
public import TopComb.Index.Conn
public import TopComb.Nerve.ContiguousRetraction

/-!
# The complex of tuples of sets with exact multiplicities

Let `s : [n] → ℕ` have values at most `r`. The vertices of the complex `C_s(n, k_1, …, k_r)`
(`TopComb.ExactTuples.exactTupleComplex`) are the `r`-tuples `(A_1, …, A_r)` of subsets of `[n]`
with `|A_j| ≥ k_j` such that every `x` lies in exactly `s x` of the sets. A set of tuples is a face
if for every `j` the intersection of the `j`-th sets of its members has at least `k_j` elements. In
the source, this complex is the nerve of the maximal faces of the box complex of a Kneser hypergraph
with multiplicities `s`.

The main result is due to S. Azarpendar and A. Jafari: for `k_1 = ⋯ = k_r = k` the complex is
`(∑ s x - rk - 1)`-connected (`TopComb.ExactTuples.connGE_exactTupleComplex`). In particular it is
nonempty if `∑ s x ≥ rk` (`TopComb.ExactTuples.exists_exact_tuple`).

The proof is an induction on the number of the coordinates that are not fixed. Let `j₀` be a
coordinate and let `X_I` be the subcomplex of the tuples whose coordinate `j₀` contains `I`. If `I`
has at least `k` elements, then `X_I` has a contiguous retraction to the tuples whose coordinate
`j₀` is `I`: the other elements of the coordinate `j₀` move to other coordinates. If `I` has fewer
than `k` elements, then `X_I` is the union of the subcomplexes `X_{I ∪ {x}}` for `x ∉ I`, and the
connectivity follows from the connectivity of the intersections. The elements that lie in all free
coordinates are always contained in `I`.

## References

* S. Azarpendar, A. Jafari, *On some topological and combinatorial lower bounds on chromatic number
  of Kneser type hypergraphs*, arXiv:2002.01748, Section 3.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.ExactTuples

variable {n r : ℕ}

/-- The complex `C_s(n, k_1, …, k_r)`: a face is a nonempty finite set of `r`-tuples of subsets of
`[n]` such that in each tuple every `x` lies in exactly `s x` of the sets, and such that for every
`j` the intersection of the `j`-th sets has at least `k j` elements. -/
def exactTupleComplex (s : Fin n → ℕ) (k : Fin r → ℕ) :
    PreAbstractSimplicialComplex (Fin r → Finset (Fin n)) where
  faces := {σ | σ.Nonempty ∧ (∀ v ∈ σ, ∀ x, #{j | x ∈ v j} = s x) ∧
    ∀ j, k j ≤ #{x | ∀ v ∈ σ, x ∈ v j}}
  isRelLowerSet_faces := fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun _ hτ hne =>
    ⟨hne, fun v hv => h₂ v (hτ hv), fun j => (h₃ j).trans
      (card_le_card (monotone_filter_right _ fun _ _ hx v hv => hx v (hτ hv)))⟩⟩

theorem mem_exactTupleComplex {s : Fin n → ℕ} {k : Fin r → ℕ}
    {σ : Finset (Fin r → Finset (Fin n))} : σ ∈ exactTupleComplex s k ↔ σ.Nonempty ∧
      (∀ v ∈ σ, ∀ x, #{j | x ∈ v j} = s x) ∧ ∀ j, k j ≤ #{x | ∀ v ∈ σ, x ∈ v j} := Iff.rfl

/-! ### Tuples with fixed coordinates -/

/-- The tuples with the multiplicities `s` whose coordinates outside `J` are those of `F`. -/
def IsTuple (s : Fin n → ℕ) (J : Finset (Fin r)) (F v : Fin r → Finset (Fin n)) : Prop :=
  (∀ j ∉ J, v j = F j) ∧ ∀ x, #{j | x ∈ v j} = s x

/-- The subcomplex of the tuples whose coordinates outside `J` are those of `F` and which have the
property `P`. The condition on the intersections is only imposed for the coordinates in `J`. -/
def partComplex (s : Fin n → ℕ) (k : ℕ) (J : Finset (Fin r)) (F : Fin r → Finset (Fin n))
    (P : (Fin r → Finset (Fin n)) → Prop) :
    PreAbstractSimplicialComplex (Fin r → Finset (Fin n)) where
  faces := {σ | σ.Nonempty ∧ (∀ v ∈ σ, IsTuple s J F v ∧ P v) ∧
    ∀ j ∈ J, k ≤ #{x | ∀ v ∈ σ, x ∈ v j}}
  isRelLowerSet_faces := fun _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun _ hτ hne =>
    ⟨hne, fun v hv => h₂ v (hτ hv), fun j hj => (h₃ j hj).trans
      (card_le_card (monotone_filter_right _ fun _ _ hx v hv => hx v (hτ hv)))⟩⟩

theorem mem_partComplex {s : Fin n → ℕ} {k : ℕ} {J : Finset (Fin r)} {F : Fin r → Finset (Fin n)}
    {P : (Fin r → Finset (Fin n)) → Prop} {σ : Finset (Fin r → Finset (Fin n))} :
    σ ∈ partComplex s k J F P ↔ σ.Nonempty ∧ (∀ v ∈ σ, IsTuple s J F v ∧ P v) ∧
      ∀ j ∈ J, k ≤ #{x | ∀ v ∈ σ, x ∈ v j} := Iff.rfl

/-- The number of the fixed coordinates that contain `x`. -/
def fixedCount (J : Finset (Fin r)) (F : Fin r → Finset (Fin n)) (x : Fin n) : ℕ :=
  #{j | j ∉ J ∧ x ∈ F j}

/-- The free coordinates of a tuple that contain `x`. -/
theorem IsTuple.card_free {s : Fin n → ℕ} {J : Finset (Fin r)} {F v : Fin r → Finset (Fin n)}
    (h : IsTuple s J F v) (x : Fin n) : fixedCount J F x + #{j ∈ J | x ∈ v j} = s x := by
  rw [← h.2 x, fixedCount, ← card_filter_add_card_filter_not (s := univ.filter fun j => x ∈ v j)
    (fun j => j ∉ J), filter_filter, filter_filter]
  congr 2
  · ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨by rwa [h.1 j h₁], h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, by rwa [← h.1 j h₂]⟩⟩
  · ext j
    simp [and_comm]

/-- The elements that lie in every free coordinate of every tuple. -/
def fullElements (s : Fin n → ℕ) (J : Finset (Fin r)) (F : Fin r → Finset (Fin n)) :
    Finset (Fin n) := {x | s x = fixedCount J F x + #J}

theorem IsTuple.fullElements_subset {s : Fin n → ℕ} {J : Finset (Fin r)}
    {F v : Fin r → Finset (Fin n)} (h : IsTuple s J F v) {j : Fin r} (hj : j ∈ J) :
    fullElements s J F ⊆ v j := fun x hx => by
  have h₁ := h.card_free x
  rw [(mem_filter.mp hx).2] at h₁
  have h₂ := filter_eq_self.mp
    (eq_of_subset_of_card_le (filter_subset (fun j => x ∈ v j) J) (by omega))
  exact h₂ j hj

/-! ### The retraction -/

section Retraction

variable {s : Fin n → ℕ} {k : ℕ} {J : Finset (Fin r)} {j₀ : Fin r} {F : Fin r → Finset (Fin n)}
  {I : Finset (Fin n)}

/-- A coordinate in `J` that does not contain `x`. -/
def freeCoordinate (J : Finset (Fin r)) (j₀ : Fin r) (v : Fin r → Finset (Fin n)) (x : Fin n) :
    Fin r := if h : ∃ j ∈ J, x ∉ v j then h.choose else j₀

/-- The coordinate `j₀` becomes `I`, and its other elements move to other coordinates. -/
def moveOut (J : Finset (Fin r)) (j₀ : Fin r) (I : Finset (Fin n)) (v : Fin r → Finset (Fin n)) :
    Fin r → Finset (Fin n) := fun j =>
  if j = j₀ then I else v j ∪ {x ∈ v j₀ | x ∉ I ∧ freeCoordinate J j₀ v x = j}

theorem moveOut_self (v : Fin r → Finset (Fin n)) : moveOut J j₀ I v j₀ = I :=
  ite_eq_left rfl

theorem mem_moveOut {v : Fin r → Finset (Fin n)} {j : Fin r} (hj : j ≠ j₀) {x : Fin n} :
    x ∈ moveOut J j₀ I v j ↔ x ∈ v j ∨ x ∈ v j₀ ∧ x ∉ I ∧ freeCoordinate J j₀ v x = j := by
  rw [moveOut, ite_eq_right hj]
  simp

theorem fixedCount_update (hj₀ : j₀ ∉ J) (x : Fin n) :
    fixedCount J (Function.update F j₀ I) x =
      fixedCount (insert j₀ J) F x + if x ∈ I then 1 else 0 := by
  unfold fixedCount
  split_ifs with hx
  · rw [← card_insert_of_notMem (s := univ.filter fun j => j ∉ insert j₀ J ∧ x ∈ F j) (a := j₀)
      (by simp)]
    congr 1
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [hj₀, hx]
    · simp [hj]
  · rw [Nat.add_zero]
    congr 1
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [hx]
    · simp [hj]

/-- The hypotheses on `I`: it contains the elements that lie in all free coordinates, and all its
elements lie in some free coordinate. -/
structure IsAdmissible (s : Fin n → ℕ) (J : Finset (Fin r)) (F : Fin r → Finset (Fin n))
    (I : Finset (Fin n)) : Prop where
  full_subset : fullElements s J F ⊆ I
  lt_of_mem : ∀ x ∈ I, fixedCount J F x < s x

theorem exists_freeCoordinate (hj₀ : j₀ ∉ J) (hs : ∀ x, s x ≤ fixedCount (insert j₀ J) F x + #J + 1)
    (hI : IsAdmissible s (insert j₀ J) F I) {v : Fin r → Finset (Fin n)}
    (hv : IsTuple s (insert j₀ J) F v) {x : Fin n} (hx : x ∉ I) (hx₀ : x ∈ v j₀) :
    freeCoordinate J j₀ v x ∈ J ∧ x ∉ v (freeCoordinate J j₀ v x) := by
  have hex : ∃ j ∈ J, x ∉ v j := by
    by_contra! hcon
    refine hx (hI.full_subset (mem_filter.mpr ⟨mem_univ x, ?_⟩))
    rw [← hv.card_free x, filter_true_of_mem]
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hx₀
    · exact hcon j hj
  rw [freeCoordinate, dite_eq_left hex]
  exact hex.choose_spec

theorem isTuple_moveOut (hj₀ : j₀ ∉ J) (hs : ∀ x, s x ≤ fixedCount (insert j₀ J) F x + #J + 1)
    (hI : IsAdmissible s (insert j₀ J) F I) {v : Fin r → Finset (Fin n)}
    (hv : IsTuple s (insert j₀ J) F v) (hIv : I ⊆ v j₀) :
    IsTuple s J (Function.update F j₀ I) (moveOut J j₀ I v) := by
  have hfree := fun {x} (hx : x ∉ I) (hx₀ : x ∈ v j₀) =>
    exists_freeCoordinate hj₀ hs hI hv hx hx₀
  constructor
  · intro j hj
    by_cases h : j = j₀
    · subst h
      rw [moveOut_self, Function.update_self]
    · rw [Function.update_of_ne h, ← hv.1 j (by simp [h, hj])]
      ext x
      rw [mem_moveOut h]
      refine ⟨fun hx => hx.resolve_right fun ⟨h₁, h₂, h₃⟩ => hj (h₃ ▸ (hfree h₂ h₁).1), .inl⟩
  · intro x
    rw [← hv.2 x]
    by_cases hx : x ∈ I
    · congr 1
      ext j
      by_cases h : j = j₀
      · subst h
        simp [moveOut_self, hx, hIv hx]
      · simp [mem_moveOut h, hx]
    · by_cases hx₀ : x ∈ v j₀
      · obtain ⟨h₁, h₂⟩ := hfree hx hx₀
        have hne : freeCoordinate J j₀ v x ≠ j₀ := fun h => hj₀ (h ▸ h₁)
        have e : (univ.filter fun j => x ∈ moveOut J j₀ I v j) = insert (freeCoordinate J j₀ v x)
            ((univ.filter fun j => x ∈ v j).erase j₀) := by
          ext j
          by_cases h : j = j₀
          · subst h
            simp [moveOut_self, hx, hne.symm]
          · simp only [mem_filter, mem_univ, true_and, mem_moveOut h, hx₀, hx, not_false_eq_true,
              mem_insert, mem_erase, ne_eq, h]
            tauto
        rw [e, card_insert_of_notMem (by simp [h₂]), card_erase_add_one (by simp [hx₀])]
      · congr 1
        ext j
        by_cases h : j = j₀
        · subst h
          simp [moveOut_self, hx, hx₀]
        · simp [mem_moveOut h, hx₀]

/-- If `I` has at least `k` elements, then the tuples whose coordinate `j₀` contains `I` and the
tuples whose coordinate `j₀` is `I` form homotopy equivalent complexes. This is Lemma 3.4 of
arXiv:2002.01748. -/
theorem nonempty_homotopyEquiv_update (hj₀ : j₀ ∉ J)
    (hs : ∀ x, s x ≤ fixedCount (insert j₀ J) F x + #J + 1)
    (hI : IsAdmissible s (insert j₀ J) F I) (hk : k ≤ #I) :
    Nonempty (Poly (partComplex s k J (Function.update F j₀ I) fun _ => True) ≃ₕ
      Poly (partComplex s k (insert j₀ J) F fun v => I ⊆ v j₀)) := by
  have hself : ∀ v, IsTuple s J (Function.update F j₀ I) v → v j₀ = I := fun v hv => by
    rw [hv.1 j₀ hj₀, Function.update_self]
  -- the retraction enlarges the free coordinates
  have hle : ∀ (v : Fin r → Finset (Fin n)), ∀ j ∈ J, v j ⊆ moveOut J j₀ I v j := fun v j hj x hx =>
    (mem_moveOut (ne_of_mem_of_not_mem hj hj₀)).mpr (.inl hx)
  refine nonempty_homotopyEquiv_poly_of_retraction ?_ (moveOut J j₀ I) ?_ ?_ ?_
  · rintro σ ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, fun v hv => ⟨⟨fun j hj => ?_, (h₂ v hv).1.2⟩, (hself v (h₂ v hv).1).ge⟩,
      fun j hj => ?_⟩
    · rw [mem_insert, not_or] at hj
      rw [(h₂ v hv).1.1 j hj.2, Function.update_of_ne hj.1]
    · rcases mem_insert.mp hj with rfl | hj
      · refine hk.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, fun v hv => ?_⟩)
        rwa [hself v (h₂ v hv).1]
      · exact h₃ j hj
  · rintro σ ⟨h₁, h₂, h₃⟩
    refine ⟨h₁.image _, fun w hw => ?_, fun j hj => (h₃ j (mem_insert_of_mem hj)).trans
      (card_le_card (monotone_filter_right _ fun x _ hx w hw => ?_))⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨isTuple_moveOut hj₀ hs hI (h₂ v hv).1 (h₂ v hv).2, trivial⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact hle v j hj (hx v hv)
  · rintro σ ⟨-, h₂, -⟩ v hv
    funext j
    have hv₀ := hself v (h₂ v hv).1
    by_cases h : j = j₀
    · subst h
      rw [moveOut_self, hv₀]
    · ext x
      rw [mem_moveOut h, hv₀]
      exact ⟨fun h' => h'.resolve_right fun h'' => h''.2.1 h''.1, .inl⟩
  · rintro σ ⟨h₁, h₂, h₃⟩
    refine ⟨h₁.mono subset_union_left, fun w hw => ?_, fun j hj => ?_⟩
    · rcases mem_union.mp hw with hw | hw
      · exact h₂ w hw
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        have h := isTuple_moveOut hj₀ hs hI (h₂ v hv).1 (h₂ v hv).2
        refine ⟨⟨fun j hj => ?_, h.2⟩, (hself _ h).ge⟩
        rw [mem_insert, not_or] at hj
        rw [h.1 j hj.2, Function.update_of_ne hj.1]
    · rcases mem_insert.mp hj with rfl | hj'
      · refine hk.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, fun w hw => ?_⟩)
        rcases mem_union.mp hw with hw | hw
        · exact (h₂ w hw).2 hx
        · obtain ⟨v, -, rfl⟩ := mem_image.mp hw
          rwa [moveOut_self]
      · refine (h₃ j hj).trans (card_le_card (monotone_filter_right _ fun x _ hx w hw => ?_))
        rcases mem_union.mp hw with hw | hw
        · exact hx w hw
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
          exact hle v j hj' (hx v hv)

end Retraction

/-! ### The induction -/

/-- The connectivity of the complex of the tuples with fixed coordinates outside `J`. -/
theorem isConnBelow_partComplex {s : Fin n → ℕ} {k : ℕ} (J : Finset (Fin r)) :
    ∀ F : Fin r → Finset (Fin n), (∀ x, fixedCount J F x ≤ s x ∧ s x ≤ fixedCount J F x + #J) →
      ∀ m, (m + #J * k + ∑ x, fixedCount J F x ≤ ∑ x, s x ∨ k ≤ #(fullElements s J F)) →
        IsConnBelow m (Poly (partComplex s k J F fun _ => True)) := by
  induction J using Finset.induction_on with
  | empty =>
    intro F hF m _
    refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) (v := F) ?_ m
    have hall : ∀ {σ}, σ ∈ partComplex s k ∅ F (fun _ => True) → σ = {F} := fun {σ} h =>
      eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨h.1, fun v hv => funext fun j => (h.2.1 v hv).1.1 j (notMem_empty j)⟩
    have hF' : ({F} : Finset _) ∈ partComplex s k ∅ F (fun _ => True) := by
      refine ⟨singleton_nonempty F, fun v hv => ?_, by simp⟩
      rw [mem_singleton.mp hv]
      refine ⟨⟨fun _ _ => rfl, fun x => ?_⟩, trivial⟩
      have := hF x
      simp only [fixedCount, notMem_empty, not_false_eq_true, true_and, card_empty] at this
      omega
    exact ⟨hF', fun σ hσ => by
      rw [hall hσ]
      simpa using hF'⟩
  | insert j₀ J hj₀ ih =>
    intro F hF m hm
    rw [card_insert_of_notMem hj₀] at hF hm
    have hs : ∀ x, s x ≤ fixedCount (insert j₀ J) F x + #J + 1 := fun x => (hF x).2
    let f := fixedCount (insert j₀ J) F
    have hF : ∀ x, f x ≤ s x ∧ s x ≤ f x + (#J + 1) := hF
    have hs : ∀ x, s x ≤ f x + #J + 1 := hs
    have hupd : ∀ (I : Finset (Fin n)) (x : Fin n),
        fixedCount J (Function.update F j₀ I) x = f x + if x ∈ I then 1 else 0 := fun I x =>
      fixedCount_update hj₀ x
    have hlt : ∀ {I}, IsAdmissible s (insert j₀ J) F I → ∀ x ∈ I, f x < s x :=
      fun hI => hI.lt_of_mem
    have hsum : ∀ I : Finset (Fin n), ∑ x, fixedCount J (Function.update F j₀ I) x =
        ∑ x, f x + #I := fun I => by
      simp [hupd, sum_add_distrib]
    have hbound : ∀ I, IsAdmissible s (insert j₀ J) F I → ∀ x,
        fixedCount J (Function.update F j₀ I) x ≤ s x ∧
          s x ≤ fixedCount J (Function.update F j₀ I) x + #J := fun I hI x => by
      rw [hupd]
      have h₁ := hF x
      split_ifs with hx
      · have := hlt hI x hx
        omega
      · have : s x ≠ f x + (#J + 1) := fun h => hx (hI.full_subset (mem_filter.mpr
          ⟨mem_univ x, by rw [card_insert_of_notMem hj₀]; exact h⟩))
        omega
    -- the subcomplexes of the tuples whose coordinate `j₀` contains `I`
    have key : ∀ (d : ℕ) (I : Finset (Fin n)), k ≤ #I + d → IsAdmissible s (insert j₀ J) F I →
        ∀ m, (#I < k ∧ m + (#J + 1) * k + ∑ x, f x ≤ ∑ x, s x ∨
          k ≤ #I ∧ m + #J * k + ∑ x, f x + #I ≤ ∑ x, s x) →
        IsConnBelow m (Poly (partComplex s k (insert j₀ J) F fun v => I ⊆ v j₀)) := by
      intro d
      induction d with
      | zero =>
        intro I hd hI m hm
        obtain ⟨e⟩ := nonempty_homotopyEquiv_update hj₀ hs hI (by omega : k ≤ #I)
        refine (IsConnBelow.homotopyEquiv_iff e m).mp (ih _ (hbound I hI) m (.inl ?_))
        rw [hsum]
        omega
      | succ d ihd =>
        intro I hd hI m hm
        rcases Nat.lt_or_ge #I k with hIk | hIk
        swap
        · exact ihd I (by omega) hI m hm
        have hm' : m + (#J + 1) * k + ∑ x, f x ≤ ∑ x, s x := by
          rcases hm with hm | hm
          · exact hm.2
          · omega
        let S : Finset (Fin n) := {x | x ∉ I ∧ f x < s x}
        have hS : S.Nonempty := by
          by_contra hS
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hS
          have h₁ : ∑ x, s x ≤ ∑ x, (f x + if x ∈ I then #J + 1 else 0) := by
            refine sum_le_sum fun x _ => ?_
            have := hF x
            split_ifs with hx
            · omega
            · have := hS (mem_univ x)
              push Not at this
              have := this hx
              omega
          rw [sum_add_distrib] at h₁
          simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at h₁
          have h₂ : #I * (#J + 1) < (#J + 1) * k := by
            rw [Nat.mul_comm]
            exact Nat.mul_lt_mul_of_pos_left hIk (Nat.succ_pos _)
          omega
        have hadm : ∀ T ⊆ S, IsAdmissible s (insert j₀ J) F (I ∪ T) := fun T hT =>
          ⟨hI.full_subset.trans subset_union_left, fun x hx => by
            rcases mem_union.mp hx with hx | hx
            · exact hI.lt_of_mem x hx
            · exact (mem_filter.mp (hT hx)).2.2⟩
        have hcover : partComplex s k (insert j₀ J) F (fun v => I ⊆ v j₀) =
            ⨆ x ∈ S, partComplex s k (insert j₀ J) F fun v => I ∪ {x} ⊆ v j₀ := by
          refine SetLike.ext fun σ => ?_
          rw [mem_biSup_iff]
          constructor
          · rintro ⟨h₁, h₂, h₃⟩
            obtain ⟨x, hx, hxI⟩ := exists_mem_notMem_of_card_lt_card
              (hIk.trans_le (h₃ j₀ (mem_insert_self _ _)))
            have hx' : ∀ v ∈ σ, x ∈ v j₀ := (mem_filter.mp hx).2
            obtain ⟨v, hv⟩ := h₁
            refine ⟨x, mem_filter.mpr ⟨mem_univ x, hxI, ?_⟩, ⟨v, hv⟩, fun w hw => ⟨(h₂ w hw).1,
              union_subset (h₂ w hw).2 (singleton_subset_iff.mpr (hx' w hw))⟩, h₃⟩
            have h₄ : f x + _ = s x := (h₂ v hv).1.card_free x
            have h₅ : 0 < #{j ∈ insert j₀ J | x ∈ v j} :=
              card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_insert_self _ _, hx' v hv⟩⟩
            omega
          · rintro ⟨x, -, h₁, h₂, h₃⟩
            exact ⟨h₁, fun w hw => ⟨(h₂ w hw).1, subset_union_left.trans (h₂ w hw).2⟩, h₃⟩
        rw [hcover]
        refine isConnBelow_poly_biSup ⊤ hS fun T hT hTne hTm => ?_
        have hinf : (⨅ x ∈ T, partComplex s k (insert j₀ J) F fun v => I ∪ {x} ⊆ v j₀) =
            partComplex s k (insert j₀ J) F fun v => I ∪ T ⊆ v j₀ := by
          refine SetLike.ext fun σ => ?_
          rw [mem_biInf_iff _ hTne]
          constructor
          · intro h
            obtain ⟨x₀, hx₀⟩ := hTne
            obtain ⟨h₁, h₂, h₃⟩ := h x₀ hx₀
            exact ⟨h₁, fun w hw => ⟨(h₂ w hw).1, union_subset (subset_union_left.trans (h₂ w hw).2)
              fun x hx => ((h x hx).2.1 w hw).2 (mem_union_right _ (mem_singleton_self x))⟩, h₃⟩
          · rintro ⟨h₁, h₂, h₃⟩ x hx
            exact ⟨h₁, fun w hw => ⟨(h₂ w hw).1, (union_subset_union_right
              (singleton_subset_iff.mpr hx)).trans (h₂ w hw).2⟩, h₃⟩
        rw [hinf]
        have hdisj : Disjoint I T := disjoint_right.mpr fun x hx => (mem_filter.mp (hT hx)).2.1
        have hcard := card_union_of_disjoint hdisj
        have hT0 := hTne.card_pos
        have e : (#J + 1) * k = #J * k + k := Nat.succ_mul _ _
        refine ihd (I ∪ T) (by omega) (hadm T hT) _ ?_
        rcases Nat.lt_or_ge #(I ∪ T) k with h | h
        · exact .inl ⟨h, by omega⟩
        · exact .inr ⟨h, by omega⟩
    -- every tuple contains the full elements in the coordinate `j₀`
    set M := fullElements s (insert j₀ J) F with hM
    have hMs : ∀ x ∈ M, s x = f x + (#J + 1) := fun x hx => by
      rw [← card_insert_of_notMem hj₀]
      exact (mem_filter.mp hx).2
    have hMadm : IsAdmissible s (insert j₀ J) F M :=
      ⟨subset_rfl, fun x hx => by
        have : s x = fixedCount (insert j₀ J) F x + (#J + 1) := hMs x hx
        omega⟩
    have hMeq : partComplex s k (insert j₀ J) F (fun _ => True) =
        partComplex s k (insert j₀ J) F fun v => M ⊆ v j₀ := by
      refine SetLike.ext fun σ => ?_
      rw [mem_partComplex, mem_partComplex]
      exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun v hv => ⟨(h₂ v hv).1,
        (h₂ v hv).1.fullElements_subset (mem_insert_self _ _)⟩, h₃⟩,
        fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun v hv => ⟨(h₂ v hv).1, trivial⟩, h₃⟩⟩
    rw [hMeq]
    rcases Nat.lt_or_ge #M k with h | h
    · exact key k M (by omega) hMadm m (.inl ⟨h, hm.resolve_right (by omega)⟩)
    · obtain ⟨e⟩ := nonempty_homotopyEquiv_update hj₀ hs hMadm h
      refine (IsConnBelow.homotopyEquiv_iff e m).mp (ih _ (hbound M hMadm) m (.inr ?_))
      refine h.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, ?_⟩)
      rw [hupd, ite_eq_left hx, hMs x hx]
      omega

/-- With all coordinates free, the part complex is the complex of tuples. -/
theorem partComplex_univ (s : Fin n → ℕ) (k : ℕ) (F : Fin r → Finset (Fin n)) :
    partComplex s k univ F (fun _ => True) = exactTupleComplex s fun _ => k := by
  refine SetLike.ext fun σ => ?_
  rw [mem_partComplex, mem_exactTupleComplex]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun v hv => (h₂ v hv).1.2, fun j =>
    h₃ j (mem_univ j)⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun v hv =>
      ⟨⟨fun j hj => absurd (mem_univ j) hj, h₂ v hv⟩, trivial⟩, fun j _ => h₃ j⟩⟩

/-- **Theorem 3.2 of arXiv:2002.01748** (S. Azarpendar, A. Jafari). For `s : [n] → {0, …, r}`, the
complex `C_s(n, k, …, k)`, where `k` is repeated `r` times, is
`(s(1) + ⋯ + s(n) - rk - 1)`-connected. -/
theorem connGE_exactTupleComplex (s : Fin n → ℕ) (hs : ∀ x, s x ≤ r) (k : ℕ) :
    ConnGE (Poly (exactTupleComplex (r := r) s fun _ => k)) ((∑ x, s x : ℕ) - (r * k : ℕ) - 1) := by
  intro m hm
  rw [← partComplex_univ s k fun _ => ∅]
  have h0 : ∀ x, fixedCount (univ : Finset (Fin r)) (fun _ => (∅ : Finset (Fin n))) x = 0 := by
    simp [fixedCount]
  refine isConnBelow_partComplex univ _ (fun x => ?_) m (.inl ?_)
  · rw [h0, card_univ, Fintype.card_fin]
    have := hs x
    omega
  · simp only [h0, card_univ, Fintype.card_fin, sum_const_zero]
    omega

/-- **Lemma 3.1 of arXiv:2002.01748** (S. Azarpendar, A. Jafari). For `s : [n] → {0, …, r}`, there
are `r` sets with at least `k` elements such that every `x` lies in exactly `s x` of them if and
only if `s(1) + ⋯ + s(n) ≥ rk`. -/
theorem exists_exact_tuple (s : Fin n → ℕ) (hs : ∀ x, s x ≤ r) (k : ℕ) :
    (∃ A : Fin r → Finset (Fin n), (∀ j, k ≤ #(A j)) ∧ ∀ x, #{j | x ∈ A j} = s x) ↔
      r * k ≤ ∑ x, s x := by
  constructor
  · rintro ⟨A, hA, hAs⟩
    calc r * k = ∑ _j : Fin r, k := by simp
      _ ≤ ∑ j, #(A j) := sum_le_sum fun j _ => hA j
      _ = ∑ x, s x := by
        simp only [← hAs, card_filter]
        rw [sum_comm]
        simp
  · intro h
    obtain ⟨y⟩ := (connGE_exactTupleComplex s hs k 0 (by omega)).1
    obtain ⟨⟨v, hv⟩, h₂, h₃⟩ : y.1.1.support ∈ exactTupleComplex (r := r) s fun _ => k := y.2
    exact ⟨v, fun j => (h₃ j).trans (card_le_card fun x hx => (mem_filter.mp hx).2 v hv), h₂ v hv⟩

end TopComb.ExactTuples
