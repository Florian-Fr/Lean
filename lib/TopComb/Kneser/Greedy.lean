module

public import TopComb.Kneser.Family
public import TopComb.Kneser.Complex

/-!
# Greedy colorings and disjointness bounds

The cardinality argument following Corollary 4.6 and in Example 4.11 of arXiv:1607.01003
rules out hyperedges when `r` members require more vertices than the ambient simplex.
The greedy coloring in Remark 4.10 groups selected vertices into blocks of `r - 1` labels.
A face containing the final block of vertices gives the chromatic upper bound for minimal
nonfaces. Enumerating the complement of any sufficiently large face gives the same bound
without a labeling assumption.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {N r n k d : ℕ} {F : Set (Finset (Fin (N + 1)))}

/-- The pigeonhole argument following Corollary 4.6 and in Example 4.11 of arXiv:1607.01003:
`r` disjoint members of size at least `n` require at least `r * n` vertices. -/
theorem noDisjointFamily_of_card_le (hcard : ∀ σ ∈ F, n ≤ σ.card)
    (hN : N + 1 < r * n) : NoDisjointFamily r F := by
  intro σ hσ hd
  have hsum : ∑ i, (σ i).card ≤ N + 1 := by
    rw [← card_biUnion (fun i _ j _ hij => hd i j hij)]
    exact (card_le_univ _).trans (by simp)
  have hlarge : ∑ _i : Fin r, n ≤ ∑ i, (σ i).card :=
    sum_le_sum fun i _ => hcard (σ i) (hσ i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlarge
  omega

/-- The equal-cardinality instance used for skeletons in arXiv:1607.01003. -/
theorem noDisjointFamily_card (hN : N + 1 < r * n) :
    NoDisjointFamily r {σ : Finset (Fin (N + 1)) | σ.card = n} :=
  noDisjointFamily_of_card_le (fun _ hσ => hσ.ge) hN

/-- A family with the cardinality bound of Example 4.11 of arXiv:1607.01003 needs at most
one color. -/
theorem familyColorable_one_of_card_le (hcard : ∀ σ ∈ F, n ≤ σ.card)
    (hN : N + 1 < r * n) : FamilyColorable r 1 F :=
  familyColorable_one_iff.mpr (noDisjointFamily_of_card_le hcard hN)

/-- The greedy coloring of Remark 4.10 of arXiv:1607.01003. A member meeting the first
`(r - 1) * k` vertices receives the block number of a selected vertex in that initial segment. -/
theorem familyColorable_of_meets_initial (hr : 2 ≤ r)
    (hF : ∀ σ ∈ F, ∃ v ∈ σ, v.val < (r - 1) * k) : FamilyColorable r k F := by
  classical
  have hpos : 0 < r - 1 := by omega
  let pick (s : Finset (Fin (N + 1))) (hs : s ∈ F) : Fin (N + 1) :=
    Classical.choose (hF s hs)
  have hpick (s : Finset (Fin (N + 1))) (hs : s ∈ F) :
      pick s hs ∈ s ∧ (pick s hs).val < (r - 1) * k := Classical.choose_spec (hF s hs)
  let c (s : Finset (Fin (N + 1))) : ℕ :=
    if hs : s ∈ F then (pick s hs).val / (r - 1) else 0
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    simp only [c, dite_eq_left hs]
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using (hpick s hs).2)
  · intro σ hσ hd
    by_contra hmono
    have heq (i j : Fin r) : c (σ i) = c (σ j) := by
      by_contra h
      exact hmono ⟨i, j, h⟩
    let v (i : Fin r) := pick (σ i) (hσ i)
    have hv (i : Fin r) : v i ∈ σ i := (hpick (σ i) (hσ i)).1
    have hvinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hd i j hne) (hv i) (hij ▸ hv j)
    let rem (i : Fin r) : Fin (r - 1) := ⟨(v i).val % (r - 1), Nat.mod_lt _ hpos⟩
    have hrem : Function.Injective rem := by
      intro i j hij
      apply hvinj
      apply Fin.ext
      have hm : (v i).val % (r - 1) = (v j).val % (r - 1) := congrArg Fin.val hij
      have hq : (v i).val / (r - 1) = (v j).val / (r - 1) := by
        simpa [v, c, hσ] using heq i j
      have hi := Nat.mod_add_div (v i).val (r - 1)
      have hj := Nat.mod_add_div (v j).val (r - 1)
      rw [hm, hq] at hi
      exact hi.symm.trans hj
    have hbound := Fintype.card_le_of_injective rem hrem
    simp only [Fintype.card_fin] at hbound
    omega

/-- The minimal-nonface form of the greedy coloring in Remark 4.10 of arXiv:1607.01003.
If the final vertices form a face, each missing face meets an initial block. -/
theorem familyColorable_minNonfaces_of_tail_face (K : Cx N) (hr : 2 ≤ r)
    (htail : (univ.filter fun v : Fin (N + 1) => (r - 1) * k ≤ v.val) ∈ K.faces) :
    FamilyColorable r k (K.minNonfaces (Cx.full N)) := by
  apply familyColorable_of_meets_initial hr
  intro σ hσ
  by_contra h
  apply hσ.2.1
  apply K.down_closed _ htail σ _ (Cx.nonempty_of_mem_minNonfaces hσ)
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt fun hlt => h ⟨v, hv, hlt⟩⟩

/-- The divisibility form of Remark 4.10 of arXiv:1607.01003, with the vertex labels starting
at zero. The final face begins at `N - (r - 1) * d`. -/
theorem familyColorable_minNonfaces_of_tail_face_div (K : Cx N) (hr : 2 ≤ r)
    (hdiv : r - 1 ∣ N)
    (htail : (univ.filter fun v : Fin (N + 1) => N - (r - 1) * d ≤ v.val) ∈ K.faces) :
    FamilyColorable r (N / (r - 1) - d) (K.minNonfaces (Cx.full N)) := by
  apply familyColorable_minNonfaces_of_tail_face K hr
  have heq : (r - 1) * (N / (r - 1) - d) = N - (r - 1) * d := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdiv]
  simpa only [heq] using htail

/-- The chromatic upper bound in Remark 4.10 of arXiv:1607.01003 for a face on the final
vertices of the simplex. -/
theorem familyChromatic_minNonfaces_le_of_tail_face_div (K : Cx N) (hr : 2 ≤ r)
    (hdiv : r - 1 ∣ N)
    (htail : (univ.filter fun v : Fin (N + 1) => N - (r - 1) * d ≤ v.val) ∈ K.faces) :
    familyChromatic r (K.minNonfaces (Cx.full N)) ≤ N / (r - 1) - d :=
  familyChromatic_le (familyColorable_minNonfaces_of_tail_face_div K hr hdiv htail)

/-- The greedy coloring in Remark 4.10 of arXiv:1607.01003 with an arbitrary finite
hitting set. Enumerate that set and group its labels into blocks of `r - 1`. -/
theorem familyColorable_of_meets_finset {α : Type*} [DecidableEq α]
    {F : Set (Finset α)} (hr : 2 ≤ r) (S : Finset α) (hS : S.card ≤ (r - 1) * k)
    (hF : ∀ σ ∈ F, ∃ v ∈ σ, v ∈ S) : FamilyColorable r k F := by
  classical
  have hpos : 0 < r - 1 := by omega
  let pick (s : Finset α) (hs : s ∈ F) : S :=
    ⟨Classical.choose (hF s hs), (Classical.choose_spec (hF s hs)).2⟩
  have hpick (s : Finset α) (hs : s ∈ F) : (pick s hs).val ∈ s :=
    (Classical.choose_spec (hF s hs)).1
  let c (s : Finset α) : ℕ :=
    if hs : s ∈ F then (S.equivFin (pick s hs)).val / (r - 1) else 0
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    simp only [c, dite_eq_left hs]
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    exact (S.equivFin (pick s hs)).isLt.trans_le (by simpa [Nat.mul_comm] using hS)
  · intro σ hσ hd
    by_contra hmono
    have heq (i j : Fin r) : c (σ i) = c (σ j) := by
      by_contra h
      exact hmono ⟨i, j, h⟩
    let v (i : Fin r) : S := pick (σ i) (hσ i)
    have hv (i : Fin r) : (v i).val ∈ σ i := hpick (σ i) (hσ i)
    have hvinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hd i j hne) (hv i) (by simpa only [hij] using hv j)
    let label (i : Fin r) := S.equivFin (v i)
    let rem (i : Fin r) : Fin (r - 1) := ⟨(label i).val % (r - 1), Nat.mod_lt _ hpos⟩
    have hrem : Function.Injective rem := by
      intro i j hij
      apply hvinj
      apply S.equivFin.injective
      apply Fin.ext
      have hm : (label i).val % (r - 1) = (label j).val % (r - 1) :=
        congrArg Fin.val hij
      have hq : (label i).val / (r - 1) = (label j).val / (r - 1) := by
        simpa [label, v, c, hσ] using heq i j
      have hi := Nat.mod_add_div (label i).val (r - 1)
      have hj := Nat.mod_add_div (label j).val (r - 1)
      rw [hm, hq] at hi
      exact hi.symm.trans hj
    have hbound := Fintype.card_le_of_injective rem hrem
    simp only [Fintype.card_fin] at hbound
    omega

/-- The complement of a face meets every minimal nonface. Grouping its vertices
into `k` blocks gives the greedy bound of Remark 4.10 of arXiv:1607.01003. -/
theorem familyColorable_minNonfaces_of_face (K : Cx N) (hr : 2 ≤ r)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces)
    (hcard : N + 1 ≤ σ.card + (r - 1) * k) :
    FamilyColorable r k (K.minNonfaces (Cx.full N)) := by
  classical
  apply familyColorable_of_meets_finset hr σᶜ
  · simp only [card_compl, Fintype.card_fin]
    omega
  · intro τ hτ
    by_contra h
    apply hτ.2.1
    apply K.down_closed _ hσ τ _ (Cx.nonempty_of_mem_minNonfaces hτ)
    intro v hv
    by_contra hvσ
    exact h ⟨v, hv, mem_compl.mpr hvσ⟩

/-- Remark 4.10 of arXiv:1607.01003: a face of dimension at least `(r - 1) * d`
gives the greedy coloring without a condition on the vertex labels. -/
theorem familyColorable_minNonfaces_of_large_face_div (K : Cx N) (hr : 2 ≤ r)
    (hdiv : r - 1 ∣ N) (hface : ∃ σ ∈ K.faces, (r - 1) * d + 1 ≤ σ.card) :
    FamilyColorable r (N / (r - 1) - d) (K.minNonfaces (Cx.full N)) := by
  obtain ⟨σ, hσ, hcard⟩ := hface
  apply familyColorable_minNonfaces_of_face K hr hσ
  have hle : (r - 1) * d ≤ N := by
    have hbound := card_le_univ σ
    simp only [Fintype.card_fin] at hbound
    omega
  have heq : (r - 1) * (N / (r - 1) - d) = N - (r - 1) * d := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdiv]
  rw [heq]
  omega

/-- The label-independent chromatic bound of Remark 4.10 of arXiv:1607.01003. -/
theorem familyChromatic_minNonfaces_le_of_large_face_div (K : Cx N) (hr : 2 ≤ r)
    (hdiv : r - 1 ∣ N) (hface : ∃ σ ∈ K.faces, (r - 1) * d + 1 ≤ σ.card) :
    familyChromatic r (K.minNonfaces (Cx.full N)) ≤ N / (r - 1) - d :=
  familyChromatic_le (familyColorable_minNonfaces_of_large_face_div K hr hdiv hface)

end TopComb
