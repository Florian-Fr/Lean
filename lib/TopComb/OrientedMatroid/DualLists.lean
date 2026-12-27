module

public import TopComb.OrientedMatroid.DualPair
public import TopComb.OrientedMatroid.FiniteCheck
public import TopComb.OrientedMatroid.UnderlyingMatroid

/-!
# Oriented matroids from lists of circuits and cocircuits

Let `C` and `D` be lists of sign vectors on `Fin n`, given as lists of signs, and complete them by
the negatives of their elements. If the elements of `C` are orthogonal to those of `D` and the
supports have the painting property, then there is an oriented matroid whose covectors are the sign
vectors orthogonal to `C`. The function `dualCheck` tests these conditions, and the kernel can
evaluate it for small `n`. The painting property is tested by a recursion over the elements that
keeps only those sign vectors whose support is allowed.

## Main definitions

* `OrientedMatroid.listSign n l`: the sign vector on `Fin n` with the entries of the list `l`.
* `OrientedMatroid.signsOfCode n k`: a list of signs from the digits of a number in base three.
* `OrientedMatroid.listSet n C`: the sign vectors of the lists in `C` and their negatives.
* `OrientedMatroid.dualCheck n C D`: the Boolean check.

## Main results

* `OrientedMatroid.isDualPair_of_dualCheck`: lists that pass the check give a dual pair, hence an
  oriented matroid.
* `OrientedMatroid.eq_toOrientedMatroid`: an oriented matroid for which `C` consists of vectors and
  `D` of covectors is the oriented matroid of the pair.
* `OrientedMatroid.mem_covectors_listSet_iff`: membership in the covectors as a Boolean check.
* `OrientedMatroid.indep_restrict_of_check`, `OrientedMatroid.not_indep_restrict_of_check`,
  `OrientedMatroid.rank_restrict_of_check`: independent sets and the rank, also for the restriction
  to the first `m` elements.

## References

* G. J. Minty, *On the axiomatic foundations of the theories of directed linear graphs, electrical
  networks and network-programming*, J. Math. Mech. 15 (1966), 485–520.
-/

@[expose] public section

open Set TopComb.SignVector

namespace TopComb.OrientedMatroid

variable {n : ℕ} {C D : List (List SignType)}

/-- The sign vector on `Fin n` with the entries of the list `l`; missing entries are zero. -/
def listSign (n : ℕ) (l : List SignType) : Fin n → SignType := fun i => l.getD i 0

/-- The list of `n` signs with the code `k`: the digits of `k` in base three, beginning with the
last one, stand for the signs `0`, `1` and `-1`. -/
def signsOfCode : ℕ → ℕ → List SignType
  | 0, _ => []
  | n + 1, k => (if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1) :: signsOfCode n (k / 3)

/-- The sign vectors of the lists in `C`, together with their negatives. -/
def listSet (n : ℕ) (C : List (List SignType)) : Set (Fin n → SignType) :=
  {X | ∃ l ∈ C, X = listSign n l ∨ X = -listSign n l}

/-- The tails of the lists whose first entry is zero. -/
def zeroTails (C : List (List SignType)) : List (List SignType) :=
  (C.filter fun l => decide (l.getD 0 0 = 0)).map List.tail

/-- The tails of the lists whose first entry is not zero. -/
def nonzeroTails (C : List (List SignType)) : List (List SignType) :=
  (C.filter fun l => decide (l.getD 0 0 ≠ 0)).map List.tail

/-- The painting property for the element with the number `k`: for every set `A` of the other
elements there is a list in `C` that is not zero at `k` and vanishes outside `A` and `k`, or a list
in `D` that is not zero at `k` and vanishes on `A`. If `k` is at least `n`, there is no condition at
`k`. -/
def paintCheck : ℕ → ℕ → List (List SignType) → List (List SignType) → Bool
  | 0, _, C, D => !C.isEmpty || !D.isEmpty
  | n + 1, 0, C, D => paintCheck n n (nonzeroTails C) (nonzeroTails D)
  | n + 1, k + 1, C, D => paintCheck n k (C.map List.tail) (zeroTails D) &&
      paintCheck n k (zeroTails C) (D.map List.tail)

private theorem listSign_succ (l : List SignType) (i : Fin n) :
    listSign (n + 1) l i.succ = listSign n l.tail i := by
  cases l <;> simp [listSign]

private theorem listSign_zero (l : List SignType) : listSign (n + 1) l 0 = l.getD 0 0 := rfl

theorem paintCheck_spec : ∀ {n k : ℕ} {C D : List (List SignType)}, paintCheck n k C D = true →
    ∀ A : Set (Fin n),
      (∃ l ∈ C, ∀ g : Fin n, (g.1 = k → listSign n l g ≠ 0) ∧
        (g.1 ≠ k → g ∉ A → listSign n l g = 0)) ∨
      ∃ l ∈ D, ∀ g : Fin n, (g.1 = k → listSign n l g ≠ 0) ∧
        (g.1 ≠ k → g ∈ A → listSign n l g = 0)
  | 0, k, C, D, h, A => by
    rw [paintCheck, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem, List.isEmpty_eq_false_iff_exists_mem] at h
    exact h.imp (fun ⟨l, hl⟩ => ⟨l, hl, fun g => g.elim0⟩) fun ⟨l, hl⟩ => ⟨l, hl, fun g => g.elim0⟩
  | n + 1, 0, C, D, h, A => by
    have key : ∀ {C : List (List SignType)} {p : Fin n → Prop},
        (∃ l ∈ nonzeroTails C, ∀ g : Fin n, (g.1 = n → listSign n l g ≠ 0) ∧
          (g.1 ≠ n → p g → listSign n l g = 0)) →
        ∃ l ∈ C, listSign (n + 1) l 0 ≠ 0 ∧
          ∀ g : Fin n, p g → listSign (n + 1) l g.succ = 0 := by
      rintro C p ⟨_, hl', h⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      rw [List.mem_filter, decide_eq_true_iff] at hl
      exact ⟨l, hl.1, hl.2, fun g hg => (listSign_succ l g).trans ((h g).2 g.2.ne hg)⟩
    rw [paintCheck] at h
    refine (paintCheck_spec h (Fin.succ ⁻¹' A)).imp (fun h1 => ?_) fun h1 => ?_
    · obtain ⟨l, hl, h2, h3⟩ := key h1
      exact ⟨l, hl, Fin.cases ⟨fun _ => h2, fun h => absurd rfl h⟩ fun g =>
        ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ hg => h3 g hg⟩⟩
    · obtain ⟨l, hl, h2, h3⟩ := key h1
      exact ⟨l, hl, Fin.cases ⟨fun _ => h2, fun h => absurd rfl h⟩ fun g =>
        ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ hg => h3 g hg⟩⟩
  | n + 1, k + 1, C, D, h, A => by
    -- a list whose tail has the property, with a condition on the first entry
    have key : ∀ {C : List (List SignType)} {p : Fin (n + 1) → Prop} {l : List SignType},
        (p 0 → listSign (n + 1) l 0 = 0) →
        (∀ g : Fin n, (g.1 = k → listSign n l.tail g ≠ 0) ∧
          (g.1 ≠ k → p g.succ → listSign n l.tail g = 0)) →
        ∀ g : Fin (n + 1), (g.1 = k + 1 → listSign (n + 1) l g ≠ 0) ∧
          (g.1 ≠ k + 1 → p g → listSign (n + 1) l g = 0) := by
      intro C p l h0 h1
      refine Fin.cases ⟨fun h => absurd h (Nat.succ_ne_zero k).symm, fun _ => h0⟩ fun g => ?_
      rw [listSign_succ, Fin.val_succ]
      exact ⟨fun h => (h1 g).1 (Nat.succ_inj.1 h),
        fun h => (h1 g).2 fun h' => h (congrArg Nat.succ h')⟩
    have hz : ∀ {C : List (List SignType)} {l : List SignType}, l ∈ zeroTails C →
        ∃ l' ∈ C, listSign (n + 1) l' 0 = 0 ∧ l'.tail = l := by
      intro C l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      rw [List.mem_filter, decide_eq_true_iff] at hl'
      exact ⟨l', hl'.1, hl'.2, rfl⟩
    rw [paintCheck, Bool.and_eq_true] at h
    by_cases hA : (0 : Fin (n + 1)) ∈ A
    · refine (paintCheck_spec h.1 (Fin.succ ⁻¹' A)).imp ?_ ?_
      · rintro ⟨_, hl', h1⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact ⟨l, hl, key (C := C) (p := fun g => g ∉ A) (fun h => absurd hA h) h1⟩
      · rintro ⟨_, hl', h1⟩
        obtain ⟨l, hl, h0, rfl⟩ := hz hl'
        exact ⟨l, hl, key (C := C) (p := fun g => g ∈ A) (fun _ => h0) h1⟩
    · refine (paintCheck_spec h.2 (Fin.succ ⁻¹' A)).imp ?_ ?_
      · rintro ⟨_, hl', h1⟩
        obtain ⟨l, hl, h0, rfl⟩ := hz hl'
        exact ⟨l, hl, key (C := C) (p := fun g => g ∉ A) (fun _ => h0) h1⟩
      · rintro ⟨_, hl', h1⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact ⟨l, hl, key (C := C) (p := fun g => g ∈ A) (fun h => absurd h hA) h1⟩

/-- The Boolean check for lists of circuits and cocircuits: all lists have the length `n`, the lists
in `C` are orthogonal to those in `D`, and the painting property holds for every element. -/
def dualCheck (n : ℕ) (C D : List (List SignType)) : Bool :=
  (C ++ D).all (fun l => l.length == n) && C.all (fun c => D.all fun d => SignCheck.orth c d) &&
    (List.range n).all fun k => paintCheck n k C D

theorem ofFn_listSign {l : List SignType} (h : l.length = n) : List.ofFn (listSign n l) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [listSign, h2]

theorem neg_mem_listSet {X : Fin n → SignType} (h : X ∈ listSet n C) : -X ∈ listSet n C := by
  obtain ⟨l, hl, rfl | rfl⟩ := h
  · exact ⟨l, hl, Or.inr rfl⟩
  · exact ⟨l, hl, Or.inl (neg_neg _)⟩

/-- **Oriented matroids from lists**: lists that pass the check give a dual pair. -/
theorem isDualPair_of_dualCheck (h : dualCheck n C D = true) :
    IsDualPair (listSet n C) (listSet n D) := by
  simp only [dualCheck, Bool.and_eq_true, List.all_eq_true, List.mem_append, beq_iff_eq,
    List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨neg_mem_listSet, neg_mem_listSet, ?_, fun f A => ?_⟩
  · have h4 : ∀ c ∈ C, ∀ d ∈ D, listSign n c ⟂ₛ listSign n d := fun c hc d hd => by
      rw [← SignCheck.orth_ofFn, ofFn_listSign (h1 c (Or.inl hc)), ofFn_listSign (h1 d (Or.inr hd))]
      exact h2 c hc d hd
    rintro _ _ ⟨c, hc, rfl | rfl⟩ ⟨d, hd, rfl | rfl⟩
    · exact h4 c hc d hd
    · exact (h4 c hc d hd).neg_right
    · exact (h4 c hc d hd).neg_left
    · exact (h4 c hc d hd).neg_left.neg_right
  · refine (paintCheck_spec (h3 f f.2) A).imp ?_ ?_
    · rintro ⟨l, hl, h4⟩
      exact ⟨_, ⟨l, hl, Or.inl rfl⟩, (h4 f).1 rfl, fun g hg hgf =>
        (h4 g).2 (fun h => hgf (Fin.ext h)) hg⟩
    · rintro ⟨l, hl, h4⟩
      exact ⟨_, ⟨l, hl, Or.inl rfl⟩, (h4 f).1 rfl, fun g hg hgf =>
        (h4 g).2 (fun h => hgf (Fin.ext h)) hg⟩

/-- An oriented matroid is determined by a dual pair of vectors and covectors. -/
theorem eq_toOrientedMatroid {E : Type*} [Finite E] {M : OrientedMatroid E}
    {𝒞 𝒟 : Set (E → SignType)} (h : IsDualPair 𝒞 𝒟) (h𝒞 : 𝒞 ⊆ M.vectors) (h𝒟 : 𝒟 ⊆ M.covectors) :
    M = h.toOrientedMatroid := by
  refine OrientedMatroid.ext (Subset.antisymm (fun X hX Y hY => (h𝒞 hY X hX).symm) fun X hX => ?_)
  obtain ⟨Z, hZ, hZX⟩ := exists_mem_eqOn M.zero_mem M.comp_mem (X := X) finite_univ
    fun f _ hf => by
      obtain ⟨D, hD, h1, h2⟩ := h.exists_conforms_right hX hf
      exact ⟨D, h𝒟 hD, h2, fun g _ => or_iff_not_imp_left.2 (h1 g)⟩
  have h3 : Z = X := funext fun g => hZX g (mem_univ g)
  exact h3 ▸ hZ

/-- Orthogonality to the sign vectors of a list as a Boolean check. -/
theorem mem_orthogonal_listSet_iff (hC : ∀ l ∈ C, l.length = n) {X : Fin n → SignType} :
    X ∈ orthogonal (listSet n C) ↔ C.all (fun c => SignCheck.orth c (List.ofFn X)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    rw [← ofFn_listSign (hC c hc), SignCheck.orth_ofFn]
    exact h _ ⟨c, hc, Or.inl rfl⟩
  · rintro h _ ⟨c, hc, h1⟩
    have h2 := h c hc
    rw [← ofFn_listSign (hC c hc), SignCheck.orth_ofFn] at h2
    rcases h1 with rfl | rfl
    exacts [h2, h2.neg_left]

/-- Membership in the covectors of the oriented matroid of two lists as a Boolean check. -/
theorem mem_covectors_listSet_iff (h : dualCheck n C D = true) {X : Fin n → SignType} :
    X ∈ (isDualPair_of_dualCheck h).toOrientedMatroid.covectors ↔
      C.all (fun c => SignCheck.orth c (List.ofFn X)) = true := by
  refine mem_orthogonal_listSet_iff fun l hl => ?_
  simp only [dualCheck, Bool.and_eq_true, List.all_eq_true, List.mem_append, beq_iff_eq] at h
  exact h.1.1 l (Or.inl hl)

/-! ### Independent sets and the rank -/

/-- Some list is not zero at `a` and vanishes at the other elements of `I`. -/
def separateCheck (D : List (List SignType)) (I : List ℕ) (a : ℕ) : Bool :=
  D.any fun d => decide (d.getD a 0 ≠ 0) && I.all fun b => b == a || decide (d.getD b 0 = 0)

/-- Some list of length `n` is not zero at `a` and vanishes outside `I`. -/
def supportCheck (n : ℕ) (C : List (List SignType)) (I : List ℕ) (a : ℕ) : Bool :=
  C.any fun c => decide (c.getD a 0 ≠ 0) &&
    (List.range n).all fun b => I.contains b || decide (c.getD b 0 = 0)

variable {m : ℕ}

theorem indep_restrict_of_check (h : dualCheck n C D = true) (hm : m ≤ n) {I : List ℕ}
    (hI : I.all (separateCheck D I) = true) :
    ((isDualPair_of_dualCheck h).toOrientedMatroid.restrict (Fin.castLE hm)).Indep
      {i | i.1 ∈ I} := by
  intro a ha
  have h1 := List.all_eq_true.1 hI a.1 ha
  obtain ⟨d, hd, h2⟩ := List.any_eq_true.1 h1
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h2
  refine ⟨_, ⟨listSign n d, (isDualPair_of_dualCheck h).right_subset_covectors
    ⟨d, hd, Or.inl rfl⟩, rfl⟩, h2.1, fun b hb hba => ?_⟩
  have h3 := h2.2 b.1 hb
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff] at h3
  exact h3.resolve_left fun h' => hba (Fin.ext h')

private theorem mul_ne_zero_aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a * b = 1 ∨ a * b = -1 := by
  decide

/-- A list that vanishes outside `I` forces covectors that vanish on the other elements of `I` to
vanish at `a`. -/
theorem eq_zero_of_supportCheck (h : dualCheck n C D = true) {I : List ℕ} {a : Fin n}
    (hc : supportCheck n C I a = true) {X : Fin n → SignType}
    (hX : X ∈ (isDualPair_of_dualCheck h).toOrientedMatroid.covectors)
    (h0 : ∀ b : Fin n, b.1 ∈ I → b ≠ a → X b = 0) : X a = 0 := by
  obtain ⟨c, hc, h1⟩ := List.any_eq_true.1 hc
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h1
  have h2 : listSign n c ⟂ₛ X := hX _ ⟨c, hc, Or.inl rfl⟩
  have h3 : ∀ b, b ≠ a → listSign n c b * X b = 0 := fun b hb => by
    have h4 := h1.2 b.1 (List.mem_range.2 b.2)
    rw [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_iff] at h4
    rcases h4 with h4 | h4
    · rw [h0 b h4 hb, mul_zero]
    · rw [show listSign n c b = 0 from h4, zero_mul]
  by_contra hXa
  have h5 : ∀ s : SignType, s ≠ 0 → (∃ b, listSign n c b * X b = s) →
      listSign n c a * X a = s := by
    rintro s hs ⟨b, hb⟩
    by_cases hba : b = a
    · rwa [← hba]
    · exact absurd ((h3 b hba).symm.trans hb).symm hs
  rcases mul_ne_zero_aux _ _ h1.1 hXa with h6 | h6
  · exact absurd (h6.symm.trans (h5 (-1) (by decide) (h2.1 ⟨a, h6⟩))) (by decide)
  · exact absurd (h6.symm.trans (h5 1 (by decide) (h2.2 ⟨a, h6⟩))) (by decide)

theorem not_indep_restrict_of_check (h : dualCheck n C D = true) (hm : m ≤ n) {I : List ℕ}
    (hI : I.any (fun a => decide (a < m) && supportCheck n C I a) = true)
    (hlt : I.all (fun a => decide (a < m)) = true) :
    ¬((isDualPair_of_dualCheck h).toOrientedMatroid.restrict (Fin.castLE hm)).Indep
      {i | i.1 ∈ I} := by
  intro hind
  obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 hI
  rw [Bool.and_eq_true, decide_eq_true_iff] at h1
  obtain ⟨_, ⟨X, hX, rfl⟩, h2, h3⟩ := hind ⟨a, h1.1⟩ ha
  refine h2 (eq_zero_of_supportCheck h (a := Fin.castLE hm ⟨a, h1.1⟩) h1.2 hX fun b hb hba => ?_)
  have h4 := List.all_eq_true.1 hlt _ hb
  rw [decide_eq_true_iff] at h4
  exact h3 ⟨b.1, h4⟩ hb fun h' => hba (Fin.ext (congrArg Fin.val h' :))

theorem rank_restrict_of_check (h : dualCheck n C D = true) (hm : m ≤ n) {I : List ℕ}
    (hI : I.all (separateCheck D I) = true) (hnd : I.Nodup)
    (hlt : I.all (fun a => decide (a < m)) = true)
    (hsp : (List.range m).all (fun e => I.contains e || supportCheck n C (e :: I) e) = true) :
    ((isDualPair_of_dualCheck h).toOrientedMatroid.restrict (Fin.castLE hm)).rank = I.length := by
  set M := (isDualPair_of_dualCheck h).toOrientedMatroid.restrict (Fin.castLE hm) with hM
  have h1 : M.toMatroid.IsBase {i | i.1 ∈ I} := by
    refine Matroid.Indep.isBase_of_spanning (indep_restrict_of_check h hm hI) ?_
    rw [Matroid.spanning_iff_closure_eq, ground_toMatroid, eq_univ_iff_forall]
    intro e
    rw [mem_closure_toMatroid]
    rintro _ ⟨X, hX, rfl⟩ hX0
    have h2 := List.all_eq_true.1 hsp e.1 (List.mem_range.2 e.2)
    rw [Bool.or_eq_true, List.contains_iff_mem] at h2
    rcases h2 with h2 | h2
    · exact hX0 e h2
    · refine eq_zero_of_supportCheck h (a := Fin.castLE hm e) h2 hX fun b hb hbe => ?_
      rcases List.mem_cons.1 hb with hb | hb
      · exact absurd (Fin.ext hb) hbe
      · have h4 := List.all_eq_true.1 hlt _ hb
        rw [decide_eq_true_iff] at h4
        exact hX0 ⟨b.1, h4⟩ hb
  have h2 : {i : Fin m | i.1 ∈ I}.ncard = I.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← ncard_coe_finset,
      ← ncard_image_of_injective _ Fin.val_injective]
    congr 1
    ext a
    simp only [mem_image, mem_ofPred_eq, List.coe_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro ha
      have h4 := List.all_eq_true.1 hlt _ ha
      rw [decide_eq_true_iff] at h4
      exact ⟨⟨a, h4⟩, ha, rfl⟩
  have h3 := h1.encard_eq_eRank
  rw [← coe_rank, ← (toFinite _).cast_ncard_eq, h2] at h3
  exact_mod_cast h3.symm

end TopComb.OrientedMatroid
