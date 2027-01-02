module

public import SqueezedShellings.Pushing

/-!
# Squeezed balls with a fixed beginning

Notations 4.1–4.3 of arXiv:2607.20717.

* `SqueezedShellings.tailFrom j a`: the set `F_{[2j+1, 2t]}`, and `SqueezedShellings.pre j a`: the
  set `F_{[1, 2j]}`. The length of the tuples is written as `t = s + j`.
* `SqueezedShellings.restrict s M I`: the antichain `I(M)`.
* `SqueezedShellings.idealFrom I k`, `SqueezedShellings.ballFrom I k`: the facets of the complex
  `B(I, k)`, and the complex.
* `SqueezedShellings.mem_idealFrom_restrict_iff`: a facet `F` belongs to `B(I)` if and only if
  `F_{[2j+1, 2t]}` belongs to `B(I(F_{[1, 2j]}), a_{2j} + 1)`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {s t j k : ℕ}

/-! ### Initial and final segments -/

/-- The set `F_{[2j+1, 2t]}` for `t = s + j`: the pairs of `a` except the first `j`. -/
def tailFrom (j : ℕ) (a : Fin (s + j) → ℕ) : Fin s → ℕ := fun q => a (q.addNat j)

/-- The set `F_{[1, 2j]}`: the vertices of the first `j` pairs. -/
def pre (j : ℕ) (a : Fin t → ℕ) : Finset ℕ :=
  (univ.filter fun q : Fin t × Bool => (q.1 : ℕ) < j).image (vertex a)

/-- The vertex `a_{2j}`, and zero for `j = 0`. -/
def lastVtx (j : ℕ) (a : Fin t → ℕ) : ℕ := (pre j a).sup id

theorem mem_pre {a : Fin t → ℕ} {v : ℕ} :
    v ∈ pre j a ↔ ∃ q : Fin t, (q : ℕ) < j ∧ (v = a q ∨ v = a q + 1) := by
  rw [pre, mem_image]
  constructor
  · rintro ⟨⟨q, s⟩, h, rfl⟩
    refine ⟨q, (mem_filter.1 h).2, ?_⟩
    cases s
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨q, h, rfl | rfl⟩
    · exact ⟨(q, false), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    · exact ⟨(q, true), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

theorem pre_congr {a b : Fin t → ℕ} (h : ∀ q : Fin t, (q : ℕ) < j → a q = b q) :
    pre j a = pre j b := by
  ext v
  rw [mem_pre, mem_pre]
  exact exists_congr fun q => and_congr_right fun hq => by rw [h q hq]

theorem pre_one (a : Fin (t + 1) → ℕ) : pre 1 a = {a 0, a 0 + 1} := by
  ext v
  rw [mem_pre, mem_insert, mem_singleton]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain rfl : q = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact h
  · exact fun h => ⟨0, Nat.one_pos, h⟩

/-- The set `F` is the union of `F_{[1, 2j]}` and `F_{[2j+1, 2t]}`. -/
theorem pre_union_facet_tailFrom (a : Fin (s + j) → ℕ) :
    pre j a ∪ facet (tailFrom j a) = facet a := by
  ext v
  rw [mem_union, mem_pre, mem_facet, mem_facet]
  constructor
  · rintro (⟨q, -, h⟩ | ⟨q, h⟩)
    · exact ⟨q, h⟩
    · exact ⟨_, h⟩
  · rintro ⟨q, h⟩
    by_cases hq : (q : ℕ) < j
    · exact .inl ⟨q, hq, h⟩
    · refine .inr ⟨⟨q - j, by omega⟩, ?_⟩
      rwa [show tailFrom j a ⟨q - j, by omega⟩ = a q from congrArg a (Fin.ext (by
        rw [Fin.val_addNat]; simp only; omega))]

theorem lastVtx_lt_iff {a : Fin t → ℕ} {v : ℕ} (hv : 0 < v) :
    lastVtx j a < v ↔ ∀ x ∈ pre j a, x < v := Finset.sup_lt_iff hv

theorem lastVtx_lt_tailFrom {a : Fin (s + j) → ℕ} (ha : IsAdmissible a) (q : Fin s) :
    lastVtx j a < tailFrom j a q := by
  refine (lastVtx_lt_iff (ha.one_le _)).2 fun x hx => ?_
  obtain ⟨p, hp, h⟩ := mem_pre.1 hx
  have := ha.isSpaced p (q.addNat j) (Fin.lt_def.2 (by rw [Fin.val_addNat]; omega))
  change x < a (q.addNat j)
  omega

theorem isAdmissible_tailFrom {a : Fin (s + j) → ℕ} (ha : IsAdmissible a) :
    IsAdmissible (tailFrom j a) :=
  ⟨fun p q h => ha.isSpaced _ _ (Fin.lt_def.2 (by
    rw [Fin.val_addNat, Fin.val_addNat]; exact Nat.add_lt_add_right (Fin.lt_def.1 h) j)),
    fun _ => ha.one_le _⟩

/-! ### The antichain `I(M)` -/

/-- The set `S_M(I)` of the sets `N` such that `max M < min N` and `M ∪ N ∈ 𝓕(I)`. The set `N` is
given by the tuple `c` of length `s`; in the paper, `M` has `2m` elements and `s = t - m`. -/
def extensions (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) : Set (Fin s → ℕ) :=
  {c | IsAdmissible c ∧ (∀ x ∈ M, ∀ y ∈ facet c, x < y) ∧ ∃ b ∈ ideal I, facet b = M ∪ facet c}

theorem finite_extensions (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) :
    (extensions s M I).Finite := by
  refine (Set.Finite.pi' fun _ => ((ideal I).biUnion facet).finite_toSet).subset ?_
  rintro c ⟨-, -, b, hb, h⟩ q
  exact mem_coe.2 (mem_biUnion.2 ⟨b, hb, h ▸ mem_union_right _ (left_mem_facet c q)⟩)

theorem finite_maximal_extensions (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) :
    {c | Maximal (· ∈ extensions s M I) c}.Finite :=
  (finite_extensions s M I).subset fun _ h => h.prop

/-- The **antichain `I(M)`**: the maximal elements of `S_M(I)` with respect to `≤_p`. -/
noncomputable def restrict (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) : Finset (Fin s → ℕ) :=
  (finite_maximal_extensions s M I).toFinset

theorem mem_restrict {M : Finset ℕ} {I : Finset (Fin t → ℕ)} {c : Fin s → ℕ} :
    c ∈ restrict s M I ↔ Maximal (· ∈ extensions s M I) c :=
  (finite_maximal_extensions s M I).mem_toFinset

theorem isAntichain_restrict (s : ℕ) (M : Finset ℕ) (I : Finset (Fin t → ℕ)) :
    IsAntichain (· ≤ ·) (restrict s M I : Set (Fin s → ℕ)) := fun _ hc _ hd hne hle =>
  hne (Maximal.eq_of_le (mem_restrict.1 (mem_coe.1 hc)) (mem_restrict.1 (mem_coe.1 hd)).prop hle)

/-- The tuple with the first `j` entries of `a`, followed by the entries of `c`. -/
def glue (j : ℕ) (a : Fin (s + j) → ℕ) (c : Fin s → ℕ) : Fin (s + j) → ℕ := fun q =>
  if h : (q : ℕ) < j then a q else c ⟨q - j, by omega⟩

theorem glue_addNat (a : Fin (s + j) → ℕ) (c : Fin s → ℕ) (q : Fin s) :
    glue j a c (q.addNat j) = c q := by
  rw [glue, dite_eq_right (by rw [Fin.val_addNat]; omega)]
  exact congrArg c (Fin.ext (by simp only [Fin.val_addNat]; omega))

theorem glue_of_lt (a : Fin (s + j) → ℕ) (c : Fin s → ℕ) {q : Fin (s + j)} (h : (q : ℕ) < j) :
    glue j a c q = a q := dite_eq_left h

theorem eq_glue_iff {a b : Fin (s + j) → ℕ} {c : Fin s → ℕ} :
    b = glue j a c ↔ (∀ q : Fin (s + j), (q : ℕ) < j → b q = a q) ∧ tailFrom j b = c := by
  constructor
  · rintro rfl
    exact ⟨fun q hq => glue_of_lt a c hq, funext fun q => glue_addNat a c q⟩
  · rintro ⟨h1, rfl⟩
    funext q
    by_cases hq : (q : ℕ) < j
    · rw [glue_of_lt _ _ hq, h1 q hq]
    · have h2 : q = Fin.addNat (⟨q - j, by omega⟩ : Fin s) j := Fin.ext (by
        rw [Fin.val_addNat]; simp only; omega)
      rw [h2, glue_addNat]
      rfl

theorem facet_glue (a : Fin (s + j) → ℕ) (c : Fin s → ℕ) :
    facet (glue j a c) = pre j a ∪ facet c := by
  rw [← pre_union_facet_tailFrom (glue j a c), (eq_glue_iff.1 rfl).2,
    pre_congr fun q hq => glue_of_lt a c hq]

theorem isAdmissible_glue {a : Fin (s + j) → ℕ} (ha : IsAdmissible a) {c : Fin s → ℕ}
    (hc : IsAdmissible c) (h : ∀ q, lastVtx j a < c q) : IsAdmissible (glue j a c) := by
  refine ⟨fun p q hpq => ?_, fun q => ?_⟩
  · have hpq := Fin.lt_def.1 hpq
    by_cases hq : (q : ℕ) < j
    · rw [glue_of_lt _ _ hq, glue_of_lt _ _ (hpq.trans hq)]
      exact ha.isSpaced p q (Fin.lt_def.2 hpq)
    · rw [glue, glue, dite_eq_right hq]
      split_ifs with hp
      · exact (lastVtx_lt_iff (hc.one_le _)).1 (h _) _ (mem_pre.2 ⟨p, hp, .inr rfl⟩)
      · exact hc.isSpaced _ _ (Fin.lt_def.2 (by simp only; omega))
  · rw [glue]
    split_ifs
    · exact ha.one_le q
    · exact hc.one_le _

variable {I J : Finset (Fin t → ℕ)}

theorem mem_extensions_pre_iff {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
    (ha : IsAdmissible a) {c : Fin s → ℕ} (hc : IsAdmissible c) (h : ∀ q, lastVtx j a < c q) :
    c ∈ extensions s (pre j a) I ↔ glue j a c ∈ ideal I := by
  have hg := isAdmissible_glue ha hc h
  constructor
  · rintro ⟨-, -, b, hb, hbe⟩
    rw [← facet_glue] at hbe
    exact ((isInitialSet_ideal I).isAdmissible b hb).isSpaced.eq_of_facet_subset hg.isSpaced
      hbe.subset ▸ hb
  · refine fun hb => ⟨hc, fun x hx y hy => ?_, _, hb, facet_glue a c⟩
    obtain ⟨q, hq⟩ := mem_facet.1 hy
    have := (lastVtx_lt_iff (hc.one_le q)).1 (h q) x hx
    omega

/-- The tuples of `𝓕(I(F_{[1, 2j]}))` with minimum greater than `a_{2j}`. -/
theorem mem_ideal_restrict_iff {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
    (ha : IsAdmissible a) {c : Fin s → ℕ} (hc : IsAdmissible c) (h : ∀ q, lastVtx j a < c q) :
    c ∈ ideal (restrict s (pre j a) I) ↔ glue j a c ∈ ideal I := by
  rw [← mem_extensions_pre_iff ha hc h]
  constructor
  · intro h1
    obtain ⟨-, d, hd, hle⟩ := mem_ideal.1 h1
    have hd := (mem_restrict.1 hd).prop
    have hd' := (mem_extensions_pre_iff ha hd.1 fun q => (h q).trans_le (hle q)).1 hd
    refine (mem_extensions_pre_iff ha hc h).2 ((isInitialSet_ideal I).mem_of_le _ hd' _
      (isAdmissible_glue ha hc h) fun q => ?_)
    rw [glue, glue]
    split_ifs
    · exact le_rfl
    · exact hle _
  · intro h1
    obtain ⟨d, hle, hd⟩ := (finite_extensions s (pre j a) I).exists_le_maximal h1
    exact mem_ideal.2 ⟨hc, d, mem_restrict.2 hd, hle⟩

theorem mem_ideal_sub_restrict_iff {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
    (ha : IsAdmissible a) {c : Fin s → ℕ} (hc : IsAdmissible c) (h : ∀ q, lastVtx j a < c q) :
    c ∈ ideal (sub (restrict s (pre j a) I)) ↔ glue j a (fun q => c q + 1) ∈ ideal I := by
  rw [ideal_sub, (isInitialSet_ideal _).mem_lowered_iff hc, raiseFrom_zero,
    mem_ideal_restrict_iff ha (raiseFrom_zero c ▸ hc.raiseFrom 0)
      fun q => (h q).trans (Nat.lt_succ_self _)]

/-! ### The complexes `B(I, k)` -/

/-- The facets of `B(I, k)`: the tuples of `𝓕(I)` with minimum at least `k`. -/
noncomputable def idealFrom (I : Finset (Fin t → ℕ)) (k : ℕ) : Finset (Fin t → ℕ) :=
  (ideal I).filter fun a => ∀ i, k ≤ a i

/-- The **complex `B(I, k)`** that is generated by the facets `F` of `B(I)` with `min F ≥ k`. -/
noncomputable def ballFrom (I : Finset (Fin t → ℕ)) (k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  ofFacetFinset ((idealFrom I k).image facet)

theorem mem_idealFrom {a : Fin t → ℕ} : a ∈ idealFrom I k ↔ a ∈ ideal I ∧ ∀ i, k ≤ a i :=
  mem_filter

/-- The equivalence `F ∈ B(I) ↔ F_{[2j+1, 2t]} ∈ B(I(F_{[1, 2j]}), a_{2j} + 1)`. It holds for every
facet `G` with `G_{[1, 2j]} = F_{[1, 2j]}`. -/
theorem mem_idealFrom_restrict_iff {I : Finset (Fin (s + j) → ℕ)} {a b : Fin (s + j) → ℕ}
    (hb : IsAdmissible b) (hab : ∀ q : Fin (s + j), (q : ℕ) < j → b q = a q) :
    tailFrom j b ∈ idealFrom (restrict s (pre j a) I) (lastVtx j a + 1) ↔ b ∈ ideal I := by
  have h1 := lastVtx_lt_tailFrom hb
  have h2 : lastVtx j a = lastVtx j b := by rw [lastVtx, lastVtx, pre_congr hab]
  rw [← pre_congr hab, h2, mem_idealFrom, mem_ideal_restrict_iff hb (isAdmissible_tailFrom hb) h1,
    ← eq_glue_iff.2 ⟨fun _ _ => rfl, rfl⟩]
  exact and_iff_left h1

/-- The set `F_{[2j+1, 2t]}` belongs to `B(I(F_{[1, 2j]}) - 1, a_{2j} + 1)` if and only if `𝓕(I)`
contains `F` with the vertices after `a_{2j}` raised by one. -/
theorem mem_idealFrom_sub_restrict_iff {I : Finset (Fin (s + j) → ℕ)} {a b : Fin (s + j) → ℕ}
    (hb : IsAdmissible b) (hab : ∀ q : Fin (s + j), (q : ℕ) < j → b q = a q) :
    tailFrom j b ∈ idealFrom (sub (restrict s (pre j a) I)) (lastVtx j a + 1) ↔
      raiseFrom j b ∈ ideal I := by
  have h1 := lastVtx_lt_tailFrom hb
  have h2 : lastVtx j a = lastVtx j b := by rw [lastVtx, lastVtx, pre_congr hab]
  have h3 : raiseFrom j b = glue j b fun q => tailFrom j b q + 1 := eq_glue_iff.2
    ⟨fun q hq => ite_eq_left hq, funext fun q => ite_eq_right (by rw [Fin.val_addNat]; omega)⟩
  rw [← pre_congr hab, h2, mem_idealFrom,
    mem_ideal_sub_restrict_iff hb (isAdmissible_tailFrom hb) h1, ← h3]
  exact and_iff_left h1

end SqueezedShellings
