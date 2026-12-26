module

public import TopComb.SimplicialPolytopes.StableGrowth

/-!
# The numerical form of Macaulay's theorem

* `TopComb.SimplicialPolytopes.IsCompressed`: a set `M` of monomials is **compressed** if its
  elements of each degree are an initial segment of the colexicographic order. In this order one
  compares the exponents of the last variable in which two monomials differ.
* `TopComb.SimplicialPolytopes.isMSequence_iff`: **Macaulay's theorem**: a sequence `g` of natural
  numbers is an M-sequence if and only if `g_0 = 1` and `g_{i+1} ≤ g_i^{<i>}` for all `i ≥ 1`.
* `TopComb.SimplicialPolytopes.exists_isCompressed`: each M-sequence `g` counts the elements of a
  compressed order ideal of monomials in `g_1` variables.
* `TopComb.SimplicialPolytopes.finrank_le_pseudopower`: the growth of the Hilbert function of a
  quotient of a polynomial ring.

The theorem is due to F. S. Macaulay, *Some properties of enumeration in the theory of modular
systems*, Proc. London Math. Soc. 26 (1927), 531–555.
-/

@[expose] public section

open Finset TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

variable {r : ℕ}

/-! ### Initial segments of the colexicographic order -/

/-- A set of monomials is **compressed** if it contains with each monomial `m` all monomials of the
same degree that are smaller in the colexicographic order. -/
def IsCompressed (M : Set (Fin r →₀ ℕ)) : Prop :=
  ∀ m ∈ M, ∀ n : Fin r →₀ ℕ, n.degree = m.degree → toColex n < toColex m → n ∈ M

/-- An initial segment of the monomials of degree `i` in the colexicographic order. -/
structure IsInitial (A : Finset (Fin r →₀ ℕ)) (i : ℕ) : Prop where
  degree_eq : ∀ u ∈ A, u.degree = i
  mem_of_lt : ∀ u ∈ A, ∀ w : Fin r →₀ ℕ, w.degree = i → toColex w < toColex u → w ∈ A

theorem toColex_add_lt {w w' : Fin r →₀ ℕ} (h : toColex w' < toColex w) (c : Fin r →₀ ℕ) :
    toColex (w' + c) < toColex (w + c) := by
  rw [toColex_add, toColex_add]
  exact add_lt_add_left h _

theorem toColex_add_single_lt {a b : Fin r} (hab : a < b) (w : Fin r →₀ ℕ) :
    toColex (w + Finsupp.single a 1) < toColex (w + Finsupp.single b 1) := by
  rw [toColex_add, toColex_add]
  exact add_lt_add_right (Finsupp.Colex.single_lt_iff.mpr hab) _

/-- Compressed sets are strongly stable. -/
theorem IsCompressed.isStronglyStable {M : Set (Fin r →₀ ℕ)} (h : IsCompressed M) :
    IsStronglyStable M := by
  intro m hm a b hab hb
  obtain ⟨w, rfl⟩ := exists_eq_add_single hb
  rw [add_tsub_cancel_right]
  refine h _ hm _ ?_ (toColex_add_single_lt hab w)
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]

namespace IsInitial

variable {A B : Finset (Fin r →₀ ℕ)} {i : ℕ}

theorem quotientBy (h : IsInitial A (i + 1)) (v : Fin r) : IsInitial (quotientBy A v) i where
  degree_eq w hw := by
    have := h.degree_eq _ (mem_quotientBy.mp hw)
    rw [map_add, Finsupp.degree_single] at this
    omega
  mem_of_lt u hu w hw hlt := by
    rw [mem_quotientBy] at hu ⊢
    refine h.mem_of_lt _ hu _ ?_ (toColex_add_lt hlt _)
    rw [map_add, Finsupp.degree_single, hw]

/-- Two initial segments in the same degree are comparable. -/
theorem subset_of_card_le (hA : IsInitial A i) (hB : IsInitial B i) (h : A.card ≤ B.card) :
    A ⊆ B := by
  by_contra hne
  obtain ⟨a, ha, haB⟩ := not_subset.mp hne
  have h1 : B ⊆ A := fun b hb => by
    rcases lt_trichotomy (toColex b) (toColex a) with h1 | h1 | h1
    · exact hA.mem_of_lt a ha b (hB.degree_eq b hb) h1
    · rwa [toColex_inj.mp h1]
    · exact absurd (hB.mem_of_lt b hb a (hA.degree_eq a ha) h1) haB
  exact absurd (card_lt_card ⟨h1, hne⟩) (not_lt.mpr h)

/-- The quotient by the first variable contains the quotients by the other variables. -/
theorem quotientBy_subset (h : IsInitial A (i + 1)) {v₀ v : Fin r} (hv : v₀ ≤ v) :
    SimplicialPolytopes.quotientBy A v ⊆ SimplicialPolytopes.quotientBy A v₀ := by
  rcases hv.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  · intro w hw
    rw [mem_quotientBy] at hw ⊢
    refine h.mem_of_lt _ hw _ ?_ (toColex_add_single_lt hlt w)
    have := h.degree_eq _ hw
    rw [map_add, Finsupp.degree_single] at this ⊢
    exact this

end IsInitial

/-- The monomials of degree `i` in the first `n` variables. -/
noncomputable def monomialsBelow (r n i : ℕ) : Finset (Fin r →₀ ℕ) :=
  finsuppAntidiag (univ.filter fun v : Fin r => (v : ℕ) < n) i

theorem mem_monomialsBelow {n i : ℕ} {u : Fin r →₀ ℕ} :
    u ∈ monomialsBelow r n i ↔ u.degree = i ∧ ∀ v : Fin r, n ≤ v → u v = 0 := by
  rw [monomialsBelow, mem_finsuppAntidiag', Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _
    fun _ => rfl]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · by_contra h1
    have := (mem_filter.mp (h (Finsupp.mem_support_iff.mpr h1))).2
    omega
  · refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    by_contra h1
    exact Finsupp.mem_support_iff.mp hv (h v (not_lt.mp h1))

theorem card_monomialsBelow {n i : ℕ} (hn : n ≤ r) :
    (monomialsBelow r n i).card = (n + i - 1).choose i := by
  rw [monomialsBelow, card_finsuppAntidiag_nat_eq_multichoose, Nat.multichoose_eq,
    Fin.card_filter_val_lt, min_eq_right hn]

/-- **The multiples of the first variable in an initial segment.** With
`TopComb.SimplicialPolytopes.IsStableFrom.divisorBound_le` equality holds. -/
theorem card_quotientBy_le_divisorBound {A : Finset (Fin r →₀ ℕ)} {i : ℕ} (h : IsInitial A i)
    {v₀ : Fin r} (h0 : (v₀ : ℕ) = 0) : (quotientBy A v₀).card ≤ divisorBound i A.card := by
  induction i generalizing A with
  | zero =>
    refine le_of_eq_of_le (card_eq_zero.mpr (eq_empty_of_forall_notMem fun w hw => ?_))
      (Nat.zero_le _)
    have := h.degree_eq _ (mem_quotientBy.mp hw)
    rw [map_add, Finsupp.degree_single] at this
    omega
  | succ i ih =>
    rcases (univ.filter fun v : Fin r => ∃ u ∈ A, u v ≠ 0).eq_empty_or_nonempty with he | hne
    · refine le_of_eq_of_le (card_eq_zero.mpr (eq_empty_of_forall_notMem fun w hw => ?_))
        (Nat.zero_le _)
      exact notMem_empty v₀ (he ▸ mem_filter.mpr
        ⟨mem_univ _, _, mem_quotientBy.mp hw, by simp⟩)
    -- the last variable that occurs in `A`
    obtain ⟨n, hn, hmax⟩ := exists_max_image _ id hne
    obtain ⟨-, u₀, hu₀, hun⟩ := mem_filter.mp hn
    have hzero : ∀ u ∈ A, ∀ v, n < v → u v = 0 := fun u hu v hv => by
      by_contra h1
      exact absurd (hmax v (mem_filter.mpr ⟨mem_univ v, u, hu, h1⟩)) (not_le.mpr hv)
    set A₁ := quotientBy A n with hA₁
    have h1 : A.filter (fun u => u n = 0) = monomialsBelow r n (i + 1) := by
      ext u
      rw [mem_filter, mem_monomialsBelow]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h.degree_eq u h1, fun v hv => ?_⟩
        rcases hv.lt_or_eq with h3 | h3
        · exact hzero u h1 v (Fin.lt_def.mpr h3)
        · rwa [← Fin.ext h3]
      · rintro ⟨h1, h2⟩
        refine ⟨h.mem_of_lt u₀ hu₀ u h1 (Finsupp.Colex.lt_iff.mpr ⟨n, fun v hv => ?_, ?_⟩),
          h2 n le_rfl⟩
        · exact (h2 v (Fin.lt_def.mp hv).le).trans (hzero u₀ hu₀ v hv).symm
        · exact lt_of_eq_of_lt (h2 n le_rfl) (Nat.pos_of_ne_zero hun)
    have h2 : A₁ ⊆ monomialsBelow r (n + 1) i := fun w hw => by
      refine mem_monomialsBelow.mpr ⟨(h.quotientBy n).degree_eq w hw, fun v hv => ?_⟩
      have := hzero _ (mem_quotientBy.mp hw) v (Fin.lt_def.mpr hv)
      rw [Finsupp.add_apply] at this
      omega
    have h3 : A₁.card ≤ (n + i).choose i := by
      have := card_le_card h2
      rwa [card_monomialsBelow n.2, show (n : ℕ) + 1 + i - 1 = n + i by omega] at this
    have h4 : A.card = (n + i).choose (i + 1) + A₁.card := by
      rw [IsStableFrom.card_add_card A n, h1, card_monomialsBelow n.2.le, add_comm,
        show (n : ℕ) + (i + 1) - 1 = n + i by omega]
    by_cases hn0 : (n : ℕ) = 0
    · obtain rfl : n = v₀ := Fin.ext (hn0.trans h0.symm)
      have h5 : 0 < A₁.card := by
        obtain ⟨w, rfl⟩ := exists_eq_add_single hun
        exact card_pos.mpr ⟨w, mem_quotientBy.mpr hu₀⟩
      rw [hn0, zero_add, Nat.choose_self] at h3
      rw [h4, hn0, zero_add, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), zero_add,
        show A₁.card = 1 by omega]
      have := divisorBound_choose (r := i) (t := i + 1) (Nat.succ_ne_zero i)
      rw [Nat.choose_self, Nat.add_sub_cancel, Nat.choose_self] at this
      exact this.ge
    · rw [h4, divisorBound_add (by omega) h3, IsStableFrom.card_add_card (quotientBy A v₀) n,
        add_comm]
      refine Nat.add_le_add ?_ ?_
      · have h5 : (quotientBy A v₀).filter (fun u => u n = 0) ⊆ monomialsBelow r n i := by
          intro w hw
          obtain ⟨h6, h7⟩ := mem_filter.mp hw
          have h8 : w + Finsupp.single v₀ 1 ∈ A.filter fun u => u n = 0 := by
            refine mem_filter.mpr ⟨mem_quotientBy.mp h6, ?_⟩
            have hnv : n ≠ v₀ := fun h9 => hn0 (by rw [h9, h0])
            rw [Finsupp.add_apply, h7, Finsupp.single_eq_of_ne hnv, add_zero]
          rw [h1, mem_monomialsBelow] at h8
          refine mem_monomialsBelow.mpr ⟨(h.quotientBy v₀).degree_eq w h6, fun v hv => ?_⟩
          have := h8.2 v hv
          rw [Finsupp.add_apply] at this
          omega
        exact (card_le_card h5).trans (card_monomialsBelow n.2.le).le
      · refine le_trans (le_of_eq (congrArg card ?_)) (ih (h.quotientBy n))
        ext w
        rw [mem_quotientBy, mem_quotientBy, mem_quotientBy, mem_quotientBy, add_right_comm]

/-- For each `m` there is a set of the `m` smallest elements. -/
theorem exists_card_eq_of_le {α β : Type*} [LinearOrder β] (f : α → β) (S : Finset α)
    {m : ℕ} (hm : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ a ∈ T, ∀ b ∈ S, f b < f a → b ∈ T := by
  classical
  induction hS : S.card generalizing S with
  | zero => exact ⟨∅, empty_subset _, by rw [card_empty]; omega, fun a ha => absurd ha
      (notMem_empty a)⟩
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · exact ⟨S, Subset.rfl, rfl, fun _ _ b hb _ => hb⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image S f (card_pos.mp (by omega))
    have h1 : (S.erase x).card = n := by rw [card_erase_of_mem hx, hS, Nat.add_sub_cancel]
    obtain ⟨T, h2, h3, h4⟩ := ih (S.erase x) (by omega) h1
    refine ⟨T, h2.trans (erase_subset _ _), h3, fun a ha b hb hlt => h4 a ha b
      (mem_erase.mpr ⟨?_, hb⟩) hlt⟩
    rintro rfl
    exact absurd hlt (not_lt.mpr (hmax a (mem_erase.mp (h2 ha)).2))

theorem exists_isInitial {i m : ℕ} (hm : m ≤ (r + i - 1).choose i) :
    ∃ A : Finset (Fin r →₀ ℕ), IsInitial A i ∧ A.card = m := by
  obtain ⟨A, h1, h2, h3⟩ := exists_card_eq_of_le (fun u : Fin r →₀ ℕ => toColex u)
    (monomialsBelow r r i) (hm.trans (card_monomialsBelow le_rfl).ge)
  exact ⟨A, ⟨fun u hu => (mem_monomialsBelow.mp (h1 hu)).1, fun u hu w hw hlt =>
    h3 u hu w (mem_monomialsBelow.mpr ⟨hw, fun v hv => absurd v.2 (not_lt.mpr hv)⟩) hlt⟩, h2⟩

/-! ### Macaulay's theorem -/

section Macaulay

variable {g : ℕ → ℕ}

/-- The numerical conditions bound the sequence by the numbers of all monomials. -/
theorem le_choose_of_le_pseudopower (h0 : g 0 = 1)
    (hg : ∀ i, i ≠ 0 → g (i + 1) ≤ pseudopower i (g i)) (i : ℕ) :
    g i ≤ (g 1 + i - 1).choose i := by
  induction i with
  | zero => rw [h0, Nat.choose_zero_right]
  | succ i ih =>
    cases i with
    | zero => rw [zero_add, Nat.add_sub_cancel, Nat.choose_one_right]
    | succ i =>
      refine (hg (i + 1) (Nat.succ_ne_zero i)).trans ((pseudopower_mono _ ih).trans ?_)
      rw [show g 1 + (i + 1) - 1 = g 1 + i by omega, pseudopower_choose,
        show g 1 + (i + 1 + 1) - 1 = g 1 + i + 1 by omega]

/-- **The converse of Macaulay's inequality.** A sequence `g` with `g_0 = 1` and
`g_{i+1} ≤ g_i^{<i>}` for `i ≥ 1` counts the elements of a compressed order ideal of monomials in
`g_1` variables. -/
theorem exists_isCompressed_of_le_pseudopower (h0 : g 0 = 1)
    (hg : ∀ i, i ≠ 0 → g (i + 1) ≤ pseudopower i (g i)) :
    ∃ M : Set (Fin (g 1) →₀ ℕ), IsLowerSet M ∧ IsCompressed M ∧ 0 ∈ M ∧
      ∀ i, {m ∈ M | m.degree = i}.ncard = g i := by
  choose A hA hc using fun i => exists_isInitial (le_choose_of_le_pseudopower h0 hg i)
  refine ⟨{u | u ∈ A u.degree}, isLowerSet_of_forall_sub_single fun m v hm => ?_,
    fun m hm n hn hlt => ?_, ?_, fun i => ?_⟩
  · change m + Finsupp.single v 1 ∈ A (m + Finsupp.single v 1).degree at hm
    change m ∈ A m.degree
    rw [map_add, Finsupp.degree_single] at hm
    obtain ⟨i, hi⟩ : ∃ i, m.degree = i := ⟨_, rfl⟩
    rw [hi] at hm ⊢
    cases i with
    | zero =>
      obtain ⟨u, hu⟩ := card_pos.mp ((hc 0).trans h0 ▸ Nat.zero_lt_one)
      rwa [(Finsupp.degree_eq_zero_iff m).mp hi,
        ← (Finsupp.degree_eq_zero_iff u).mp ((hA 0).degree_eq u hu)]
    | succ i =>
      let v₀ : Fin (g 1) := ⟨0, by have := v.2; omega⟩
      have h1 := (hA (i + 2)).quotientBy_subset (v₀ := v₀) (v := v)
        (Fin.le_def.mpr (Nat.zero_le _)) (mem_quotientBy.mpr hm)
      refine ((hA (i + 2)).quotientBy v₀).subset_of_card_le (hA (i + 1)) ?_ h1
      refine (card_quotientBy_le_divisorBound (hA (i + 2)) (v₀ := v₀) rfl).trans ?_
      rw [hc, hc]
      exact divisorBound_le_iff.mpr (hg (i + 1) (Nat.succ_ne_zero i))
  · change n ∈ A n.degree
    rw [hn]
    exact (hA _).mem_of_lt m hm n hn hlt
  · change 0 ∈ A (0 : Fin (g 1) →₀ ℕ).degree
    obtain ⟨u, hu⟩ := card_pos.mp ((hc 0).trans h0 ▸ Nat.zero_lt_one)
    rwa [map_zero, ← (Finsupp.degree_eq_zero_iff u).mp ((hA 0).degree_eq u hu)]
  · rw [← hc i, ← Set.ncard_coe_finset]
    congr 1
    ext m
    constructor
    · rintro ⟨h1, rfl⟩
      exact h1
    · intro h1
      have h2 := (hA i).degree_eq m h1
      exact ⟨by change m ∈ A m.degree; rwa [h2], h2⟩

/-- **Macaulay's theorem.** A sequence `g_0, g_1, …` of natural numbers is an M-sequence, that is,
it counts the elements of each degree in an order ideal of monomials in finitely many variables, if
and only if `g_0 = 1` and `g_{i+1} ≤ g_i^{<i>}` for all `i ≥ 1`. -/
theorem isMSequence_iff :
    IsMSequence g ↔ g 0 = 1 ∧ ∀ i, i ≠ 0 → g (i + 1) ≤ pseudopower i (g i) := by
  classical
  constructor
  · intro h
    refine ⟨h.zero, fun i hi => ?_⟩
    obtain ⟨r, M, hM, -, hcard⟩ := h
    have hfin : {m ∈ M | m.degree ≤ i + 1}.Finite :=
      (Finsupp.finite_of_degree_le (i + 1)).subset fun m h => h.2
    have hlow : IsLowerSet (hfin.toFinset : Set (Fin r →₀ ℕ)) := by
      rw [Set.Finite.coe_toFinset]
      exact fun m m' hle h => ⟨hM hle h.1, (Finsupp.degree_mono hle).trans h.2⟩
    have hcount : ∀ j ≤ i + 1, (hfin.toFinset.filter fun m => m.degree = j).card = g j := by
      intro j hj
      rw [← hcard j, ← Set.ncard_coe_finset]
      congr 1
      ext m
      rw [mem_coe, mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hj⟩, h.2⟩⟩
    have := card_succ_le_pseudopower hlow hi
    rwa [hcount _ le_rfl, hcount _ (Nat.le_succ i)] at this
  · rintro ⟨h0, hg⟩
    obtain ⟨M, h1, -, h2, h3⟩ := exists_isCompressed_of_le_pseudopower h0 hg
    exact ⟨g 1, M, h1, h2, h3⟩

/-- Each M-sequence `g` counts the elements of a compressed order ideal of monomials in `g_1`
variables. -/
theorem exists_isCompressed (h : IsMSequence g) :
    ∃ M : Set (Fin (g 1) →₀ ℕ), IsLowerSet M ∧ IsCompressed M ∧ 0 ∈ M ∧
      ∀ i, {m ∈ M | m.degree = i}.ncard = g i :=
  let ⟨h0, h1⟩ := isMSequence_iff.mp h
  exists_isCompressed_of_le_pseudopower h0 h1

/-- **The growth of Hilbert functions** (F. S. Macaulay, 1927). Let `I` be an ideal of the
polynomial ring in finitely many variables over a field, and let `h_i` be the dimension of the image
of the space of homogeneous polynomials of degree `i` in the quotient by `I`. Then
`h_{i+1} ≤ h_i^{<i>}` for `i ≥ 1`. -/
theorem finrank_le_pseudopower {ι K : Type*} [Finite ι] [Field K] (I : Ideal (MvPolynomial ι K))
    {i : ℕ} (hi : i ≠ 0) :
    Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K (i + 1)).map
        (I.restrictScalars K).mkQ) ≤
      pseudopower i (Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K i).map
        (I.restrictScalars K).mkQ)) := by
  by_cases hI : I = ⊤
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    rw [hI, show (MvPolynomial.homogeneousSubmodule ι K (i + 1)).map
      ((⊤ : Ideal (MvPolynomial ι K)).restrictScalars K).mkQ = ⊥ from ?_, finrank_bot]
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, -, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
  · exact (isMSequence_iff.mp (isMSequence_finrank hI)).2 i hi

end Macaulay

end TopComb.SimplicialPolytopes
