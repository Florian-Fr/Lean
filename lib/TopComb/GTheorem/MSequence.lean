module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TopComb.AlgebraicShifting.GreedyBasis

/-!
# M-sequences and Macaulay's theorem on standard monomials

* `TopComb.GTheorem.IsMSequence`: a sequence `g_0, g_1, …` of natural numbers is an **M-sequence**
  if there is an order ideal of monomials in finitely many variables that contains `1` and has `g_i`
  elements of degree `i` for every `i`. Here an order ideal is a set that contains all divisors of
  its elements; exponents of monomials are elements of `Fin r →₀ ℕ`.
* `TopComb.GTheorem.IsMSequence.le_multichoose`: an M-sequence satisfies `g_i ≤ C(g_1 + i - 1, i)`.
* `TopComb.GTheorem.standardMonomials I`: the monomials that are not, modulo the ideal `I`, linear
  combinations of smaller monomials of the same degree.
* `TopComb.GTheorem.isMSequence_finrank`: **Macaulay's theorem**: the dimensions of the images of
  the spaces of homogeneous polynomials of degree `i` in the quotient by an ideal that does not
  contain `1` are an M-sequence (F. S. Macaulay, *Some properties of enumeration in the theory of
  modular systems*, Proc. London Math. Soc. 26 (1927), 531–555).
-/

@[expose] public section

open MvPolynomial Module

namespace TopComb.GTheorem

/-- A sequence of natural numbers is an **M-sequence** if its terms count the monomials of each
degree in an order ideal of monomials in finitely many variables that contains `1`. -/
def IsMSequence (g : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ) (M : Set (Fin r →₀ ℕ)), IsLowerSet M ∧ 0 ∈ M ∧ ∀ i, {m ∈ M | m.degree = i}.ncard = g i

/-- The variables may be indexed by any finite type. -/
theorem isMSequence_of_finite {ι : Type*} [Finite ι] {g : ℕ → ℕ} {M : Set (ι →₀ ℕ)}
    (h : IsLowerSet M) (h0 : 0 ∈ M) (hg : ∀ i, {m ∈ M | m.degree = i}.ncard = g i) :
    IsMSequence g := by
  let e := Finite.equivFin ι
  let E : (Fin (Nat.card ι) →₀ ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivCongrLeft e.symm
  have hE : ∀ m v, E m v = m (e v) := fun m v => rfl
  have hdeg : ∀ m, (E m).degree = m.degree := fun m => by
    have := Fintype.ofFinite ι
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Equiv.sum_comp e fun v => m v
  refine ⟨Nat.card ι, E ⁻¹' M, fun m m' hm h1 => h (fun v => hm (e v)) h1, ?_, fun i => ?_⟩
  · have : E 0 = 0 := Finsupp.ext fun v => rfl
    rwa [Set.mem_preimage, this]
  · rw [← hg i, ← Set.ncard_image_of_injective _ E.injective]
    congr 1
    ext m
    constructor
    · rintro ⟨m', ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, (hdeg m').trans h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨E.symm m, ⟨?_, ?_⟩, E.apply_symm_apply m⟩
      · rwa [Set.mem_preimage, E.apply_symm_apply]
      · rw [← hdeg, E.apply_symm_apply, h2]

/-- An M-sequence begins with `1`. -/
theorem IsMSequence.zero {g : ℕ → ℕ} (h : IsMSequence g) : g 0 = 1 := by
  obtain ⟨r, M, -, h0, hg⟩ := h
  rw [← hg 0, Set.ncard_eq_one]
  refine ⟨0, Set.ext fun m => ⟨fun hm => (Finsupp.degree_eq_zero_iff m).mp hm.2, ?_⟩⟩
  rintro rfl
  exact ⟨h0, map_zero _⟩

/-- An M-sequence that is cut off is an M-sequence. -/
theorem IsMSequence.truncate {g : ℕ → ℕ} (h : IsMSequence g) (n : ℕ) :
    IsMSequence fun i => if i ≤ n then g i else 0 := by
  obtain ⟨r, M, hM, h0, hg⟩ := h
  refine ⟨r, {m ∈ M | m.degree ≤ n}, fun m m' hm h1 => ⟨hM hm h1.1, ?_⟩, ⟨h0, by simp⟩, fun i => ?_⟩
  · exact (Finsupp.degree_mono hm).trans h1.2
  · dsimp only
    split_ifs with hi
    · rw [← hg i]
      congr 1
      ext m
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.le.trans hi⟩, h.2⟩
    · refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun m hm => hi ?_)).trans
        (Set.ncard_empty _)
      exact hm.2 ▸ hm.1.2

/-- The constant sequence `1` is an M-sequence. It counts the powers of one variable. -/
theorem isMSequence_one : IsMSequence fun _ => 1 := by
  refine ⟨1, Set.univ, isLowerSet_univ, Set.mem_univ _, fun i => Set.ncard_eq_one.mpr
    ⟨Finsupp.single 0 i, Set.ext fun m => ?_⟩⟩
  have h : m.degree = m 0 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
  constructor
  · rintro ⟨-, h1⟩
    refine Finsupp.ext fun v => ?_
    rw [Subsingleton.elim v 0, Finsupp.single_eq_same, ← h, h1]
  · rintro rfl
    exact ⟨Set.mem_univ _, by rw [h, Finsupp.single_eq_same]⟩

/-- An M-sequence satisfies `g_i ≤ C(g_1 + i - 1, i)`: only the `g_1` variables in the order ideal
occur in its elements. -/
theorem IsMSequence.le_multichoose {g : ℕ → ℕ} (h : IsMSequence g) (i : ℕ) :
    g i ≤ (g 1).multichoose i := by
  classical
  obtain ⟨r, M, hM, -, hg⟩ := h
  let S : Finset (Fin r) := Finset.univ.filter fun v => Finsupp.single v 1 ∈ M
  have hS : S.card = g 1 := by
    rw [← hg 1, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (Finsupp.single_left_injective (one_ne_zero (α := ℕ)))]
    congr 1
    ext m
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(Finset.mem_filter.mp hv).2, Finsupp.degree_single v 1⟩
    · rintro ⟨h1, h2⟩
      have h3 : m ≠ 0 := by
        rintro rfl
        exact zero_ne_one ((map_zero _).symm.trans h2)
      obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp h3
      obtain ⟨c, rfl⟩ := exists_add_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hv))
      rw [map_add, Finsupp.degree_single] at h2
      obtain rfl : c = 0 := (Finsupp.degree_eq_zero_iff c).mp (Nat.add_left_cancel h2)
      rw [add_zero] at h1 ⊢
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩, rfl⟩
  rw [← hg i, ← hS, ← Finset.card_finsuppAntidiag_nat_eq_multichoose, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun m hm => ?_) (Finset.finite_toSet _)
  have hsupp : m.support ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v,
    hM (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))) hm.1⟩
  refine Finset.mem_coe.mpr (Finset.mem_finsuppAntidiag.mpr ⟨?_, hsupp⟩)
  rw [← hm.2, Finsupp.degree_apply]
  exact (Finset.sum_subset hsupp fun v _ hv => Finsupp.notMem_support_iff.mp hv).symm

/-! ### Standard monomials -/

section Macaulay

variable {ι K : Type*} [LinearOrder ι] [Field K]

/-- The monomials that are not, modulo `I`, linear combinations of monomials of the same degree that
are smaller in the lexicographic order. -/
def standardMonomials (I : Ideal (MvPolynomial ι K)) : Set (ι →₀ ℕ) :=
  {m | monomial m (1 : K) ∉ I.restrictScalars K ⊔
    Submodule.span K ((fun m' => monomial m' (1 : K)) '' {m' | m'.degree = m.degree ∧
      toLex m' < toLex m})}

/-- The standard monomials are an order ideal. -/
theorem isLowerSet_standardMonomials (I : Ideal (MvPolynomial ι K)) :
    IsLowerSet (standardMonomials I) := by
  intro m m' hm hmem hm'
  refine hmem ?_
  obtain ⟨c, rfl⟩ := exists_add_of_le hm
  -- Multiply the representation of the smaller monomial by the monomial `c`.
  have h1 : (monomial (m' + c) (1 : K)) =
      LinearMap.mulLeft K (monomial c (1 : K)) (monomial m' (1 : K)) := by
    rw [LinearMap.mulLeft_apply, monomial_mul_monomial, mul_one, add_comm]
  have h2 : (I.restrictScalars K ⊔ Submodule.span K ((fun m' => monomial m' (1 : K)) ''
      {m'' | m''.degree = m'.degree ∧ toLex m'' < toLex m'})).map
        (LinearMap.mulLeft K (monomial c (1 : K))) ≤
      I.restrictScalars K ⊔ Submodule.span K ((fun m' => monomial m' (1 : K)) ''
        {m'' | m''.degree = (m' + c).degree ∧ toLex m'' < toLex (m' + c)}) := by
    rw [Submodule.map_sup, Submodule.map_span]
    refine sup_le_sup ?_ (Submodule.span_mono ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact I.mul_mem_left _ hp
    · rintro _ ⟨_, ⟨m'', ⟨h3, h4⟩, rfl⟩, rfl⟩
      refine ⟨m'' + c, ⟨by rw [map_add, map_add, h3], ?_⟩, ?_⟩
      · rw [toLex_add, toLex_add]
        exact add_lt_add_left h4 _
      · rw [LinearMap.mulLeft_apply, monomial_mul_monomial, mul_one, add_comm]
  rw [h1]
  exact h2 ⟨_, hm', rfl⟩

variable [Fintype ι]

/-- The number of standard monomials of degree `i` is the dimension of the image of the space of
homogeneous polynomials of degree `i` in the quotient by the ideal. -/
theorem ncard_standardMonomials (I : Ideal (MvPolynomial ι K)) (i : ℕ) :
    {m ∈ standardMonomials I | m.degree = i}.ncard =
      finrank K ((homogeneousSubmodule ι K i).map (I.restrictScalars K).mkQ) := by
  let S := {m : Lex (ι →₀ ℕ) // (ofLex m).degree = i}
  have hfin : Finite S := by
    have : {m : ι →₀ ℕ | m.degree = i}.Finite :=
      (Finsupp.finite_of_degree_le i).subset fun m hm => le_of_eq hm
    have := this.to_subtype
    let f : S → {m : ι →₀ ℕ | m.degree = i} := fun m => ⟨ofLex m.1, m.2⟩
    exact Finite.of_injective f fun a b h =>
      Subtype.ext (ofLex.injective (congrArg Subtype.val h))
  let v : S → MvPolynomial ι K := fun m => monomial (ofLex m.1) 1
  have hspan : homogeneousSubmodule ι K i = Submodule.span K (v '' Set.univ) := by
    refine le_antisymm (fun p hp => ?_) (Submodule.span_le.mpr ?_)
    · rw [p.as_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have h1 : (monomial m (p.coeff m) : MvPolynomial ι K) = p.coeff m • monomial m 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have h2 : m.degree = i := by
        by_contra hne
        exact mem_support_iff.mp hm (IsHomogeneous.coeff_eq_zero hp hne)
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨toLex m, h2⟩, Set.mem_univ _, rfl⟩)
    · rintro _ ⟨m, -, rfl⟩
      exact isHomogeneous_monomial 1 m.2
  rw [hspan, AlgebraicShifting.finrank_map_mkQ_span_eq_ncard isLowerSet_univ, Set.inter_univ,
    ← Set.ncard_image_of_injective _ (show Function.Injective fun m : S => ofLex m.1 from
      fun a b h => Subtype.ext (ofLex.injective h))]
  congr 1
  have key : ∀ m : S, (fun m' : ι →₀ ℕ => monomial m' (1 : K)) ''
      {m' | m'.degree = (ofLex m.1).degree ∧ toLex m' < m.1} = v '' {j | j < m} := by
    intro m
    ext p
    constructor
    · rintro ⟨m', ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨toLex m', h1.trans m.2⟩, h2, rfl⟩
    · rintro ⟨m', h1, rfl⟩
      exact ⟨ofLex m'.1, ⟨m'.2.trans m.2.symm, h1⟩, rfl⟩
  ext m
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨toLex m, h2⟩, ?_, rfl⟩
    rw [AlgebraicShifting.mem_greedySet, ← key]
    exact h1
  · rintro ⟨m, h1, rfl⟩
    rw [AlgebraicShifting.mem_greedySet, ← key] at h1
    exact ⟨h1, m.2⟩

end Macaulay

/-- **Macaulay's theorem** (F. S. Macaulay, 1927). Let `I` be an ideal of the polynomial ring in
finitely many variables over a field such that no nonzero constant is in `I`. The dimensions of the
images of the spaces of homogeneous polynomials of degree `i` in the quotient by `I` are an
M-sequence. -/
theorem isMSequence_finrank {ι K : Type*} [Finite ι] [Field K] {I : Ideal (MvPolynomial ι K)}
    (hI : I ≠ ⊤) : IsMSequence fun i =>
      finrank K ((homogeneousSubmodule ι K i).map (I.restrictScalars K).mkQ) := by
  have := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine isMSequence_of_finite (isLowerSet_standardMonomials I) ?_ fun i =>
    ncard_standardMonomials I i
  change monomial 0 (1 : K) ∉ _
  have h1 : {m' : ι →₀ ℕ | m'.degree = (0 : ι →₀ ℕ).degree ∧ toLex m' < toLex 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m hm => ?_
    have h0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (hm.1.trans (map_zero _))
    exact absurd (h0 ▸ hm.2) (lt_irrefl _)
  rw [h1, Set.image_empty, Submodule.span_empty, sup_bot_eq]
  exact fun h => hI ((Ideal.eq_top_iff_one I).mpr h)

end TopComb.GTheorem
