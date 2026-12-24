module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.Shelling.Matching
public import TopComb.Shelling.Realization

@[expose] public section

/-!
# The Euler characteristic of a shellable complex

In the alternating sum over the simplices of a complex the two simplices of a pair of a matching
cancel, so only the critical simplices contribute (`TopComb.PosetMatching.finsum_eq_critical`). For
a shelling, not necessarily pure, the critical simplices are the spanning simplices and one vertex.
So the reduced Euler characteristic is the sum of `(-1) ^ dim σ` over the spanning simplices `σ`:

* `TopComb.FaceLabeling.IsShelling.finsum_eq`, for posets of simplices;
* `TopComb.FaceLabeling.IsShelling.reducedEulerChar_eq`, for abstract simplicial complexes, and
  `TopComb.FaceLabeling.IsShelling.reducedTrispEulerChar_eq`, for nonsingular simplicial sets;
* `TopComb.FaceLabeling.IsShelling.ncard_spanning`: if all maximal simplices have dimension `d`, the
  number of the spanning simplices is `(-1) ^ d` times the reduced Euler characteristic;
* `TopComb.FaceLabeling.IsShelling.mu_bot_top_eq`: for the order complex of `P ∖ {⊥, ⊤}` the sum
  is the value `μ ⊥ ⊤` of the Möbius function, by P. Hall's theorem.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: remarks after Theorem 12.3,
  p. 213.
-/

universe u v w

open TauCeti.SetLike

namespace TopComb

/-- **Cancellation along a matching.** If the values of `f` at the two elements of each pair of a
matching on a finite poset are opposite, the sum of the values of `f` is the sum over the critical
elements. -/
theorem PosetMatching.finsum_eq_critical {P : Type u} [PartialOrder P] [Finite P]
    (M : PosetMatching P) {A : Type v} [AddCommGroup A] {f : P → A}
    (hf : ∀ a ∈ M.lower, f (M.up a) = - f a) : ∑ᶠ x, f x = ∑ᶠ x ∈ M.critical, f x := by
  have hu : (Set.univ : Set P) = (M.lower ∪ M.upper) ∪ M.critical := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    rcases M.mem_lower_or_upper_or_critical x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd : Disjoint (M.lower ∪ M.upper) M.critical := Set.disjoint_left.mpr fun _ hx h =>
    hx.elim h.1 h.2
  rw [← finsum_mem_univ, hu, finsum_mem_union hd (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union M.disjoint_lower_upper (Set.toFinite _) (Set.toFinite _), PosetMatching.upper,
    finsum_mem_image M.injOn_up, finsum_mem_congr rfl hf, finsum_mem_neg_distrib,
    add_neg_cancel, zero_add]
  exact Set.toFinite _

namespace FaceLabeling.IsShelling

section

variable {P : Type u} {V : Type v} [PartialOrder P] {L : FaceLabeling P V} {I : Type w}
  [LinearOrder I] [Finite I] [Nonempty I] {F : I → P} (hF : L.IsShelling F)

include hF

/-- **The Euler characteristic of a shellable complex**: the alternating sum over all simplices is
`1` plus the alternating sum over the spanning simplices. The sign of `σ` is `(-1) ^ (|σ| + 1)`,
which is `(-1) ^ dim σ`. -/
theorem finsum_eq : ∑ᶠ σ : P, (-1 : ℤ) ^ ((L.vert σ).card + 1) =
    1 + ∑ᶠ σ ∈ L.spanning F, (-1 : ℤ) ^ ((L.vert σ).card + 1) := by
  have := hF.finite
  obtain ⟨j₀, h₀⟩ := Finite.exists_min (id : I → I)
  obtain ⟨v, hv⟩ := L.vert_nonempty (F j₀)
  have hv' := Finset.singleton_subset_iff.mpr hv
  have hne := Finset.singleton_nonempty v
  have hc := faceOn_le hne hv'
  have hc' : (L.vert (L.faceOn (F j₀) {v} hne hv')).card = 1 := by
    rw [vert_faceOn, Finset.card_singleton]
  obtain ⟨M, -, hM⟩ := hF.exists_isAcyclic h₀ hc hc'
  rw [M.finsum_eq_critical fun a ha => ?_, hM, finsum_mem_insert _ (hF.notMem_spanning_of_le h₀ hc)
    (Set.toFinite _), hc']
  · rfl
  · rw [card_vert_of_covBy (M.covBy_up ha), pow_succ _ ((L.vert a).card + 1), mul_neg_one]

omit [Nonempty I] in
/-- If all maximal simplices have `d + 1` vertices, the alternating sum over the spanning simplices
is `(-1) ^ d` times their number. -/
theorem finsum_spanning_eq {d : ℕ} (hd : ∀ i, (L.vert (F i)).card = d + 1) :
    ∑ᶠ σ ∈ L.spanning F, (-1 : ℤ) ^ ((L.vert σ).card + 1) =
      (-1) ^ d * (L.spanning F).ncard := by
  have := hF.finite
  have h : ∀ σ ∈ L.spanning F, (-1 : ℤ) ^ ((L.vert σ).card + 1) = (-1) ^ d := by
    rintro _ ⟨i, -, rfl⟩
    rw [hd, pow_add, pow_add]
    ring
  rw [finsum_mem_congr rfl h, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

end

section

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {I : Type w} [LinearOrder I] [Finite I]
  [Nonempty I] {F : I → Face K} (hF : (faceLabeling K).IsShelling F)

include hF

/-- The reduced Euler characteristic of a shellable abstract simplicial complex is the alternating
sum over the spanning simplices. -/
theorem reducedEulerChar_eq : K.reducedEulerChar =
    ∑ᶠ σ ∈ (faceLabeling K).spanning F, (-1 : ℤ) ^ (σ.1.card + 1) := by
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]
  exact sub_eq_of_eq_add' hF.finsum_eq

/-- **Counting the spanning simplices.** If all facets of a shellable complex have dimension `d`,
the number of the spanning simplices is `(-1) ^ d` times the reduced Euler characteristic. -/
theorem ncard_spanning {d : ℕ} (hd : ∀ i, (F i).1.card = d + 1) :
    (((faceLabeling K).spanning F).ncard : ℤ) = (-1) ^ d * K.reducedEulerChar := by
  have h := hF.finsum_spanning_eq hd
  rw [hF.reducedEulerChar_eq, show ∑ᶠ σ ∈ (faceLabeling K).spanning F, (-1 : ℤ) ^ (σ.1.card + 1) =
    (-1) ^ d * ((faceLabeling K).spanning F).ncard from h, ← mul_assoc, ← mul_pow]
  simp

end

/-- The reduced Euler characteristic of a nonsingular simplicial set with a shelling, for instance
of the nerve of an acyclic category, is the alternating sum over the spanning simplices. -/
theorem reducedTrispEulerChar_eq {X : SSet.{u}} [X.Nonsingular] {I : Type w} [LinearOrder I]
    [Finite I] [Nonempty I] {F : I → X.N} (hF : (nFaceLabeling X).IsShelling F) :
    reducedTrispEulerChar X = ∑ᶠ σ ∈ (nFaceLabeling X).spanning F, (-1 : ℤ) ^ σ.dim := by
  have h := hF.finsum_eq
  have he : ∀ σ : X.N, (-1 : ℤ) ^ (((nFaceLabeling X).vert σ).card + 1) = (-1) ^ σ.dim :=
    fun σ => by
      rw [card_vert_nFaceLabeling, pow_add, pow_add]
      ring
  simp only [he] at h
  exact sub_eq_of_eq_add' h

/-- **Shellable posets and the Möbius function.** Let `P` be a finite poset with `⊥ ≠ ⊤` such that
the order complex of `P ∖ {⊥, ⊤}` is not empty and has a shelling, not necessarily pure. Then
`μ ⊥ ⊤` is the alternating sum over the spanning simplices. -/
theorem mu_bot_top_eq {P : Type u} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [BoundedOrder P] [Nontrivial P] {I : Type w} [LinearOrder I] [Finite I] [Nonempty I]
    {F : I → Face (TauCeti.AbstractSimplicialComplex.orderComplex
      {x : P // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex}
    (hF : (faceLabeling _).IsShelling F) : IncidenceAlgebra.mu ℤ (⊥ : P) ⊤ =
      ∑ᶠ σ ∈ (faceLabeling _).spanning F, (-1 : ℤ) ^ (σ.1.card + 1) :=
  (AcyclicCat.mu_bot_top_eq_reducedEulerChar ℤ).trans (Int.cast_id.trans
    ((AbstractSimplicialComplex.reducedEulerChar_def _).trans hF.reducedEulerChar_eq))

end FaceLabeling.IsShelling

end TopComb
