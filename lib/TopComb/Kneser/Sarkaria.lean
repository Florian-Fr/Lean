module

public import TopComb.Kneser.Family
public import TopComb.Kneser.Complex
public import TopComb.Tverberg.Constraints.Ambient

/-!
# Color constraints and Tverberg points

Lemma 4.4 and Theorem 4.5 of arXiv:1607.01003 relate a coloring of the minimal nonfaces to
intersection points of continuous maps. Avoiding one color class gives an unavoidable
subcomplex. The distance constraints for these subcomplexes prove the theorem for an arbitrary
ambient complex. The prime-power simplex case gives Sarkaria's theorem and Corollaries 4.6–4.7.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {r k d N : ℕ} {K L : Cx N}

/-- Colorability of the generalized Kneser hypergraph in Section 4 of arXiv:1607.01003. -/
def KGColorable (r k : ℕ) (K L : Cx N) : Prop :=
  FamilyColorable r k (K.minNonfaces L)

/-- Avoiding a family with no `r` pairwise disjoint members gives the unavoidable
subcomplex used in the proof of Lemma 4.4 of arXiv:1607.01003. -/
theorem Cx.unavoidable_avoid (L : Cx N) {S : Set (Finset (Fin (N + 1)))}
    (hS : NoDisjointFamily r S) : CxUnavoidable r L (L.avoid S) := by
  classical
  intro σ hσ hd
  by_contra h
  have hbad (i : Fin r) : ∃ τ ∈ S, τ ⊆ σ i := by
    by_contra hn
    apply h
    refine ⟨i, hσ i, ?_⟩
    intro τ hτ hsub
    exact hn ⟨τ, hτ, hsub⟩
  choose τ hτ hsub using hbad
  exact hS τ hτ (fun i j hij => (hd i j hij).mono (hsub i) (hsub j))

/-- Intersecting forbidden-family complexes amounts to avoiding the union of the families. -/
theorem Cx.interAll_avoid (L : Cx N) (C : Fin k → Set (Finset (Fin (N + 1)))) :
    L.interAll (fun i => L.avoid (C i)) = L.avoid (⋃ i, C i) := by
  apply Cx.eq_of_faces_eq
  ext σ
  constructor
  · rintro ⟨hσ, hC⟩
    refine ⟨hσ, ?_⟩
    intro τ hτ hsub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hτ
    exact (hC i).2 τ hi hsub
  · rintro ⟨hσ, hC⟩
    exact ⟨hσ, fun i => ⟨hσ, fun τ hτ => hC τ (Set.mem_iUnion.mpr ⟨i, hτ⟩)⟩⟩

private theorem colorClasses {α : Type*} {F : Set (Finset α)}
    (h : FamilyColorable r k F) :
    ∃ C : Fin k → Set (Finset α), (∀ i, NoDisjointFamily r (C i)) ∧ (⋃ i, C i) = F := by
  classical
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨fun i => {σ | σ ∈ F ∧ c σ = i.val}, ?_, ?_⟩
  · intro a σ hσ hd
    obtain ⟨i, j, hij⟩ := hp σ (fun i => (hσ i).1) hd
    exact hij ((hσ i).2.trans (hσ j).2.symm)
  · ext σ
    constructor
    · intro hσ
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
      exact hi.1
    · intro hσ
      exact Set.mem_iUnion.mpr ⟨⟨c σ, hc σ hσ⟩, hσ, rfl⟩

/-- The color-class subcomplexes in the proof of Theorem 4.5 of arXiv:1607.01003 are
unavoidable and their intersection is the prescribed subcomplex. -/
theorem exists_unavoidable_of_kgColorable (hKL : K.faces ⊆ L.faces)
    (hc : KGColorable r k K L) :
    ∃ A : Fin k → Cx N, (∀ i, CxUnavoidable r L (A i)) ∧ L.interAll A = K := by
  obtain ⟨C, hC, heq⟩ := colorClasses hc
  refine ⟨fun i => L.avoid (C i), fun i => L.unavoidable_avoid (hC i), ?_⟩
  rw [Cx.interAll_avoid, heq, Cx.avoid_minNonfaces hKL]

/-- Lemma 4.4 of arXiv:1607.01003: a proper coloring gives a continuous constraint map
whose equal values on disjoint supports force membership in the subcomplex. -/
theorem exists_kgConstraint (hKL : K.faces ⊆ L.faces) (hc : KGColorable r k K L) :
    ∃ C : (Fin (N + 1) → ℝ) → Fin k → ℝ, Continuous C ∧
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ L.space) →
        (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) →
        (∀ i j, C (x i) = C (x j)) → ∀ i, x i ∈ K.space := by
  obtain ⟨A, hA, heq⟩ := exists_unavoidable_of_kgColorable hKL hc
  simpa only [heq] using exists_unavoidableConstraint L A hA

/-- Theorem 4.5 of arXiv:1607.01003: a color constraint transfers the Tverberg property
from an ambient complex to a subcomplex, reducing the target dimension by the color count. -/
theorem exists_tverberg_of_kgColorable (hKL : K.faces ⊆ L.faces)
    (hL : TverbergCx r (d + k) L) (hc : KGColorable r k K L)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  obtain ⟨A, hA, heq⟩ := exists_unavoidable_of_kgColorable hKL hc
  have hf' : ContinuousOn f (L.interAll A).space := by simpa only [heq] using hf
  simpa only [heq] using exists_tverberg_of_unavoidable hL A hA f hf'

/-- Sarkaria's theorem in cover form, as a consequence of Theorem 4.5 and Corollary 4.6
of arXiv:1607.01003. The forbidden sets need only be covered by families with no `r`
pairwise disjoint members. -/
theorem sarkaria (hpp : IsPrimePow r) (hN : (r - 1) * (d + k + 1) ≤ N)
    (G : Set (Finset (Fin (N + 1)))) (C : Fin k → Set (Finset (Fin (N + 1))))
    (hC : ∀ i, NoDisjointFamily r (C i)) (hcov : G ⊆ ⋃ i, C i)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.ofMissing G).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (Cx.ofMissing G).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  let A : Fin k → Cx N := fun i => (Cx.full N).avoid (C i)
  have hA : ∀ i, CxUnavoidable r (Cx.full N) (A i) :=
    fun i => (Cx.full N).unavoidable_avoid (hC i)
  have hsub : ((Cx.full N).interAll A).faces ⊆ (Cx.ofMissing G).faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτ hτσ => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hτ)
    exact (hσ.2 i).2 τ hi hτσ
  have hL : TverbergCx r (d + k) (Cx.full N) :=
    tverbergCx_full_iff.mpr (tverbergAt_of_isPrimePow hpp hN)
  obtain ⟨σ, hσ, hd, hm⟩ := exists_tverberg_of_unavoidable hL A hA f
    (hf.mono (Cx.space_mono hsub))
  exact ⟨σ, fun i => hsub (hσ i), hd, hm⟩

/-- Corollary 4.6 of arXiv:1607.01003: the prime-power simplex form of the color constraint
theorem, including target dimension zero. -/
theorem exists_tverberg_of_kgColorable_simplex (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + k + 1) ≤ N) (K : Cx N)
    (hc : KGColorable r k K (Cx.full N))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  exists_tverberg_of_kgColorable K.faces_subset_full
    (tverbergCx_full_iff.mpr (tverbergAt_of_isPrimePow hpp hN)) hc f hf

/-- Corollary 4.7 of arXiv:1607.01003 in colorability form. -/
theorem not_kgColorable_of_noCoincidence (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1) ≤ N) (K : Cx N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) :
    ¬ KGColorable r (N / (r - 1) - d - 1) K (Cx.full N) := by
  have hr : 0 < r - 1 := by have := hpp.two_le; omega
  have hq : d + 1 ≤ N / (r - 1) :=
    (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hN)
  have heq : d + (N / (r - 1) - d - 1) + 1 = N / (r - 1) := by omega
  intro hc
  have hN' : (r - 1) * (d + (N / (r - 1) - d - 1) + 1) ≤ N := by
    rw [heq, Nat.mul_comm]
    exact Nat.div_mul_le_self N (r - 1)
  obtain ⟨σ, hσ, hd, hm⟩ := exists_tverberg_of_kgColorable_simplex hpp hN' K hc f hf
  exact hno σ hσ hd hm

/-- The chromatic-number lower bound in Corollary 4.7 of arXiv:1607.01003. -/
theorem le_familyChromatic_of_noCoincidence (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1) ≤ N) (K : Cx N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) :
    N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N)) := by
  have hr : 0 < r - 1 := by have := hpp.two_le; omega
  have hq : d + 1 ≤ N / (r - 1) :=
    (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hN)
  have hlt := (lt_familyChromatic_iff hpp.two_le
    (K.empty_not_mem_minNonfaces (Cx.full N))).mpr
      (not_kgColorable_of_noCoincidence hpp hN K f hf hno)
  omega

end TopComb
