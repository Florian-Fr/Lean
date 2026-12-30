module

public import TopComb.Probability.RandomGraph.Spectral

/-!
# Common neighbors in a binomial random graph

For a fixed vertex set, each candidate for a common neighbor tests a disjoint set of
edges. The multiplicative Chernoff bound therefore applies to the number of successes.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology SimpleGraph
open scoped Classical

namespace TopComb.CliquePersistence
open RandomGraph

namespace Dense

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common neighborhood outside the given vertex set. -/
def pool (A : Finset V) (G : SimpleGraph V) : Finset V :=
  Aᶜ.filter fun v => ∀ a ∈ A, G.Adj v a

theorem mem_pool {A : Finset V} {G : SimpleGraph V} {v : V} :
    v ∈ pool A G ↔ v ∉ A ∧ ∀ a ∈ A, G.Adj v a := by
  simp [pool]

/-- The pairs tested by the candidate vertex. -/
def tests (A : Finset V) (v : V) : Finset (Sym2 V) :=
  A.image fun a => s(v, a)

omit [Fintype V] in
theorem tests_nd (A : Finset V) {v : V} (hv : v ∉ A) :
    ∀ e ∈ tests A v, ¬ e.IsDiag := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := mem_image.mp he
  simpa using fun h : v = s => hv (h ▸ hs)

theorem prob_candidate (p : unitInterval) (A : Finset V) {v : V} (hv : v ∉ A) :
    (inhomogeneousRandomMeasure V fun _ => p).real {G | ∀ a ∈ A, G.Adj v a} = (p : ℝ) ^ #A := by
  have hinj : Set.InjOn (fun a => s(v, a)) (A : Set V) := by
    intro a _ b _ h
    rcases (by simpa using h : a = b ∨ v = b ∧ a = v) with h | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have h := inhomogeneousRandomMeasure_cylinder (fun _ => p) (tests_nd A hv) (B := ∅)
    (by simp) (disjoint_empty_right _)
  have heq : {G : SimpleGraph V | ∀ a ∈ A, G.Adj v a} =
      {G | (∀ e ∈ tests A v, e ∈ G.edgeSet) ∧ ∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet} := by
    ext G
    simp [tests]
  rw [measureReal_def, heq, h, prod_empty, mul_one, tests, prod_image hinj, prod_const,
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 _)]

/-- The probability of having at most half the expected number of common neighbors. -/
theorem pool_lower_tail (p : unitInterval) (A : Finset V) :
    (G(V, p)).real {G | (#(pool A G) : ℝ) ≤ (#(Aᶜ) : ℝ) * (p : ℝ) ^ #A / 2} ≤
      Real.exp (-((#(Aᶜ) : ℝ) * (p : ℝ) ^ #A) / 8) := by
  let X (v : V) (G : SimpleGraph V) : ℝ := if ∀ a ∈ A, G.Adj v a then 1 else 0
  let μ := inhomogeneousRandomMeasure V fun _ => p
  have hd : Pairwise fun u v : ↥(Aᶜ : Finset V) => Disjoint (tests A u) (tests A v) := by
    intro u v huv
    apply Finset.disjoint_left.mpr
    intro e hu hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, he⟩ := mem_image.mp hv
    rcases (by simpa using he : (v : V) = u ∧ b = a ∨ (v : V) = a ∧ b = u) with h | h
    · exact huv (Subtype.ext h.1.symm)
    · exact (mem_compl.mp v.2) (h.1 ▸ ha)
  have hind : iIndepFun (fun v : ↥(Aᶜ : Finset V) => X v) μ := by
    have h := iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure
      (α := fun _ => ℝ) (fun _ => p) hd (fun v => tests_nd A (mem_compl.mp v.2))
      (fun v t => if ∀ a ∈ A, s((v : V), a) ∈ t then 1 else 0)
    convert h using 1
    funext v G
    have ht : ∀ a ∈ A, s((v : V), a) ∈ tests A v := fun a ha => mem_image_of_mem _ ha
    simp +contextual [X, ht]
  have hc := hind.measureReal_sum_le_one_sub_mul_le_exp (s := univ)
    (fun _ _ => (measurable_of_finite _).aemeasurable)
    (fun v _ => Eventually.of_forall fun G => by simp [X]; split <;> simp)
    (δ := 1 / 2) (by norm_num)
  have hm : ∀ v : ↥(Aᶜ : Finset V), ∫ G, X v G ∂μ = (p : ℝ) ^ #A := by
    intro v
    rw [← prob_candidate p A (mem_compl.mp v.2), ← integral_indicator_one
      (Set.toFinite _).measurableSet]
    simp [X, Set.indicator, μ]
  have hs : ∀ G, (∑ v : ↥(Aᶜ : Finset V), X v G) = (#(pool A G) : ℝ) := by
    intro G
    rw [← sum_subtype (Aᶜ) (fun _ => Iff.rfl) (fun v => X v G)]
    exact sum_boole _ _
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom V p]
  simp only [hm, hs, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hc
  rw [show ∀ x : ℝ, (1 - 1 / 2) * x = x / 2 by intro x; ring,
    show ∀ x : ℝ, -x * (1 / 2) ^ 2 / 2 = -x / 8 by intro x; ring] at hc
  exact hc

end Dense
end TopComb.CliquePersistence
