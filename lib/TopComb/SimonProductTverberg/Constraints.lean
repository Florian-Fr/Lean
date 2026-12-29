module

public import TopComb.SimonProductTverberg.Dimensions
public import TopComb.Tverberg.AlmostEmbedding

@[expose] public section

/-!
# Dimension restrictions on rectangular Tverberg faces

Simon, arXiv:2608.02979v2, Theorem 1.9 for p = 2 and all the cases covered by
the mod-two polynomial criterion. The additional character in each factor is the
difference of the two skeleton weights.
-/

noncomputable section

open Set Finset MvPolynomial TopComb.Products TopComb.Examples

namespace TopComb.SimonProductTverberg

variable {k d : ℕ} {m : Fin k → ℕ}

/-- As HasFamily, but with an upper bound on each factor's face dimension. -/
def HasSmallFamily {n : Fin k → ℕ} {A : Fin k → Type}
    (q : Fin k → ℕ) (f : Ambient n → Fin d → ℝ) : Prop :=
  ∃ σ : ∀ i, A i → Finset (Fin (n i + 1)),
    (∀ i a, (σ i a).Nonempty ∧ (σ i a).card ≤ q i + 1) ∧
    (∀ i a b, a ≠ b → Disjoint (σ i a) (σ i b)) ∧
    ∃ y, ∀ a : (∀ i, A i), y ∈ f '' {x | ∀ i, x i ∈ face (σ i (a i))}

/-- A disjoint pair of supports in a simplex on m+3 vertices has one support of
cardinality at most floor((m+1)/2)+1. -/
private theorem small_support {m : ℕ} (x : Sphere (m+1)) :
    ∃ b : ZMod 2, (supp (binaryPoint x b)).card ≤ (m+1)/2+1 := by
  by_contra! h
  have hdisj := binaryPoint_disjoint x (show (0 : ZMod 2) ≠ 1 by decide)
  have hcard := Finset.card_le_univ (supp (binaryPoint x 0) ∪ supp (binaryPoint x 1))
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
  have h0 := h 0
  have h1 := h 1
  omega

/-- The additional character coordinate in the i-th factor for the skeleton constraint. -/
def constraintMap (x : ∀ i, Sphere (m i + 1)) (i : Fin k) : ℝ :=
  skelWeight ((m i + 1)/2) (binaryPoint (x i) 0) -
  skelWeight ((m i + 1)/2) (binaryPoint (x i) 1)

theorem continuous_constraintMap : Continuous (constraintMap (m := m)) :=
  continuous_pi fun i =>
    ((continuous_skelWeight _).comp ((continuous_binaryPoint _ _).comp (continuous_apply i))).sub
    ((continuous_skelWeight _).comp ((continuous_binaryPoint _ _).comp (continuous_apply i)))

theorem constraintMap_update_neg (x : ∀ i, Sphere (m i + 1)) (i j : Fin k) :
    constraintMap (Function.update x i (-x i)) j =
      (if i ∈ ({j} : Finset (Fin k)) then -1 else 1) * constraintMap x j := by
  by_cases h : j = i
  · subst j
    simp [constraintMap, binaryPoint_neg, show (1 : ZMod 2) + 1 = 0 from rfl]
  · simp [constraintMap, h, Ne.symm h]

theorem card_support_of_constraintMap_zero {x : ∀ i, Sphere (m i + 1)}
    (hx : constraintMap x = 0) (i : Fin k) (b : ZMod 2) :
    (supp (binaryPoint (x i) b)).card ≤ (m i + 1)/2 + 1 := by
  obtain ⟨c, hc⟩ := small_support (x i)
  have hz : skelWeight ((m i + 1)/2) (binaryPoint (x i) c) = 0 := skelWeight_eq_zero hc
  have he := sub_eq_zero.mp (congrFun hx i)
  change skelWeight ((m i + 1)/2) (binaryPoint (x i) 0) =
    skelWeight ((m i + 1)/2) (binaryPoint (x i) 1) at he
  have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hcases c with rfl | rfl
  · have h1 := he ▸ hz
    rcases hcases b with rfl | rfl
    · exact hc
    · exact card_supp_le_of_skelWeight_eq_zero (binaryPoint_mem _ _).1 h1
  · have h0 := he.symm ▸ hz
    rcases hcases b with rfl | rfl
    · exact card_supp_le_of_skelWeight_eq_zero (binaryPoint_mem _ _).1 h0
    · exact hc

/-- Theorem 1.9 for any dimension tuple certified by the binary criterion. A simplex
dimension m i + 1 is enlarged by one, and every face in factor i has dimension at most
floor((m i + 1)/2). -/
theorem BinaryCriterion.small_family (h : BinaryCriterion m d)
    (f : Ambient (fun i => (m i + 1) + 1) → Fin d → ℝ)
    (hf : ContinuousOn f (simplexProduct (fun i => (m i + 1) + 1))) :
    HasSmallFamily (A := fun _ => ZMod 2) (fun i => (m i + 1)/2) f := by
  have hFH : (Dickson.nonzeroForms k ^ d * ∏ j : Fin k,
      ∑ i ∈ ({j} : Finset (Fin k)), MvPolynomial.X i) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1 + 1)) := by
    simp only [Finset.sum_singleton]
    rw [show (∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) (ZMod 2))) =
      ∏ j : Fin k, MvPolynomial.X j ^ (fun _ : Fin k => 1) j by simp]
    rw [not_mem_span_mul_iff _ (fun i => m i + 1) (fun _ => 1) (show (fun _ : Fin k => 1) ≤ (fun i => m i + 1) from
      fun i => Nat.succ_pos _) ]
    change Dickson.nonzeroForms k ^ d ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1)) at h
    simpa using h
  obtain ⟨x, hFx, hGx⟩ := exists_zero_regular (fun i => m i + 1) (fun j => {j}) hFH
    (testMap f) constraintMap (continuous_testMap hf) continuous_constraintMap
    (sum_testMap f) (testMap_update_neg f) constraintMap_update_neg
  refine ⟨fun i b => supp (binaryPoint (x i) b), fun i b =>
    ⟨supp_nonempty_of_mem_Simplex (binaryPoint_mem _ _),
      card_support_of_constraintMap_zero hGx i b⟩,
    fun i a b hab => binaryPoint_disjoint (x i) hab,
    fun l => (2 ^ k : ℝ)⁻¹ * ∑ c, f (gridPoint x c) l, fun b => ?_⟩
  exact ⟨gridPoint x b, fun i => mem_face_supp (binaryPoint_mem _ _),
    funext fun l => sub_eq_zero.mp (congrFun (congrFun hFx l) b)⟩

end TopComb.SimonProductTverberg
