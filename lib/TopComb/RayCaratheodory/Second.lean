module

public import TopComb.RayCaratheodory.Exchange

@[expose] public section

/-!
# A second covering simplex

If the initial simplex has all vertices essential, delete one vertex.
The remaining points form a basis with a positive combination opposite
to the deleted point. A complementary exchange either uses the other
point of the missing colour or replaces at least one basis vertex.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype κ] {b : κ → E} {l : κ → ℝ}

lemma split_sum {M : Type} [AddCommMonoid M] (f : κ → M) (j : κ) :
    ∑ i, f i = f j + ∑ i : {k // k ≠ j}, f i := by
  rw [← sum_subtype (univ.erase j) (fun i => by simp) f, add_sum_erase _ _ (mem_univ _)]

/-- Deleting one essential vertex leaves linearly independent vectors. -/
lemma deletion (aff : AffineIndependent ℝ b) (pos : ∀ i, 0 < l i)
    (one : ∑ i, l i = 1) (eq : ∑ i, l i • b i = 0) (j : κ) :
    LinearIndependent ℝ (fun i : {k // k ≠ j} => b i) := by
  refine Fintype.linearIndependent_iff.mpr fun u h i => ?_
  let g (k : κ) := if z : k ≠ j then u ⟨k, z⟩ else 0
  have dep : ∑ k, g k • b k = 0 := by
    rw [split_sum _ j]
    have hj : g j = 0 := by simp [g]
    have hu (k : {p // p ≠ j}) : g k = u k := by simp [g, k.2]
    simpa only [hj, hu, zero_smul, zero_add] using h
  let s := ∑ k, g k
  let v (k) := g k - s * l k
  have tot : ∑ k, v k = 0 := by
    simp only [v, sum_sub_distrib, ← mul_sum, one, mul_one, s, sub_self]
  have w : univ.weightedVSub b v = 0 := by
    rw [weightedVSub_eq_linear_combination _ tot]
    simp only [v, sub_smul, sum_sub_distrib, dep, mul_smul, ← smul_sum, eq, smul_zero, sub_zero]
  have vanish (k) := aff univ v tot w k (mem_univ k)
  have sj : s = 0 := by
    have a : s * l j = 0 := by simpa [v, g] using vanish j
    exact (mul_eq_zero.mp a).resolve_right (pos j).ne'
  simpa [v, g, sj, i.2] using vanish i

/-- Alternative choices within a pair of points at each colour. -/
def Another (b w : κ → E) : Prop :=
  ∃ f : κ → E, (∀ i, f i = b i ∨ f i = w i) ∧ f ≠ b ∧
    (0 : E) ∈ convexHull ℝ (Set.range f)

omit [Fintype κ] in
lemma extend_pair {j : κ} {w : κ → E} {g : {k // k ≠ j} → E} {a : E}
    (choices : ∀ i, g i = b i ∨ g i = w i) (choice : a = b j ∨ a = w j)
    (diff : a ≠ b j ∨ ∃ i, g i ≠ b i)
    (hit : (0 : E) ∈ convexHull ℝ (insert a (Set.range g))) : Another b w := by
  let f (i) := if h : i ≠ j then g ⟨i, h⟩ else a
  have fj : f j = a := by simp [f]
  have fg (i : {k // k ≠ j}) : f i = g i := by simp [f, i.2]
  refine ⟨f, fun i => ?_, ?_, convexHull_mono ?_ hit⟩
  · by_cases e : i = j
    · rwa [e, fj]
    · simpa [f, e] using choices ⟨i, e⟩
  · intro e
    rcases diff with u | ⟨i, u⟩
    · exact u (fj.symm.trans (congrFun e _))
    · exact u ((fg i).symm.trans (congrFun e _))
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨j, fj⟩
    · exact ⟨_, fg i⟩

lemma second_full [FiniteDimensional ℝ E] (count : Fintype.card κ = finrank ℝ E + 1)
    (aff : AffineIndependent ℝ b) (pos : ∀ i, 0 < l i)
    (one : ∑ i, l i = 1) (eq : ∑ i, l i • b i = 0)
    (w : κ → E) (ne : ∀ i, w i ≠ b i) : Another b w := by
  obtain ⟨j⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let J := {i : κ // i ≠ j}
  have dim : Fintype.card J = finrank ℝ E := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, count, Nat.add_sub_cancel]
  have : Nontrivial E := ⟨_, _, ne j⟩
  have : Nonempty J := Fintype.card_pos_iff.mp (by rw [dim]; exact Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank (deletion aff pos one eq j) dim
  have eb : ⇑B = fun i : J => b i :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  obtain ⟨g, choice, case1 | ⟨u, pu, eu, k, _, ek⟩⟩ :=
    exchange B (l := fun i => l i) (fun i => pos i) (fun i => w i) (w j)
  · rw [eb] at choice
    exact extend_pair choice (Or.inr rfl) (Or.inl (ne j)) case1
  · rw [eb] at choice eu
    refine extend_pair choice (Or.inl rfl) (Or.inr ⟨k, fun e => ne k (ek.symm.trans e)⟩)
      (hull_insert pu (pos j).le
        (add_pos_of_pos_of_nonneg (pos j) (sum_nonneg fun i _ => pu i)) ?_)
    rw [eu, add_comm]
    exact (split_sum (fun i => l i • b i) j).symm.trans eq

end TopComb.RayCaratheodory
