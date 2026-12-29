module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Antichain
public import TopComb.PerfectGraphs.CliquePolytope
public import TopComb.PosetSorting.OrderPolytopeVolume
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic
import TopComb.ConvexVolume.TriangularMaps
import TopComb.PerfectGraphs.WeakPerfectGraphTheorem

/-!
# Chain polytopes

The chain polytope of a partial ordering `r` of a finite set `X` is the convex hull of the
characteristic vectors of the antichains. The comparability graph of `r` is the graph
`SimpleGraph.fromRel r`, in which two different elements are adjacent if they are comparable. Its
cliques are the chains, and its independent sets are the antichains.

* `TopComb.PosetSorting.mem_chainPolytope_iff`, `chainPolytope_eq_cliquePolytope`: the chain
  polytope consists of the points with nonnegative coordinates whose sums over chains are at most
  `1`.
* `TopComb.PosetSorting.isPerfectGraph_fromRel`: comparability graphs are perfect.
* `TopComb.PosetSorting.chainTransfer`: the transfer map subtracts from `x a` the largest coordinate
  `x b` with `b` below `a`. It is a bijection of `ℝ^X` that preserves the volume
  (`bijective_chainTransfer`, `measurePreserving_chainTransfer`), and it maps the order polytope
  onto the chain polytope (`image_chainTransfer`).
* `TopComb.PosetSorting.volume_chainPolytope_eq`, `volume_real_chainPolytope`: the chain polytope
  and the order polytope have the same volume, which is `e(r) / n!`.

Let `x` be a point of the order polytope and `y` its image. For `0 < t ≤ 1` the minimal elements of
the up-set `{t ≤ x}` form an antichain, and `y` is the mean of the characteristic vectors of these
antichains. This gives the description of the chain polytope by inequalities.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open Finset MeasureTheory

open TopComb.MatroidGeometry

open scoped Nat

namespace TopComb.PosetSorting

variable {X : Type*} {r : X → X → Prop} {x : X → ℝ} {a b : X}

/-- The chain polytope of the ordering `r`: the convex hull of the characteristic vectors of the
antichains. -/
noncomputable def chainPolytope (r : X → X → Prop) : Set (X → ℝ) :=
  familyPolytope {A | IsAntichain r A}

/-! ### The comparability graph -/

/-- The cliques of the comparability graph are the chains. -/
theorem isClique_fromRel_iff {K : Set X} : (SimpleGraph.fromRel r).IsClique K ↔ IsChain r K := by
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => forall_congr' fun hab => ?_
  simp [SimpleGraph.fromRel_adj, hab]

/-- The independent sets of the comparability graph are the antichains. -/
theorem isIndepSet_fromRel_iff {A : Set X} :
    (SimpleGraph.fromRel r).IsIndepSet A ↔ IsAntichain r A := by
  constructor
  · exact fun h a ha b hb hab h1 => h ha hb hab ⟨hab, Or.inl h1⟩
  · rintro h a ha b hb hab ⟨-, h1 | h1⟩
    · exact h ha hb hab h1
    · exact h hb ha hab.symm h1

/-- The chain polytope is the polytope of the independent sets of the comparability graph. -/
theorem chainPolytope_eq_independentSetPolytope (r : X → X → Prop) :
    chainPolytope r = independentSetPolytope (SimpleGraph.fromRel r) := by
  simp only [chainPolytope, independentSetPolytope, isIndepSet_fromRel_iff]

/-- The vertices of the chain polytope are the characteristic vectors of the antichains. -/
theorem extremePoints_chainPolytope (r : X → X → Prop) :
    (chainPolytope r).extremePoints ℝ = setVec '' {A | IsAntichain r A} :=
  extremePoints_familyPolytope _

/-! ### The transfer map -/

open Classical in
/-- The largest coordinate `x b` with `b` below `a` and `b ≠ a`; the number `0` is also admitted. -/
noncomputable def maxBelow (r : X → X → Prop) (x : X → ℝ) (a : X) : ℝ :=
  ⨆ b, if r b a ∧ b ≠ a then x b else 0

/-- **The transfer map** of R. P. Stanley from the order polytope to the chain polytope: the
coordinate `x a` is replaced by its difference to the largest coordinate `x b` with `b` below
`a`. -/
noncomputable def chainTransfer (r : X → X → Prop) (x : X → ℝ) : X → ℝ :=
  fun a => x a - maxBelow r x a

section Finite

variable [Finite X]

theorem maxBelow_nonneg : 0 ≤ maxBelow r x a := by
  classical
  have h := le_ciSup (Set.finite_range fun b => if r b a ∧ b ≠ a then x b else 0).bddAbove a
  simpa [maxBelow] using h

theorem le_maxBelow (hr : r b a) (hab : b ≠ a) : x b ≤ maxBelow r x a := by
  classical
  have h := le_ciSup (Set.finite_range fun b => if r b a ∧ b ≠ a then x b else 0).bddAbove b
  rwa [ite_eq_left ⟨hr, hab⟩] at h

theorem maxBelow_eq (r : X → X → Prop) (x : X → ℝ) (a : X) :
    maxBelow r x a = 0 ∨ ∃ b, r b a ∧ b ≠ a ∧ maxBelow r x a = x b := by
  classical
  have : Nonempty X := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun b => if r b a ∧ b ≠ a then x b else 0)
  by_cases h : r b a ∧ b ≠ a
  · exact Or.inr ⟨b, h.1, h.2, by rw [maxBelow, ← hb]; simp [h]⟩
  · exact Or.inl (by rw [maxBelow, ← hb]; simp [h])

theorem maxBelow_le (hx : x ∈ orderPolytope r) (a : X) : maxBelow r x a ≤ x a := by
  rcases maxBelow_eq r x a with h | ⟨b, h1, -, h⟩ <;> rw [h]
  exacts [(hx.1 a).1, hx.2 b a h1]

theorem measurable_maxBelow (r : X → X → Prop) (a : X) :
    Measurable fun x : X → ℝ => maxBelow r x a := by
  classical
  refine Measurable.iSup fun b => ?_
  by_cases h : r b a ∧ b ≠ a
  · simpa [h] using measurable_pi_apply b
  · simp [h]

end Finite

variable [Fintype X]

private theorem maxBelow_congr [IsPartialOrder X r] {x y : X → ℝ}
    (h : ∀ b, position r b < position r a → x b = y b) : maxBelow r x a = maxBelow r y a := by
  classical
  refine iSup_congr fun b => ?_
  by_cases hb : r b a ∧ b ≠ a
  · simp only [hb, ne_eq, not_false_eq_true, and_self, ite_true]
    exact h b (position_add_one_le hb.1 hb.2)
  · simp only [hb, ite_false]

omit [Fintype X] in
private theorem chainTransfer_eq (r : X → X → Prop) :
    chainTransfer r = fun (x : X → ℝ) a => x a + -maxBelow r x a := by
  ext x a
  exact sub_eq_add_neg _ _

/-- The transfer map is a bijection of the space `ℝ^X`. -/
theorem bijective_chainTransfer (r : X → X → Prop) [IsPartialOrder X r] :
    Function.Bijective (chainTransfer r) := by
  classical
  rw [chainTransfer_eq]
  exact bijective_add_of_rank_lt (ρ := position r) fun a x y h => congrArg _ (maxBelow_congr h)

/-- **The transfer map preserves the volume.** -/
theorem measurePreserving_chainTransfer (r : X → X → Prop) [IsPartialOrder X r] :
    MeasurePreserving (chainTransfer r) := by
  classical
  rw [chainTransfer_eq]
  exact measurePreserving_add_of_rank_lt (ρ := position r) (fun a => (measurable_maxBelow r a).neg)
    fun a x y h => congrArg _ (maxBelow_congr h)

private theorem rel_of_position_le [IsPartialOrder X r] (h : r a b ∨ r b a) (hab : a ≠ b)
    (hp : position r a ≤ position r b) : r a b := by
  refine h.resolve_right fun h1 => ?_
  have := position_add_one_le h1 hab.symm
  omega

private theorem sum_chainTransfer_le [IsPartialOrder X r] (x : X → ℝ) (K : Finset X)
    (hK : IsChain r (K : Set X)) :
    ∀ c, (∀ b ∈ K, r b c ∧ b ≠ c) → ∑ b ∈ K, chainTransfer r x b ≤ maxBelow r x c := by
  classical
  induction K using Finset.induction_on_max_value (position r) with
  | empty => exact fun c _ => by simpa using maxBelow_nonneg
  | insert a s ha hs ih =>
    intro c hc
    rw [sum_insert ha]
    have h1 := ih (hK.mono (by simp)) a fun b hb => by
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      exact ⟨rel_of_position_le (hK (by simp [hb]) (by simp) hba) hba (hs b hb), hba⟩
    obtain ⟨h2, h3⟩ := hc a (mem_insert_self a s)
    have h4 := le_maxBelow (x := x) h2 h3
    rw [chainTransfer]
    linarith

private theorem exists_chain [IsPartialOrder X r] (x : X → ℝ) (n : ℕ) :
    ∀ a, position r a ≤ n → ∃ K : Finset X, IsChain r (K : Set X) ∧ (∀ b ∈ K, r b a) ∧
      ∑ b ∈ K, chainTransfer r x b = x a := by
  classical
  induction n with
  | zero =>
    refine fun a ha => absurd (card_pos.2 ⟨a, ?_⟩) (Nat.not_lt.2 ha)
    rw [mem_filter_univ]
    exact refl_of r a
  | succ n ih =>
    intro a ha
    rcases maxBelow_eq r x a with h | ⟨b, hba, hne, h⟩
    · exact ⟨{a}, by simp, by simp [refl_of r a], by simp [chainTransfer, h]⟩
    · have h1 := position_add_one_le hba hne
      obtain ⟨K, hK, hKb, hsum⟩ := ih b (by omega)
      have haK : a ∉ K := fun h2 => hne (antisymm_of r hba (hKb a h2))
      refine ⟨insert a K, ?_, ?_, ?_⟩
      · rw [coe_insert]
        exact hK.insert fun c hc _ => Or.inr (trans_of r (hKb c hc) hba)
      · exact forall_mem_insert _ _ _ |>.2 ⟨refl_of r a, fun c hc => trans_of r (hKb c hc) hba⟩
      · rw [sum_insert haK, hsum, chainTransfer, h, sub_add_cancel]

/-- The transfer map takes a point into the polytope of the inequalities for chains if and only if
the point belongs to the order polytope. -/
theorem chainTransfer_mem_iff [IsPartialOrder X r] :
    chainTransfer r x ∈ cliquePolytope (SimpleGraph.fromRel r) ↔ x ∈ orderPolytope r := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    have h3 (a : X) : maxBelow r x a ≤ x a := sub_nonneg.1 (h1 a)
    refine ⟨fun a => ⟨maxBelow_nonneg.trans (h3 a), ?_⟩, fun a b hab => ?_⟩
    · obtain ⟨K, hK, -, hsum⟩ := exists_chain (r := r) x _ a le_rfl
      exact hsum ▸ h2 K (isClique_fromRel_iff.2 hK)
    · rcases eq_or_ne a b with rfl | hne
      · exact le_rfl
      · exact (le_maxBelow hab hne).trans (h3 b)
  · refine fun hx => ⟨fun a => sub_nonneg.2 (maxBelow_le hx a), fun K hK => ?_⟩
    rw [isClique_fromRel_iff] at hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a, ha, hmax⟩ := K.exists_max_image (position r) hne
    rw [← add_sum_erase K _ ha]
    have h1 := sum_chainTransfer_le x (K.erase a) (hK.mono (by simp)) a fun b hb => by
      obtain ⟨hba, hb⟩ := mem_erase.1 hb
      exact ⟨rel_of_position_le (hK hb ha hba) hba (hmax b hb), hba⟩
    have h2 := (hx.1 a).2
    rw [chainTransfer]
    linarith

private theorem chainTransfer_mem_chainPolytope (hx : x ∈ orderPolytope r) :
    chainTransfer r x ∈ chainPolytope r := by
  classical
  let f : ℝ → X → ℝ := fun t => setVec {a | t ∈ Set.Ioc (maxBelow r x a) (x a)}
  have hf (a : X) : (fun t => f t a) = (Set.Ioc (maxBelow r x a) (x a)).indicator 1 := by
    ext t
    simp [f, setVec, Set.indicator]
  have hsub (a : X) : Set.Ioc (maxBelow r x a) (x a) ⊆ Set.Ioc 0 1 :=
    Set.Ioc_subset_Ioc maxBelow_nonneg (hx.1 a).2
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hint (a : X) : Integrable (fun t => f t a) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [hf]
    exact (integrable_const 1).indicator measurableSet_Ioc
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, f t = chainTransfer r x := by
    ext a
    rw [eval_integral hint, hf, integral_indicator_one measurableSet_Ioc,
      measureReal_restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 (hsub a),
      Real.volume_real_Ioc_of_le (maxBelow_le hx a)]
    rfl
  rw [← h1]
  refine (convex_convexHull ℝ _).integral_mem ?_ (ae_of_all _ fun t => ?_)
    (Integrable.of_eval hint)
  · exact (isPolytope_familyPolytope _).isCompact.isClosed
  · refine setVec_mem_familyPolytope fun a ha b hb hab h2 => ?_
    exact ((le_maxBelow h2 hab).trans_lt hb.1).not_ge ha.2

/-- **The inequalities of the chain polytope**: it is the clique polytope of the comparability
graph. -/
theorem chainPolytope_eq_cliquePolytope (r : X → X → Prop) [IsPartialOrder X r] :
    chainPolytope r = cliquePolytope (SimpleGraph.fromRel r) := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rw [chainPolytope_eq_independentSetPolytope]
    exact independentSetPolytope_subset_cliquePolytope _
  · obtain ⟨x, rfl⟩ := (bijective_chainTransfer r).2 y
    exact chainTransfer_mem_chainPolytope (chainTransfer_mem_iff.1 hy)

/-- A point belongs to the chain polytope if and only if its coordinates are nonnegative and the sum
of the coordinates over each chain is at most `1`. -/
theorem mem_chainPolytope_iff [IsPartialOrder X r] :
    x ∈ chainPolytope r ↔
      (∀ a, 0 ≤ x a) ∧ ∀ K : Finset X, IsChain r (K : Set X) → ∑ a ∈ K, x a ≤ 1 := by
  rw [chainPolytope_eq_cliquePolytope]
  simp only [cliquePolytope, Set.mem_ofPred_eq, isClique_fromRel_iff]

/-- **Comparability graphs are perfect.** -/
theorem isPerfectGraph_fromRel (r : X → X → Prop) [IsPartialOrder X r] :
    IsPerfectGraph (SimpleGraph.fromRel r) := by
  refine ((isPerfectGraph_tfae (SimpleGraph.fromRel r)).out 4 1).1 ?_
  rw [← chainPolytope_eq_independentSetPolytope, chainPolytope_eq_cliquePolytope]

/-- The order polytope is the preimage of the chain polytope under the transfer map. -/
theorem preimage_chainTransfer (r : X → X → Prop) [IsPartialOrder X r] :
    chainTransfer r ⁻¹' chainPolytope r = orderPolytope r := by
  rw [chainPolytope_eq_cliquePolytope]
  exact Set.ext fun _ => chainTransfer_mem_iff

/-- The transfer map takes the order polytope onto the chain polytope. -/
theorem image_chainTransfer (r : X → X → Prop) [IsPartialOrder X r] :
    chainTransfer r '' orderPolytope r = chainPolytope r := by
  rw [← preimage_chainTransfer, Set.image_preimage_eq _ (bijective_chainTransfer r).2]

/-- **The chain polytope and the order polytope have the same volume.** This is a theorem of
R. P. Stanley. -/
theorem volume_chainPolytope_eq (r : X → X → Prop) [IsPartialOrder X r] :
    volume (chainPolytope r) = volume (orderPolytope r) := by
  have hm : MeasurableSet (chainPolytope r) :=
    (isPolytope_familyPolytope _).isCompact.isClosed.measurableSet
  rw [← preimage_chainTransfer r,
    (measurePreserving_chainTransfer r).measure_preimage hm.nullMeasurableSet]

/-- The volume of the chain polytope of a set of `n` elements is `e(r) / n!`, where `e(r)` is the
number of linear extensions of `r`. -/
theorem volume_real_chainPolytope (r : X → X → Prop) [IsPartialOrder X r] :
    volume.real (chainPolytope r) = #(linearExtensions r) / (Fintype.card X)! := by
  rw [measureReal_def, volume_chainPolytope_eq, ← measureReal_def, volume_orderPolytope]

end TopComb.PosetSorting
