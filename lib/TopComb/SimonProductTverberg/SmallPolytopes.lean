module

public import TopComb.SimonProductTverberg.Constraints
public import TopComb.SimonProductTverberg.Auxiliary
public import TopComb.Polytope.SimplexCoordinates

@[expose] public section

/-! # Transfer of dimension-restricted rectangular families to polytopes

Use Grünbaum simplex coordinates, whose inverse sends a point with a support of
cardinality q+1 to a point in a face of dimension at most q. Consistency of the
point grid is essential to the rectangular conclusion.
-/

noncomputable section

open Set Finset MvPolynomial TopComb.Products TopComb.Examples

namespace TopComb.SimonProductTverberg

variable {k d : ℕ} {n q : Fin k → ℕ} {A : Fin k → Type}

/-- Coincident rectangular grid points with disjoint supports of bounded cardinality. -/
def HasSmallPoints (q : Fin k → ℕ) (f : Ambient n → Fin d → ℝ) : Prop :=
  ∃ x : ∀ i, A i → Fin (n i + 1) → ℝ,
    (∀ i a, x i a ∈ Simplex (n i)) ∧
    (∀ i a, (supp (x i a)).card ≤ q i + 1) ∧
    (∀ i a b, a ≠ b → Disjoint (supp (x i a)) (supp (x i b))) ∧
    ∃ y, ∀ a : (∀ i, A i), f (fun i => x i (a i)) = y

theorem HasSmallPoints.hasSmallFamily {f : Ambient n → Fin d → ℝ}
    (h : HasSmallPoints (A := A) q f) : HasSmallFamily (A := A) q f := by
  obtain ⟨x, hx, hc, hd, y, hy⟩ := h
  exact ⟨fun i a => supp (x i a),
    fun i a => ⟨supp_nonempty_of_mem_Simplex (hx i a), hc i a⟩, hd, y,
    fun a => ⟨fun i => x i (a i), fun i => mem_face_supp (hx i (a i)), hy a⟩⟩

/-- Dimension-preserving transfer of any consistent simplex point-grid theorem
to a product of polytopes of the same dimensions. -/
theorem exists_small_polytope_family
    (h : ∀ f : Ambient n → Fin d → ℝ, ContinuousOn f (simplexProduct n) →
      HasSmallPoints (A := A) q f)
    {E : Fin k → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {P : ∀ i, Set (E i)}
    (hP : ∀ i, Convex.IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Convex.affineDim (P i) = n i)
    {f : (∀ i, E i) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ i, x i ∈ P i}) :
    ∃ F : ∀ i, A i → Set (E i),
      (∀ i a, Convex.IsFace (P i) (F i a) ∧ Convex.affineDim (F i a) ≤ q i) ∧
      (∀ i a b, a ≠ b → Disjoint (F i a) (F i b)) ∧
      ∃ y, ∀ a : (∀ i, A i), y ∈ f '' {x | ∀ i, x i ∈ F i (a i)} := by
  choose c hc using fun i => PolytopeTverberg.exists_isSimplexCoordinates (hP i) (hne i) (hn i)
  choose g hgc hgP hcg _ using fun i => (hc i).exists_inverse (hP i).isCompact
  let G (x : Ambient n) : ∀ i, E i := fun i => g i (x i)
  have hG : ContinuousOn G (simplexProduct n) := continuousOn_pi.2 fun i =>
    (hgc i).comp (continuous_apply i).continuousOn (fun _ hx => hx i)
  have hmap : MapsTo G (simplexProduct n) {x | ∀ i, x i ∈ P i} :=
    fun _ hx i => (hgP i).mapsTo (hx i)
  obtain ⟨x, hx, hcard, hd, y, hy⟩ := h (f ∘ G) (hf.comp hG hmap)
  have hp i a : g i (x i a) ∈ P i := (hgP i).mapsTo (hx i a)
  refine ⟨fun i a => Convex.minimalFace (P i) (g i (x i a)), fun i a => ⟨?_, ?_⟩,
    ?_, y, fun a => ⟨G (fun i => x i (a i)), fun i => Convex.mem_minimalFace _ _, hy a⟩⟩
  · exact Convex.isFace_minimalFace (hP i) (hp i a)
  · have hd' := (hc i).affineDim_lt _ (hp i a)
    rw [hcg i _ (hx i a)] at hd'
    exact Nat.lt_succ_iff.mp (hd'.trans_le (hcard i a))
  · intro i a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    have ha := (hc i).supp_subset _ (hp i a) _ hza
    have hb := (hc i).supp_subset _ (hp i b) _ hzb
    rw [hcg i _ (hx i a)] at ha
    rw [hcg i _ (hx i b)] at hb
    obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex
      ((hc i).bijOn.mapsTo (Convex.minimalFace_subset_self (hp i a) hza))
    exact Finset.disjoint_left.1 (hd i a b hab) (ha hv) (hb hv)

variable {m : Fin k → ℕ}

/-- The consistent point-grid form of the binary skeleton-constrained theorem. -/
theorem BinaryCriterion.small_points (h : BinaryCriterion m d)
    (f : Ambient (fun i => (m i + 1) + 1) → Fin d → ℝ)
    (hf : ContinuousOn f (simplexProduct (fun i => (m i + 1) + 1))) :
    HasSmallPoints (A := fun _ => ZMod 2) (fun i => (m i + 1)/2) f := by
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
  exact ⟨fun i b => binaryPoint (x i) b, fun i b => binaryPoint_mem _ _,
    card_support_of_constraintMap_zero hGx,
    fun i a b hab => binaryPoint_disjoint (x i) hab,
    fun l => (2 ^ k : ℝ)⁻¹ * ∑ c, f (gridPoint x c) l,
    fun b => funext fun l => sub_eq_zero.mp (congrFun (congrFun hFx l) b)⟩

/-- The binary part of Theorem 1.9 for arbitrary polytopes, with the same bound on
the affine dimension of every individual face. -/
theorem BinaryCriterion.small_polytope_family (h : BinaryCriterion m d)
    {E : Fin k → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {P : ∀ i, Set (E i)}
    (hP : ∀ i, Convex.IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Convex.affineDim (P i) = (m i + 1) + 1)
    {f : (∀ i, E i) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ i, x i ∈ P i}) :
    ∃ F : ∀ i, ZMod 2 → Set (E i),
      (∀ i a, Convex.IsFace (P i) (F i a) ∧ Convex.affineDim (F i a) ≤ (m i + 1)/2) ∧
      (∀ i a b, a ≠ b → Disjoint (F i a) (F i b)) ∧
      ∃ y, ∀ a : Fin k → ZMod 2, y ∈ f '' {x | ∀ i, x i ∈ F i (a i)} :=
  exists_small_polytope_family h.small_points hP hne hn hf

/-- The dimension-restricted simplex theorem (Theorem 1.8) for arbitrary
polytopes of the printed dimension. -/
theorem polytope_small_faces {r d : ℕ} (hr : IsPrimePow r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty)
    (hdim : Convex.affineDim P = (d+2)*(r-1))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E,
      (∀ i, Convex.IsFace P (F i) ∧ Convex.affineDim (F i) ≤ (d+1)*(r-1)/r) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  obtain ⟨c,hc⟩ := PolytopeTverberg.exists_isSimplexCoordinates hP hne hdim
  obtain ⟨g,hgc,hgP,hcg,_⟩ := hc.exists_inverse hP.isCompact
  obtain ⟨σ,hσ,y,hy⟩ := simplex_small_faces (d := d) hr (f ∘ g) (hf.comp hgc hgP.mapsTo)
  choose x hx hxy using hy
  have hp i : g (x i) ∈ P := hgP.mapsTo (hx i).1
  refine ⟨fun i => Convex.minimalFace P (g (x i)), fun i => ⟨?_, ?_⟩,
    ?_, y, fun i => ⟨g (x i), Convex.mem_minimalFace _ _, hxy i⟩⟩
  · exact Convex.isFace_minimalFace hP (hp i)
  · have hb := hc.affineDim_lt _ (hp i)
    rw [hcg _ (hx i).1] at hb
    exact Nat.lt_succ_iff.mp (hb.trans_le ((Finset.card_le_card (hx i).2).trans (hσ.1 i).2))
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hz hz'
    have ha := hc.supp_subset _ (hp i) _ hz
    have hb := hc.supp_subset _ (hp j) _ hz'
    rw [hcg _ (hx i).1] at ha
    rw [hcg _ (hx j).1] at hb
    obtain ⟨v,hv⟩ := supp_nonempty_of_mem_Simplex
      (hc.bijOn.mapsTo (Convex.minimalFace_subset_self (hp i) hz))
    exact Finset.disjoint_left.1 (hσ.2 i j hij) ((hx i).2 (ha hv)) ((hx j).2 (hb hv))

end TopComb.SimonProductTverberg
