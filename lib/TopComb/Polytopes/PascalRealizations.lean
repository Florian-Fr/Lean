module

public import TopComb.Polytopes.PascalHexagons
public import TopComb.Polytopes.PascalPolytope
public import TopComb.Polytopes.VertexFacetIncidence

/-!
# The hexagon in the realizations of Pascal's polytope

Let `P'` be a polytope that is combinatorially equivalent to `pascalPolytope`. Then the six vertices
of the face of `P'` that corresponds to the hexagon lie on a conic. The reason is as follows. The
line through the two end points of a segment is in a plane with each of two opposite sides of the
hexagon, since each time the four points are the vertices of a face of dimension two. So it contains
the point where the lines of the two sides meet. The six end points are on a facet that does not
contain the hexagon, so the three points of intersection are on a line, and the converse of Pascal's
theorem applies. All this is done for the vectors `(1, y)`, so parallel lines need no separate
treatment.

Hence the shape of the hexagon cannot be prescribed: a hexagon whose vertices are not on a conic is
not projectively equivalent to a face of this kind.

## Main results

* `exists_labelling_of_orderIso`: an isomorphism of face lattices as a numbering of the vertices.
* `LabelledEquivalent.finrank_span_image`: equivalent configurations have the same ranks of the
  vertex sets of faces.
* `pascalHexagon`: the hexagon as an element of the face lattice; `affineDim_pascalHexagon`,
  `ncard_extremePoints_pascalHexagon`.
* `liesOnConic_of_orderIso`: **the hexagon of every realization has its vertices on a conic.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 6.23 and Exercise 6.27.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.VectorConfiguration TopComb.OrientedMatroid Module Submodule

namespace TopComb.Polytopes

variable {ι E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-! ### Labelled realizations -/

/-- **An isomorphism of face lattices as a numbering of the vertices**: if the face lattice of the
convex hull of the vertices `x i` is isomorphic to that of the polytope `P'`, then the vertices of
`P'` are points `y i` such that corresponding faces contain the points with the same indices. -/
theorem exists_labelling_of_orderIso [Finite ι] {x : ι → E} (hx : ConvexIndependent ℝ x)
    {P' : Set E'} (hP' : IsPolytope P')
    (e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice P') :
    ∃ y : ι → E', ConvexIndependent ℝ y ∧ convexHull ℝ (range y) = P' ∧
      ∀ F i, y i ∈ (e F).1 ↔ x i ∈ F.1 := by
  obtain ⟨σ, hσ⟩ := exists_vertexEquiv (isPolytope_convexHull_range x) hP' e
  obtain ⟨h1, h2⟩ := convexIndependent_iff_extremePoints.1 hx
  let f : ι → (convexHull ℝ (range x)).extremePoints ℝ := fun i => ⟨x i, h2.ge ⟨i, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => h1 (congrArg Subtype.val h), ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨i, rfl⟩ := h2.le hv
    exact ⟨i, rfl⟩
  refine ⟨fun i => σ (f i), ?_, ?_, fun F i => hσ F (f i)⟩
  · exact hP'.vertices.1.comp_embedding ⟨σ ∘ f, σ.injective.comp hf.1⟩
  · conv_rhs => rw [← hP'.vertices.2]
    congr 1
    exact (σ.surjective.comp hf.2).range_comp _

omit [FiniteDimensional ℝ E] in
/-- The rank of the vectors `(1, x i)`, `i ∈ J`, is one more than the dimension of the convex hull
of the points `x i`. -/
theorem finrank_span_image_one_prod {J : Set ι} [Finite ι] (hJ : J.Nonempty) (x : ι → E) :
    finrank ℝ (span ℝ ((fun i => ((1 : ℝ), x i)) '' J)) =
      affineDim (convexHull ℝ (x '' J)) + 1 := by
  have := hJ.to_subtype
  have h := finrank_values_one_prod fun i : J => x i
  rw [finrank_values] at h
  rw [image_eq_range, image_eq_range]
  exact h

/-- The vectors `(1, x i)` of the points on a face have the same rank in combinatorially equivalent
configurations. -/
theorem LabelledEquivalent.finrank_span_image [Finite ι] {x : ι → E} {y : ι → E'}
    (h : LabelledEquivalent x y) {J : Set ι} (hJ : (pointMatroid x).IsFaceSet J) :
    finrank ℝ (span ℝ ((fun i => ((1 : ℝ), y i)) '' J)) =
      finrank ℝ (span ℝ ((fun i => ((1 : ℝ), x i)) '' J)) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty, image_empty, span_empty, span_empty, finrank_bot, finrank_bot]
  obtain ⟨F, hF, rfl⟩ := isFaceSet_pointMatroid_iff.1 hJ
  obtain ⟨e, he⟩ := h
  have h1 := affineDim_orderIso (isPolytope_convexHull_range x) (isPolytope_convexHull_range y) e
    ⟨F, hF⟩ (hne.mono (fun _ h => h) |>.image x |>.mono (image_preimage_subset x F))
  have h2 := convexHull_image_preimage_of_isFace (e ⟨F, hF⟩).2
  rw [he] at h2
  rw [finrank_span_image_one_prod hne, finrank_span_image_one_prod hne, h2,
    convexHull_image_preimage_of_isFace hF, h1]

/-! ### Two linear lemmas -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A vector in the span of a set of rank three is in the span of three independent elements. -/
private theorem mem_span_triple_of_finrank [FiniteDimensional ℝ V] {S : Set V} {r s t v : V}
    (hS : finrank ℝ (span ℝ S) ≤ 3) (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S) (hv : v ∈ S)
    (h : LinearIndependent ℝ ![r, s, t]) : v ∈ span ℝ {r, s, t} := by
  have h1 : span ℝ {r, s, t} ≤ span ℝ S := span_mono (by
    rintro _ (rfl | rfl | rfl)
    exacts [hr, hs, ht])
  have h2 : finrank ℝ (span ℝ {r, s, t}) = 3 := by
    have := finrank_span_eq_card h
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      Fintype.card_fin, singleton_union, singleton_union] at this
  rw [Submodule.eq_of_le_of_finrank_le h1 (hS.trans h2.ge)]
  exact subset_span hv

/-- The line through `a` and `a'` contains the point where the lines through `r, r'` and `s, s'`
meet, if the two pairs of lines are in planes. -/
private theorem apply_eq_zero_of_mem_span {α ψ : V →ₗ[ℝ] ℝ} {r r' s s' a a' x : V} (h1 : α a = 0)
    (h2 : α a' = 0) (h3 : ψ r = 0) (h4 : ψ r' = 0) (h5 : ψ a = 0) (h6 : ψ a' = 0) (h7 : ψ s ≠ 0)
    (hs : s' ∈ span ℝ {s, a, a'}) (hx : x ∈ span ℝ {r, r'}) (hx' : x ∈ span ℝ {s, s'}) :
    α x = 0 := by
  obtain ⟨b, c, d, rfl⟩ := mem_span_triple.1 hs
  obtain ⟨p, q, rfl⟩ := mem_span_pair.1 hx'
  obtain ⟨p', q', h⟩ := mem_span_pair.1 hx
  have h8 := congrArg ψ h
  simp only [map_add, map_smul, h3, h4, h5, h6, smul_eq_mul, mul_zero, add_zero] at h8
  have h9 : p + q * b = 0 := by
    refine (mul_eq_zero.1 (?_ : (p + q * b) * ψ s = 0)).resolve_right h7
    linarith
  simp only [map_add, map_smul, h1, h2, smul_eq_mul, mul_zero, add_zero]
  linear_combination h9 * α s

/-- Three vectors are independent if there are functionals that vanish at one of them and are
positive at the other two. -/
private theorem linearIndependent_of_pos {r s t : V} {f g h : V →ₗ[ℝ] ℝ} (f1 : f r = 0)
    (f2 : 0 < f s) (f3 : 0 < f t) (g1 : 0 < g r) (g2 : g s = 0) (g3 : 0 < g t) (h1 : 0 < h r)
    (h2 : 0 < h s) (h3 : h t = 0) : LinearIndependent ℝ ![r, s, t] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e : ∀ φ : V →ₗ[ℝ] ℝ, c 0 * φ r + c 1 * φ s + c 2 * φ t = 0 := fun φ => by
    simpa [Fin.sum_univ_three] using congrArg φ hc
  have ef := e f
  have eg := e g
  have eh := e h
  rw [f1, mul_zero, zero_add] at ef
  rw [g2, mul_zero, add_zero] at eg
  rw [h3, mul_zero, add_zero] at eh
  have key : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    have k0 : c 0 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h4 : 0 < c 2 := pos_of_mul_pos_left (by nlinarith) g3.le
        have h5 : 0 < c 1 := pos_of_mul_pos_left (by nlinarith) h2.le
        nlinarith [mul_pos h4 f3, mul_pos h5 f2]
      · have h4 : 0 < -c 2 := pos_of_mul_pos_left (by nlinarith) g3.le
        have h5 : 0 < -c 1 := pos_of_mul_pos_left (by nlinarith) h2.le
        nlinarith [mul_pos h4 f3, mul_pos h5 f2]
    rw [k0, zero_mul, zero_add] at eg eh
    exact ⟨k0, (mul_eq_zero.1 eh).resolve_right h2.ne', (mul_eq_zero.1 eg).resolve_right g3.ne'⟩
  intro i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2]

end Linear

/-! ### Faces as functionals -/

omit [FiniteDimensional ℝ E] in
/-- A face set as the zeros of a nonnegative functional on the vectors `(1, x i)`. -/
private theorem exists_functional_of_isFaceSet [Finite ι] {x : ι → E} {J : Set ι}
    (h : (pointMatroid x).IsFaceSet J) :
    ∃ ψ : ℝ × E →ₗ[ℝ] ℝ, (∀ i ∈ J, ψ (1, x i) = 0) ∧ ∀ i ∉ J, 0 < ψ (1, x i) := by
  obtain ⟨X, hX, h0, rfl⟩ := h
  obtain ⟨φ, hφ⟩ := mem_covectors_ofVectors.1 hX
  refine ⟨φ, fun i hi => ?_, fun i hi => ?_⟩
  · rw [SignVector.mem_zeros, ← hφ, sign_eq_zero_iff] at hi
    exact hi
  · have h1 := h0 i
    rw [← hφ, sign_nonneg_iff] at h1
    refine h1.lt_of_ne fun h2 => hi ?_
    rw [SignVector.mem_zeros, ← hφ, sign_eq_zero_iff]
    exact h2.symm

omit [FiniteDimensional ℝ E] in
/-- Three vertices of a polytope are not on a line. -/
theorem linearIndependent_one_prod_of_convexIndependent [Finite ι] {x : ι → E}
    (hx : ConvexIndependent ℝ x) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![((1 : ℝ), x i), (1, x j), (1, x k)] := by
  have h := convexIndependent_iff_isFaceSet_singleton.1 hx
  obtain ⟨f, f0, f1⟩ := exists_functional_of_isFaceSet (h i)
  obtain ⟨g, g0, g1⟩ := exists_functional_of_isFaceSet (h j)
  obtain ⟨l, l0, l1⟩ := exists_functional_of_isFaceSet (h k)
  exact linearIndependent_of_pos (f0 i rfl) (f1 j hij.symm) (f1 k hik.symm) (g1 i hij) (g0 j rfl)
    (g1 k hjk.symm) (l1 i hik) (l1 j hjk) (l0 k rfl)

/-! ### The hexagon of the polytope -/

/-- The indices of the vertices of the hexagon. -/
private def hexSet : Set (Fin 12) := {a | a.1 < 6}

private instance : DecidablePred (· ∈ hexSet) := fun a => inferInstanceAs (Decidable (a.1 < 6))

private theorem hexSet_eq : ∀ a : Fin 12, (∀ j ∈ ({7, 8, 9} : Finset (Fin 10)),
    pascalSlack j a = 0) ↔ a.1 < 6 := by decide +kernel

private theorem isFaceSet_hexSet : (pointMatroid pascalPoints).IsFaceSet hexSet := by
  convert isFaceSet_pascalPoints {7, 8, 9} using 1
  ext a
  exact (hexSet_eq a).symm

/-- **The hexagon** as a face of the polytope: the convex hull of the points `0, …, 5`. -/
def pascalHexagon : FaceLattice pascalPolytope :=
  ⟨convexHull ℝ (pascalPoints '' {a | a.1 < 6}), by
    obtain ⟨F, hF, h⟩ := isFaceSet_pointMatroid_iff.1 isFaceSet_hexSet
    have h1 := convexHull_image_preimage_of_isFace hF
    rw [h] at h1
    exact h1.symm ▸ hF⟩

theorem coe_pascalHexagon :
    pascalHexagon.1 = convexHull ℝ (pascalPoints '' {a | a.1 < 6}) := rfl

theorem pascalPoints_mem_pascalHexagon {a : Fin 12} :
    pascalPoints a ∈ pascalHexagon.1 ↔ a.1 < 6 := by
  obtain ⟨F, hF, h⟩ := isFaceSet_pointMatroid_iff.1 isFaceSet_hexSet
  have h1 := convexHull_image_preimage_of_isFace hF
  rw [h] at h1
  have h2 : pascalHexagon.1 = F := h1
  rw [h2]
  exact Set.ext_iff.1 h a

theorem extremePoints_pascalHexagon :
    pascalHexagon.1.extremePoints ℝ = pascalPoints '' {a | a.1 < 6} := by
  have h1 : pascalPolytope.extremePoints ℝ = range pascalPoints :=
    (convexIndependent_iff_extremePoints.1 convexIndependent_pascalPoints).2
  ext v
  rw [mem_extremePoints_face pascalHexagon.2, h1]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨a, pascalPoints_mem_pascalHexagon.1 h, rfl⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨⟨a, rfl⟩, pascalPoints_mem_pascalHexagon.2 h⟩

theorem ncard_extremePoints_pascalHexagon : (pascalHexagon.1.extremePoints ℝ).ncard = 6 := by
  rw [extremePoints_pascalHexagon, ncard_image_of_injective _
    (convexIndependent_iff_extremePoints.1 convexIndependent_pascalPoints).1,
    ncard_eq_toFinset_card']
  decide

/-- The rank of the vectors of a set of points that contains three points whose vectors generate the
others. -/
private theorem finrank_pascal {J : Set (Fin 12)} {r s t : Fin 12} (hr : r ∈ J) (hs : s ∈ J)
    (ht : t ∈ J) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (h : ∀ a ∈ J, ∃ b c d : ℤ, b + c + d = 1 ∧ ∀ i, pascalCoord a i =
      b * pascalCoord r i + c * pascalCoord s i + d * pascalCoord t i) :
    finrank ℝ (span ℝ ((fun a => ((1 : ℝ), pascalPoints a)) '' J)) = 3 := by
  have h1 : span ℝ ((fun a => ((1 : ℝ), pascalPoints a)) '' J) =
      span ℝ (range ![((1 : ℝ), pascalPoints r), (1, pascalPoints s), (1, pascalPoints t)]) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, c, d, h2, h3⟩ := h a ha
      have h4 : ((1 : ℝ), pascalPoints a) = (b : ℝ) • ((1 : ℝ), pascalPoints r) +
          (c : ℝ) • ((1 : ℝ), pascalPoints s) + (d : ℝ) • ((1 : ℝ), pascalPoints t) := by
        refine Prod.ext ?_ (PiLp.ext fun i => ?_)
        · have : (b : ℝ) + c + d = 1 := by exact_mod_cast h2
          simp [this]
        · have := h3 i
          simp only [pascalPoints, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          exact_mod_cast this
      simp only [h4]
      exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
        (smul_mem _ _ (subset_span ⟨1, rfl⟩))) (smul_mem _ _ (subset_span ⟨2, rfl⟩))
    · refine span_mono ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩]
  rw [h1, finrank_span_eq_card (linearIndependent_one_prod_of_convexIndependent
    convexIndependent_pascalPoints hrs hrt hst), Fintype.card_fin]

private theorem finrank_hexSet :
    finrank ℝ (span ℝ ((fun a => ((1 : ℝ), pascalPoints a)) '' hexSet)) = 3 := by
  refine finrank_pascal (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun a ha => ?_
  have : ∀ a : Fin 12, a.1 < 6 → ∃ b ∈ Finset.Icc (-2 : ℤ) 2, ∃ c ∈ Finset.Icc (-3 : ℤ) 2,
      b + c + (1 - b - c) = 1 ∧ ∀ i, pascalCoord a i =
        b * pascalCoord 0 i + c * pascalCoord 1 i + (1 - b - c) * pascalCoord 2 i := by
    decide +kernel
  obtain ⟨b, -, c, -, h1, h2⟩ := this a ha
  exact ⟨b, c, _, h1, h2⟩

/-- The hexagon has dimension two. -/
theorem affineDim_pascalHexagon : affineDim pascalHexagon.1 = 2 := by
  have h := finrank_span_image_one_prod (J := hexSet) ⟨0, by decide⟩ pascalPoints
  rw [finrank_hexSet] at h
  exact (Nat.succ_injective h).symm

/-! ### The hexagon of a realization -/

/-- The two sides `r, r'` and `s, s'` of the hexagon that are in a plane with the segment `a, a'`.
-/
private structure Sides (r r' s s' a a' : Fin 12) (K L : Finset (Fin 10)) : Prop where
  left : ∀ b, (∀ j ∈ K, pascalSlack j b = 0) ↔ b = r ∨ b = r' ∨ b = a ∨ b = a'
  right : ∀ b, (∀ j ∈ L, pascalSlack j b = 0) ↔ b = s ∨ b = s' ∨ b = a ∨ b = a'
  ne : s ≠ a ∧ s ≠ a' ∧ a ≠ a' ∧ s ≠ r ∧ s ≠ r' ∧ s ≠ s' ∧ s' ≠ a
  comb : ∃ c ∈ Finset.Icc (-2 : ℤ) 2, ∀ i,
    pascalCoord a' i = pascalCoord a i + c * pascalCoord s i - c * pascalCoord s' i
  zero : pascalSlack 0 a = 0 ∧ pascalSlack 0 a' = 0

private theorem meet_eq_zero {y : Fin 12 → E} (h : LabelledEquivalent pascalPoints y)
    (hy : ConvexIndependent ℝ y) {r r' s s' a a' : Fin 12} {K L : Finset (Fin 10)}
    (H : Sides r r' s s' a a' K L) {α : ℝ × E →ₗ[ℝ] ℝ}
    (hα : ∀ b, pascalSlack 0 b = 0 → α (1, y b) = 0) (x : ℝ × E)
    (hx : x ∈ span ℝ {((1 : ℝ), y r), (1, y r')}) (hx' : x ∈ span ℝ {((1 : ℝ), y s), (1, y s')}) :
    α x = 0 := by
  have hfs := labelledEquivalent_iff.1 h
  obtain ⟨ψ, h0, h1⟩ := exists_functional_of_isFaceSet ((hfs _).1 (isFaceSet_pascalPoints K))
  have hs : s ∉ {b | ∀ j ∈ K, pascalSlack j b = 0} := by
    rw [mem_ofPred_eq, H.left]
    have := H.ne
    tauto
  refine apply_eq_zero_of_mem_span (ψ := ψ) (hα a H.zero.1) (hα a' H.zero.2)
    (h0 r ((H.left r).2 (by tauto))) (h0 r' ((H.left r').2 (by tauto)))
    (h0 a ((H.left a).2 (by tauto))) (h0 a' ((H.left a').2 (by tauto))) (h1 s hs).ne' ?_ hx hx'
  have hL := isFaceSet_pascalPoints L
  have m1 := (H.right s).2 (by tauto)
  have m2 := (H.right s').2 (by tauto)
  have m3 := (H.right a).2 (by tauto)
  have m4 := (H.right a').2 (by tauto)
  refine mem_span_triple_of_finrank (S := (fun b => ((1 : ℝ), y b)) ''
    {b | ∀ j ∈ L, pascalSlack j b = 0}) ?_ ⟨s, m1, rfl⟩ ⟨a, m3, rfl⟩ ⟨a', m4, rfl⟩ ⟨s', m2, rfl⟩
    (linearIndependent_one_prod_of_convexIndependent hy H.ne.1 H.ne.2.1 H.ne.2.2.1)
  rw [h.finrank_span_image hL]
  refine (finrank_pascal m1 m2 m3 H.ne.2.2.2.2.2.1 H.ne.1 H.ne.2.2.2.2.2.2 fun b hb => ?_).le
  obtain ⟨c, -, hc⟩ := H.comb
  rcases (H.right b).1 hb with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, by simp, fun i => by ring⟩
  · exact ⟨0, 1, 0, by simp, fun i => by ring⟩
  · exact ⟨0, 0, 1, by simp, fun i => by ring⟩
  · exact ⟨c, -c, 1, by ring, fun i => by rw [hc]; ring⟩

private theorem sides₁ : Sides 0 1 3 4 6 7 {3, 8, 9} {6, 8, 9} :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem sides₂ : Sides 1 2 4 5 8 9 {4, 7, 9} {1, 7, 9} :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem sides₃ : Sides 2 3 5 0 10 11 {2, 7, 8} {5, 7, 8} :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

/-- The points with the labels `0, …, 5` of a configuration that is combinatorially equivalent to
`pascalPoints` lie on a conic. -/
theorem liesOnConic_of_labelledEquivalent {y : Fin 12 → E}
    (h : LabelledEquivalent pascalPoints y) (hy : ConvexIndependent ℝ y) :
    LiesOnConic (y '' {a | a.1 < 6}) := by
  have hfs := labelledEquivalent_iff.1 h
  obtain ⟨α, h0, h1⟩ := exists_functional_of_isFaceSet ((hfs _).1 (isFaceSet_pascalPoints {0}))
  have hα : ∀ b, pascalSlack 0 b = 0 → α (1, y b) = 0 := fun b hb => h0 b (by simpa using hb)
  have hα0 : 0 < α (1, y 0) := h1 0 (by
    have : pascalSlack 0 0 ≠ 0 := by decide +kernel
    simpa using this)
  let u : Fin 6 → ℝ × E := fun i => (1, y (Fin.castLE (by decide) i))
  have hu : LinearIndependent ℝ ![u 0, u 2, u 4] :=
    linearIndependent_one_prod_of_convexIndependent hy (i := 0) (j := 2) (k := 4) (by decide)
      (by decide) (by decide)
  have hspan : ∀ i, u i ∈ span ℝ {u 0, u 2, u 4} := fun i => by
    refine mem_span_triple_of_finrank (S := (fun b => ((1 : ℝ), y b)) '' hexSet) ?_
      ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨4, by decide, rfl⟩ ⟨_, i.2, rfl⟩ hu
    rw [h.finrank_span_image isFaceSet_hexSet, finrank_hexSet]
  obtain ⟨q, hq, w, hw, hqw⟩ := exists_quadraticForm_of_collinear hu hspan α ⟨0, hα0.ne'⟩
    (meet_eq_zero h hy sides₁ hα) (meet_eq_zero h hy sides₂ hα) (meet_eq_zero h hy sides₃ hα)
  let s : (E × ℝ) ≃ₗ[ℝ] ℝ × E := LinearEquiv.prodComm ℝ E ℝ
  refine ⟨q.comp s.toLinearMap, ?_, s.symm w, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hq ⟨a.1, ha⟩
  · obtain ⟨b, c, d, rfl⟩ := mem_span_triple.1 hw
    simp only [map_add, map_smul]
    exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨_, ⟨0, by decide, rfl⟩, rfl⟩))
      (smul_mem _ _ (subset_span ⟨_, ⟨2, by decide, rfl⟩, rfl⟩)))
      (smul_mem _ _ (subset_span ⟨_, ⟨4, by decide, rfl⟩, rfl⟩))
  · simpa [s] using hqw

/-- **The hexagon of every realization has its vertices on a conic** (G. M. Ziegler, *Lectures on
Polytopes*, Example 6.23 and Exercise 6.27): if the polytope `P'` is combinatorially equivalent to
`pascalPolytope`, then the vertices of the face of `P'` that corresponds to the hexagon lie on a
conic. -/
theorem liesOnConic_of_orderIso {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pascalPolytope ≃o FaceLattice P') :
    LiesOnConic ((e pascalHexagon).1.extremePoints ℝ) := by
  obtain ⟨y, hy, rfl, hF⟩ := exists_labelling_of_orderIso convexIndependent_pascalPoints hP' e
  have h : (e pascalHexagon).1.extremePoints ℝ = y '' {a | a.1 < 6} := by
    ext v
    rw [mem_extremePoints_face (e pascalHexagon).2, (convexIndependent_iff_extremePoints.1 hy).2]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, pascalPoints_mem_pascalHexagon.1 ((hF _ a).1 h), rfl⟩
    · rintro ⟨a, h, rfl⟩
      exact ⟨⟨a, rfl⟩, (hF _ a).2 (pascalPoints_mem_pascalHexagon.2 h)⟩
  rw [h]
  exact liesOnConic_of_labelledEquivalent ⟨e, fun F => Set.ext fun a => hF F a⟩ hy

end TopComb.Polytopes
