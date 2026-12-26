module

public import TopComb.Polytopes.FaceLattice
public import TopComb.AcyclicCat.HallTheorem
public import TopComb.Nerve.FiberLemma
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeBarycentric
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary

/-!
# Face lattices of polytopes are Eulerian

* `TopComb.Polytopes.ProperFace P`: the poset of the proper nonempty faces of `P`; its order complex
  is the barycentric subdivision of the boundary complex.
* `TopComb.Polytopes.isCombinatorialSphere_properFace`,
  `TopComb.Polytopes.nonempty_homeomorph_sphere_properFace`: **the order complex of the proper
  nonempty faces of a polytope of dimension `d + 1` is a combinatorial `d`-sphere**, a form of
  PaperLib's theorem of Bruggesser and Mani.
* `TopComb.Polytopes.nonempty_homeomorph_sphere_Ioo`: the same for every open interval of the face
  lattice.
* `TopComb.IsEulerianPoset`: a graded poset is Eulerian if `μ x y = (-1) ^ (rank y - rank x)`.
* `TopComb.Polytopes.isEulerianPoset_faceLattice`: **the face lattice of a polytope is Eulerian**.
* `TopComb.Polytopes.sum_neg_one_pow_affineDim`: **the Euler–Poincaré formula**.

## References

* R. P. Stanley, *Enumerative Combinatorics I*, Section 3.16 (second edition).
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex TauCeti.AbstractSimplicialComplex

namespace TopComb

/-- A graded, locally finite poset is **Eulerian** if its Möbius function is
`μ x y = (-1) ^ (rank y - rank x)`. For simplicial complexes the corresponding notion is
`PreAbstractSimplicialComplex.IsEulerianSphere`. -/
def IsEulerianPoset (X : Type*) [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    [GradeOrder ℕ X] : Prop :=
  ∀ x y : X, x ≤ y → IncidenceAlgebra.mu ℤ x y = (-1) ^ (grade ℕ y - grade ℕ x)

namespace Polytopes

/-- **The proper nonempty faces of `P`**, ordered by inclusion. -/
abbrev ProperFace {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    Type _ := {F : Set E // F ∈ PaperLib.polytopeProperFaces P}

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

/-- The proper nonempty faces are the elements between `∅` and `P` of the face lattice. -/
def iooEquivProperFace (P : Set E) :
    Set.Ioo (⊥ : FaceLattice P) ⊤ ≃o ProperFace P where
  toFun F := ⟨F.1.1, F.1.2, FaceLattice.ne_bot_iff.1 F.2.1.ne', fun h => F.2.2.ne (Subtype.ext h)⟩
  invFun F := ⟨⟨F.1, F.2.1⟩, bot_lt_iff_ne_bot.2 (FaceLattice.ne_bot_iff.2 F.2.2.1),
    lt_top_iff_ne_top.2 fun h => F.2.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem map_orderComplex_properFace [DecidableEq (Set E)] (P : Set E) :
    (orderComplex (ProperFace P)).toPreAbstractSimplicialComplex.map Subtype.val =
      PaperLib.faceOrderComplex (PaperLib.polytopeProperFaces P) := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, PaperLib.mem_faceOrderComplex_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hτ
    refine ⟨hτ.1.image _, ?_, ?_⟩
    · intro F hF
      obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hF)
      exact F.2
    · rw [Finset.coe_image]
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ hFG
      exact hτ.2 hF hG fun h => hFG (congrArg Subtype.val h)
  · rintro ⟨hne, hsub, hch⟩
    refine ⟨σ.subtype (· ∈ PaperLib.polytopeProperFaces P), ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
      constructor
      · obtain ⟨F, hF⟩ := hne
        exact ⟨⟨F, hsub hF⟩, Finset.mem_subtype.2 hF⟩
      · intro F hF G hG hFG
        exact hch (Finset.mem_subtype.1 hF) (Finset.mem_subtype.1 hG) fun h => hFG (Subtype.ext h)
    · ext F
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
      exact fun h => hsub h

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The boundary of a polytope is a sphere**: the order complex of the proper nonempty faces of a
polytope of dimension `d + 1` is a combinatorial `d`-sphere. This is a form of PaperLib's
`isCombinatorialSphere_faceOrderComplex_polytopeProperFaces` (Bruggesser and Mani). -/
theorem isCombinatorialSphere_properFace (hP : IsPolytope P) {d : ℕ} (hd : affineDim P = d + 1) :
    (orderComplex (ProperFace P)).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
  classical
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have hc := isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩
  rw [affineDim_eq_finrank_direction_affineSpan] at hd
  have h := PaperLib.isCombinatorialSphere_faceOrderComplex_polytopeProperFaces
    hc.isConvexPolyhedron hc.isCompact hne (by omega)
  rw [← map_orderComplex_properFace, hd, Nat.add_sub_cancel] at h
  exact (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff Subtype.val_injective).1 h

/-- The order complex of the proper nonempty faces of a polytope of dimension `d + 1` is homeomorphic
to the sphere `S ^ d`. -/
theorem nonempty_homeomorph_sphere_properFace (hP : IsPolytope P) {d : ℕ}
    (hd : affineDim P = d + 1) :
    Nonempty ((orderComplex (ProperFace P)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    (isCombinatorialSphere_properFace hP hd)

/-- An open interval of the face lattice is the poset of the proper nonempty faces of a polytope, of
dimension `dim G - dim F - 1`. -/
theorem exists_Ioo_orderIso_properFace (hP : IsPolytope P) {F G : FaceLattice P} (hFG : F < G) :
    ∃ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q ∧ Q.Nonempty ∧
      faceRank F.1 + affineDim Q + 1 = faceRank G.1 ∧ Nonempty (Set.Ioo F G ≃o ProperFace Q) := by
  obtain ⟨n, Q, hQ, hr, ⟨e⟩⟩ := exists_interval hP hFG.le
  have hlt := faceRank_lt hP hFG
  have hQne : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [faceRank_empty] at hr
    omega
  rw [faceRank_of_nonempty hQne] at hr
  refine ⟨n, Q, hQ, hQne, by omega, ⟨OrderIso.trans ?_ (iooEquivProperFace Q)⟩⟩
  have hbot : e ⟨F, le_rfl, hFG.le⟩ = ⊥ := by
    rw [eq_bot_iff, ← e.le_symm_apply]
    exact (e.symm ⊥).2.1
  have htop : e ⟨G, hFG.le, le_rfl⟩ = ⊤ := by
    rw [eq_top_iff, ← e.symm_apply_le]
    exact (e.symm ⊤).2.2
  have key : ∀ A ∈ Set.Ioo (⊥ : FaceLattice Q) ⊤, (e.symm A).1 ∈ Set.Ioo F G := by
    intro A hA
    rw [← hbot, ← htop] at hA
    have h1 := e.symm.strictMono hA.1
    have h2 := e.symm.strictMono hA.2
    rw [e.symm_apply_apply] at h1 h2
    exact ⟨h1, h2⟩
  exact
    { toFun := fun H => ⟨e ⟨H.1, H.2.1.le, H.2.2.le⟩, by
        rw [← hbot, ← htop]
        exact ⟨e.strictMono H.2.1, e.strictMono H.2.2⟩⟩
      invFun := fun H => ⟨(e.symm H.1).1, key H.1 H.2⟩
      left_inv := fun H => Subtype.ext
        (show (e.symm (e ⟨H.1, H.2.1.le, H.2.2.le⟩)).1 = H.1 by rw [e.symm_apply_apply])
      right_inv := fun H => Subtype.ext (e.apply_symm_apply _)
      map_rel_iff' := fun {A B} =>
        e.le_iff_le (x := ⟨A.1, A.2.1.le, A.2.2.le⟩) (y := ⟨B.1, B.2.1.le, B.2.2.le⟩) }

/-- **The open intervals of the face lattice of a polytope are combinatorial spheres.** -/
theorem isCombinatorialSphere_Ioo (hP : IsPolytope P) {F G : FaceLattice P} (hFG : F < G) {d : ℕ}
    (hd : faceRank G.1 = faceRank F.1 + d + 2) :
    (orderComplex (Set.Ioo F G)).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
  classical
  obtain ⟨n, Q, hQ, -, hr, ⟨e⟩⟩ := exists_Ioo_orderIso_properFace hP hFG
  have h := isCombinatorialSphere_properFace hQ (d := d) (by omega)
  rw [← Order.OrderIso.map_orderComplex e] at h
  exact (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff e.injective).1 h

/-- **The open intervals of the face lattice of a polytope are spheres.** -/
theorem nonempty_homeomorph_sphere_Ioo (hP : IsPolytope P) {F G : FaceLattice P} (hFG : F < G) {d : ℕ}
    (hd : faceRank G.1 = faceRank F.1 + d + 2) :
    Nonempty ((orderComplex (Set.Ioo F G)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    (isCombinatorialSphere_Ioo hP hFG hd)

private theorem orderComplex_eq_bot (X : Type*) [Preorder X] [IsEmpty X] :
    (orderComplex X).toPreAbstractSimplicialComplex = ⊥ := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 h).1
  exact isEmptyElim x

private theorem eulerChar_Ioo (hP : IsPolytope P) {F G : FaceLattice P} (hFG : F < G) {d : ℕ}
    (hd : faceRank G.1 = faceRank F.1 + d + 2) :
    (orderComplex (Set.Ioo F G)).toPreAbstractSimplicialComplex.eulerChar = 1 + (-1) ^ d :=
  PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq
    (isCombinatorialSphere_Ioo hP hFG hd)

/-- **The face lattice of a polytope is Eulerian.** -/
theorem isEulerianPoset_faceLattice [h : Fact (IsPolytope P)] [LocallyFiniteOrder (FaceLattice P)]
    [DecidableEq (FaceLattice P)] : IsEulerianPoset (FaceLattice P) := by
  intro F G hFG
  rcases hFG.eq_or_lt with rfl | hlt
  · simp
  · have hr := faceRank_lt h.out hlt
    rw [grade_faceLattice, grade_faceLattice, AcyclicCat.mu_eq_reducedEulerChar ℤ hlt,
      Int.cast_id, AbstractSimplicialComplex.reducedEulerChar_def,
      PreAbstractSimplicialComplex.reducedEulerChar_def]
    obtain ⟨k, hk⟩ : ∃ k, faceRank G.1 = faceRank F.1 + k + 1 :=
      ⟨faceRank G.1 - faceRank F.1 - 1, by omega⟩
    rw [show faceRank G.1 - faceRank F.1 = k + 1 by omega]
    rcases k with _ | d
    · have : IsEmpty (Set.Ioo F G) := ⟨fun H => by
        have h1 := faceRank_lt h.out H.2.1
        have h2 := faceRank_lt h.out H.2.2
        omega⟩
      rw [orderComplex_eq_bot, PreAbstractSimplicialComplex.eulerChar_bot]
      norm_num
    · rw [eulerChar_Ioo h.out hlt (d := d) (by omega)]
      ring

/-- **The Euler–Poincaré formula**: the alternating sum of the numbers of the nonempty faces of a
polytope, with the polytope itself, is `1`. -/
theorem sum_neg_one_pow_affineDim (hP : IsPolytope P) (hne : P.Nonempty) :
    ∑ F ∈ hP.nonemptyFacesFinset, (-1 : ℤ) ^ affineDim F = 1 := by
  classical
  have := Fact.mk hP
  have := Fintype.ofFinite (FaceLattice P)
  let _ : LocallyFiniteOrder (FaceLattice P) := Fintype.toLocallyFiniteOrder
  have h1 : ∑ F : FaceLattice P, (-1 : ℤ) ^ faceRank F.1 = 0 := by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : FaceLattice P) ⊤
    rw [Finset.Icc_bot_top, ite_eq_right (fun h => hne.ne_empty (congrArg Subtype.val h).symm)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [isEulerianPoset_faceLattice ⊥ F bot_le, grade_faceLattice, grade_faceLattice]
    simp
  have h2 : (Finset.univ : Finset (FaceLattice P)).image Subtype.val =
      insert ∅ hP.nonemptyFacesFinset := by
    ext F
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right, Finset.mem_insert, hP.mem_nonemptyFacesFinset_iff]
    constructor
    · intro hF
      rcases F.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hF, h⟩
    · rintro (rfl | h)
      · exact isFace_empty P
      · exact h.1
  rw [← Finset.sum_image (f := fun F : Set E => (-1 : ℤ) ^ faceRank F)
    (fun _ _ _ _ h => Subtype.ext h), h2, Finset.sum_insert (by simp), faceRank_empty] at h1
  have h3 : ∑ F ∈ hP.nonemptyFacesFinset, (-1 : ℤ) ^ faceRank F =
      -∑ F ∈ hP.nonemptyFacesFinset, (-1 : ℤ) ^ affineDim F := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [faceRank_of_nonempty (hP.mem_nonemptyFacesFinset_iff.1 hF).2, pow_succ]
    ring
  rw [h3] at h1
  linarith

/-- The Euler–Poincaré formula for PaperLib's face polynomial. -/
theorem eval_facePoly_neg_one (hP : IsPolytope P) (hne : P.Nonempty) :
    (facePoly P).eval (-1) = 1 := by
  rw [facePoly_eq_sum_nonemptyFaces hP, Polynomial.eval_finsetSum]
  simpa using sum_neg_one_pow_affineDim hP hne

end Polytopes

end TopComb
