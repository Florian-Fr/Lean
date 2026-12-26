module

public import TopComb.Cohomology.PoincareDuality
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.FramedManifolds.EndDuality
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.ManifoldFaceNumbers.Lefschetz
public import TopComb.ManifoldFaceNumbers.UpperBound
public import TopComb.PolyhedralProducts.DualPosetHomology
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# Face numbers of triangulated topological manifolds

Let `M` be a compact topological manifold of dimension `d` without boundary, and let `K` be a
triangulation of `M` with `n` vertices.

* `TopComb.ManifoldFaceNumbers.finrank_singularHomology_poly`: the Betti numbers of `K` are the
  dimensions of the singular homology groups of `M`.
* `TopComb.ManifoldFaceNumbers.hasBettiSymmetry_of_orientation`: if `M` is oriented, then the Betti
  numbers of `K` over every field satisfy the equations of Poincaré duality.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_nonneg_of_chartedSpace`: `h''_i(K) ≥ 0`.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_sub_of_orientation`,
  `TopComb.ManifoldFaceNumbers.novikSwartzNumber_sub_of_chartedSpace`: the Dehn–Sommerville
  equations `h''_{d+1-i}(K) = h''_i(K)` for `1 ≤ i ≤ d`, for oriented manifolds over every field,
  and for all manifolds in characteristic two.
* `TopComb.ManifoldFaceNumbers.faceCount_le_of_chartedSpace`: **Novik's upper bound theorem**: if
  `d` is odd, then `K` has at most as many faces of each dimension as the cyclic polytope of
  dimension `d + 1` with `n` vertices.
* `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le_of_orientation`,
  `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le`: **Kühnel's bound**
  `(2m+1 choose m+1) dim H_m(M; F) ≤ binom (n - m - 2) (m + 1)` for `d = 2 m`, for oriented
  manifolds over every field `F`, and for all manifolds in characteristic two.
* `TopComb.ManifoldFaceNumbers.exists_isMSequence_of_chartedSpace`: the g-theorem for manifolds in
  characteristic two.

K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, proved the
Lefschetz property behind the g-theorem for spheres and manifolds, and Kühnel's bounds for the
rational Betti numbers up to the middle degree.
-/

@[expose] public section

namespace TopComb.ManifoldFaceNumbers

noncomputable section Main

open CategoryTheory AlgebraicTopology Module PreAbstractSimplicialComplex TauCeti TopComb.SetChain
  TopComb.FaceRing TopComb.FramedManifolds TopComb.PolyhedralProducts

/-! ### Betti numbers and singular homology -/

section Singular

variable {ι : Type} [Finite ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {X : Type} [TopologicalSpace X]

/-- The Betti numbers of a complex are the dimensions of the singular homology groups of its
polyhedron. In degree zero the reduced simplicial homology has one dimension less. -/
theorem finrank_singularHomology_poly (k : Type) [Field k] (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ X)
    (j : ℕ) : finrank k (((singularHomologyFunctor (ModuleCat.{0} k) j).obj
      (ModuleCat.of k k)).obj (TopCat.of X)) =
        finrank k (homologyOfCard k (augFaces K) (j + 1)) + if j = 0 then 1 else 0 := by
  rw [← (((singularHomologyFunctor (ModuleCat.{0} k) j).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (Nerve.Poly K)) (Y := TopCat.of X)
      e)).toLinearEquiv.finrank_eq]
  cases j with
  | zero =>
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    obtain ⟨f⟩ := nonempty_singularHomology_zero_poly_equiv k K ⟨v, singleton_mem_of_mem hσ hv⟩
    have : Module.Finite k (RedHom k (augFaces K) 0) :=
      finite_homologyOfCard (augFaces K) 1
    rw [f.finrank_eq, finrank_prod, finrank_self]
    rfl
  | succ m =>
    obtain ⟨f⟩ := GraphComplexes.nonempty_redHom_equiv_of_image k (S := cxFaces (PreCx.toCx K))
      (T := augFaces K) (f := Subtype.val) Subtype.val_injective (mem_augFaces_iff_exists_toCx K)
      (m + 1)
    rw [← (((singularHomologyFunctor (ModuleCat.{0} k) (m + 1)).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (PreCx.toCx K).Realization)
        (Y := TopCat.of (Nerve.Poly K)) (PreCx.polyHomeomorph ⊤
        (PreAbstractSimplicialComplex.le_top K)))).toLinearEquiv.finrank_eq]
    exact (redHomSingularLinearEquiv (PreCx.toCx K) k m).symm.finrank_eq.trans f.finrank_eq

end Singular

/-! ### Poincaré duality -/

section Duality

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- Poincaré duality for an oriented closed manifold with coefficients in a ring, as an isomorphism
of abelian groups. -/
theorem nonempty_addEquiv_of_orientation (k : Type) [CommRing k] (o : HomologicalOrientation M E n)
    (hn : finrank ℝ E = n) {p q : ℕ} (h : p + q = n) :
    Nonempty (AbsH k M p ≃+ (((singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of M))) := by
  let e₁ : AbsH k M p ≃+ IntH k M p := AddEquiv.ofBijective (toInt p) bijective_toInt
  let e₂ := AddEquiv.ofBijective (unlift (k := k) (TopCat.of M) p).hom.toAddMonoidHom
    bijective_unlift
  let e₃ := (poincareDualityIso o hn (intCoeff k) p q h).toLinearEquiv.toAddEquiv
  let e₄ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).symm).app
      (TopCat.of M)).toLinearEquiv.toAddEquiv
  let e₅ := ((Functor.singularHomologyFunctorObjCompIso
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ k)) (ModuleCat.of k k) q).app
      (TopCat.of M)).toLinearEquiv.toAddEquiv
  exact ⟨e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans e₅.symm)))⟩

theorem finrank_absH (k : Type) [Field k] (X : Type) [TopologicalSpace X] (p : ℕ) :
    finrank k (AbsH k X p) = finrank k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).obj (TopCat.of X)) :=
  (singularCohomologyDualEquiv k (TopCat.of X) p).finrank_eq.trans Subspace.dual_finrank_eq

variable {ι : Type} [Finite ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

omit [T2Space M] [CompactSpace M] in
private theorem hasBettiSymmetry_of_finrank (k : Type) [Field k] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) (h : ∀ p q, p + q = d → finrank k (AbsH k M p) =
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of M))) : HasBettiSymmetry k K (d + 1) := by
  intro p q hp hq hpq
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
  have h1 := h p q (by omega)
  rw [finrank_absH, finrank_singularHomology_poly k hne e,
    finrank_singularHomology_poly k hne e] at h1
  simpa only [Nat.succ_eq_add_one, Nat.add_eq_right] using h1

/-- Every field contains the image of a prime field. -/
theorem exists_ringHom_primeField (k : Type*) [Field k] :
    (∃ p : ℕ, ∃ _ : Fact p.Prime, Nonempty (ZMod p →+* k)) ∨ Nonempty (ℚ →+* k) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | rfl
  · exact .inl ⟨p, ⟨h⟩, ⟨ZMod.castHom dvd_rfl k⟩⟩
  · have := CharP.charP_to_charZero k
    exact .inr ⟨algebraMap ℚ k⟩

theorem HasBettiSymmetry.ringHom {k k' : Type*} [Field k] [Field k'] (φ : k →+* k') {D : ℕ}
    (h : HasBettiSymmetry k K D) : HasBettiSymmetry k' K D := fun p q hp hq hpq => by
  rw [FaceRingLocalCohomology.finrank_homologyOfCard_ringHom φ
    (FaceRingLocalCohomology.isLowerSet_augFaces K),
    FaceRingLocalCohomology.finrank_homologyOfCard_ringHom φ
    (FaceRingLocalCohomology.isLowerSet_augFaces K)]
  exact h p q hp hq hpq

/-- **Poincaré duality for the Betti numbers of a triangulated oriented manifold.** Let `K` be a
triangulation of a closed oriented manifold `M` of dimension `d`. The Betti numbers of `K` over
every field satisfy `β_i = β_{d-i}`. -/
theorem hasBettiSymmetry_of_orientation (k : Type*) [Field k] (o : HomologicalOrientation M E d)
    (hd : finrank ℝ E = d) (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) :
    HasBettiSymmetry k K (d + 1) := by
  rcases exists_ringHom_primeField k with ⟨p, hp, ⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · refine (hasBettiSymmetry_of_finrank (ZMod p) hne e fun i j h => ?_).ringHom φ
    obtain ⟨f⟩ := nonempty_addEquiv_of_orientation (ZMod p) o hd h
    exact (LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap p) f.bijective).finrank_eq
  · refine (hasBettiSymmetry_of_finrank ℚ hne e fun i j h => ?_).ringHom φ
    obtain ⟨f⟩ := nonempty_addEquiv_of_orientation ℚ o hd h
    exact (LinearEquiv.ofBijective f.toAddMonoidHom.toRatLinearMap f.bijective).finrank_eq

end Duality

/-! ### Triangulated manifolds -/

section Triangulations

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

omit [Fintype ι] in
/-- Triangulations of closed topological manifolds are closed homology manifolds over every field,
in every universe. -/
theorem isHomologyManifold_of_chartedSpace_ringHom [Finite ι] (k : Type*) [Field k]
    (e : Nerve.Poly K ≃ₜ M) : IsHomologyManifold k K d := by
  rcases exists_ringHom_primeField k with ⟨p, hp, ⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact (isHomologyManifold_of_chartedSpace (k := ZMod p) e).ringHom φ
  · exact (isHomologyManifold_of_chartedSpace (k := ℚ) e).ringHom φ

/-- **The numbers `h''_i` of a triangulated closed manifold are not negative.** -/
theorem novikSwartzNumber_nonneg_of_chartedSpace (k : Type*) [Field k] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) (i : ℕ) : 0 ≤ novikSwartzNumber k K (d + 1) i :=
  have h := isHomologyManifold_of_chartedSpace_ringHom k e
  novikSwartzNumber_nonneg h.isBuchsbaum h.isPure hne i

/-- **Novik's upper bound theorem for manifolds of odd dimension.** Let `K` be a triangulation with
`n` vertices of a closed topological manifold of odd dimension `d`. Then `K` has at most as many
faces of each dimension as the cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem faceCount_le_of_chartedSpace (hd : Odd d) (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) {j : ℕ}
    (hj : j ≤ d) :
    K.faceCount j ≤ FaceNumbers.cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) :=
  (isHomologyManifold_of_chartedSpace_ringHom ℚ e).faceCount_le_of_odd_dimension hne hd hj

/-- **The Dehn–Sommerville equations for oriented manifolds** (compare Theorem 2.3 and
Proposition 2.4 of I. Novik and E. Swartz, arXiv:0805.2773): `h''_{d+1-i}(K) = h''_i(K)` for
`1 ≤ i ≤ d` and every field. -/
theorem novikSwartzNumber_sub_of_orientation [CompactSpace M] (k : Type*) [Field k]
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin d)) d) (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    novikSwartzNumber k K (d + 1) (d + 1 - i) = novikSwartzNumber k K (d + 1) i :=
  (isHomologyManifold_of_chartedSpace_ringHom k e).isSemiEulerian.novikSwartzNumber_sub
    (hasBettiSymmetry_of_orientation k o finrank_euclideanSpace_fin hne e) hne hi
    (Nat.lt_succ_of_le hid)

/-- **The Dehn–Sommerville equations in characteristic two** for all triangulated closed manifolds:
`h''_{d+1-i}(K) = h''_i(K)` for `1 ≤ i ≤ d`. -/
theorem novikSwartzNumber_sub_of_chartedSpace (k : Type*) [Field k] [CharP k 2] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    novikSwartzNumber k K (d + 1) (d + 1 - i) = novikSwartzNumber k K (d + 1) i :=
  novikSwartzNumber_sub_of_charTwo (isHomologyManifold_of_chartedSpace_ringHom k e) hne hi hid

/-- **The g-theorem for triangulated manifolds in characteristic two**: the numbers `g_0 = 1` and
`g_i = h''_i - h''_{i-1}` for `1 ≤ i ≤ (d + 1) / 2` are an M-sequence. -/
theorem exists_isMSequence_of_chartedSpace (k : Type*) [Field k] [CharP k 2] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) (hd : d ≠ 0) : ∃ g : ℕ → ℕ, GTheorem.IsMSequence g ∧ g 0 = 1 ∧
      (∀ i, 2 * (i + 1) ≤ d + 1 → (g (i + 1) : ℤ) =
        novikSwartzNumber k K (d + 1) (i + 1) - novikSwartzNumber k K (d + 1) i) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 :=
  exists_isMSequence_of_isHomologyManifold (isHomologyManifold_of_chartedSpace_ringHom k e) hne hd

end Triangulations

/-! ### Kühnel's bound -/

section Middle

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {m : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]

/-- **Kühnel's bound for oriented manifolds.** Let `K` be a triangulation with `n` vertices of a
closed oriented manifold `M` of dimension `2 m ≥ 2`, and let `F` be a field. Then
`(2m+1 choose m+1) dim H_m(M; F) ≤ binom (n - m - 2) (m + 1)`. -/
theorem choose_mul_finrank_homology_le_of_orientation [CompactSpace M] (F : Type) [Field F]
    (hm : m ≠ 0) (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin (2 * m))) (2 * m))
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) :
    (2 * m + 1).choose (m + 1) * finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≤ (K.faceCount 0 - m - 2).choose (m + 1) := by
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero]
  exact (isHomologyManifold_of_chartedSpace_ringHom F e).choose_mul_middle_le hm
    (hasBettiSymmetry_of_orientation F o finrank_euclideanSpace_fin hne e) hne

/-- **Kühnel's bound for all closed manifolds in characteristic two.** Let `K` be a triangulation
with `n` vertices of a closed manifold `M` of dimension `2 m ≥ 2`, and let `F` be a field of
characteristic two. Then `(2m+1 choose m+1) dim H_m(M; F) ≤ binom (n - m - 2) (m + 1)`. -/
theorem choose_mul_finrank_homology_le (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0) (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) :
    (2 * m + 1).choose (m + 1) * finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≤ (K.faceCount 0 - m - 2).choose (m + 1) := by
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero]
  exact (isHomologyManifold_of_chartedSpace_ringHom F e).choose_mul_middle_le_of_charTwo hm hne

end Middle

end Main

end TopComb.ManifoldFaceNumbers
