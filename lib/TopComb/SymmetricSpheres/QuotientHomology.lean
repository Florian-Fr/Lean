module

public import TopComb.ManifoldFaceNumbers.Manifolds
public import TopComb.Smith.ExercisesIIIFiniteGeneration
public import TopComb.Smith.QuotientSphere
public import TopComb.Smith.Singular

/-!
# The Betti numbers of the quotient of a homology sphere by a free action

Let `K` be a finite simplicial complex that is a homology sphere of dimension `d` over the field
with `p` elements, in the strong sense that includes the links, and let the group `G` of prime order
`p` act regularly on `K` without fixed vertices. The numbers `dim H_i(K/G; 𝔽_p)` are `1` for
`0 ≤ i ≤ d`, as for the real projective spaces and the lens spaces. This is a case of Exercise III.3
of G. E. Bredon, *Introduction to Compact Transformation Groups*; the file translates the statement
to the reduced homology that occurs in the theory of face numbers
(`TopComb.SymmetricSpheres.finrank_homologyOfCard_quotient`).
-/

@[expose] public section

open Module PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.FaceRing TopComb.Smith
  TopComb.FaceRingLocalCohomology TopComb.ManifoldFaceNumbers TopComb.MonomialIdeals
  TopComb.PolyhedralProducts

namespace TopComb.SymmetricSpheres

variable {V : Type} [Finite V] {p : ℕ} [Fact p.Prime]

/-- The dimensions of the homology of the relative chain complex of `(K, ∅)` and of the reduced
homology of `K`. -/
theorem finrank_relChainComplex_homology [LinearOrder V] (K : AbstractSimplicialComplex V)
    (hne : K.toPreAbstractSimplicialComplex ≠ ⊥) (j : ℕ) :
    finrank (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) =
      finrank (ZMod p) (homologyOfCard (ZMod p) (augFaces K.toPreAbstractSimplicialComplex)
        (j + 1)) + if j = 0 then 1 else 0 := by
  rw [(relHomologyBotEquivSingular (ZMod p) K j).finrank_eq,
    ← finrank_singularHomology_poly (ZMod p) hne (Nerve.realizationHomeomorph K).symm j]

/-- A complex whose links and which itself are homology spheres is a homology sphere in the sense of
Smith theory. -/
theorem isModHomologySphere_of_isGorensteinStar [LinearOrder V] {K : AbstractSimplicialComplex V}
    {d : ℕ} (hK : IsGorensteinStar (ZMod p) K.toPreAbstractSimplicialComplex d) :
    IsModHomologySphere p K d := by
  intro j
  have hfin : FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) := by
    have hc : Finite (RelCell K ⊥ j) :=
      Finite.of_injective (fun c : RelCell K ⊥ j => c.cell.1.1) fun _ _ h =>
        RelCell.ext (AbstractSimplicialComplex.RealizationCell.ext h)
    have hX : Module.Finite (ZMod p) ((relChainComplex K ⊥ (ZMod p)).X j) := by
      change Module.Finite (ZMod p) (RelCell K ⊥ j →₀ ZMod p)
      infer_instance
    have hX' : Module.Finite (ZMod p) ((relChainComplex K ⊥ (ZMod p)).sc j).X₂ := hX
    have hH : Module.Finite (ZMod p)
        ((relChainComplex K ⊥ (ZMod p)).sc j).moduleCatLeftHomologyData.H := by
      change Module.Finite (ZMod p) (LinearMap.ker
        ((relChainComplex K ⊥ (ZMod p)).sc j).g.hom ⧸ LinearMap.range
          ((relChainComplex K ⊥ (ZMod p)).sc j).moduleCatToCycles)
      infer_instance
    exact Module.Finite.equiv
      ((relChainComplex K ⊥ (ZMod p)).sc j).moduleCatHomologyIso.toLinearEquiv.symm
  have h0 := hK.2 ∅ empty_mem_augFaces
  rw [link_empty, Finset.card_empty, Nat.sub_zero] at h0
  rw [rankENat_eq_finrank, finrank_relChainComplex_homology K hK.ne_bot]
  have h1 : finrank (ZMod p) (homologyOfCard (ZMod p) (augFaces K.toPreAbstractSimplicialComplex)
      (j + 1)) = if j = d then 1 else 0 := by
    rcases lt_trichotomy j d with hj | rfl | hj
    · rw [ite_eq_right hj.ne]
      exact finrank_homologyOfCard_eq_zero_iff.mpr (isAcyclicBelow_iff.mp h0.1 _ (by omega))
    · rw [ite_eq_left rfl, finrank_homologyOfCard_top fun σ hσ => ?_]
      · exact h0.2 _
      · rcases hσ with rfl | hσ
        · simp
        · exact hK.1 σ hσ
    · rw [ite_eq_right hj.ne']
      refine finrank_homologyOfCard_of_faces_eq_empty (Set.eq_empty_of_forall_notMem ?_)
      rintro σ ⟨rfl | hσ, hc⟩
      · simp at hc
      · have := hK.1 σ hσ
        omega
  rw [h1, add_comm]

/-- **The Betti numbers of the quotient of a homology sphere by a free action** (compare Bredon,
*Introduction to Compact Transformation Groups*, Exercise III.3): the reduced homology of `K/G` over
the field with `p = |G|` elements, on the chains with `j` vertices, has dimension `1` for
`2 ≤ j ≤ d + 1` and vanishes for the other `j`. -/
theorem finrank_homologyOfCard_quotient {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
    [MulAction G V] [IsRegularAction K G] [DecidableEq V]
    [LinearOrder (MulAction.orbitRel.Quotient G V)] {d : ℕ} (hG : Nat.card G = p)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hK : IsGorensteinStar (ZMod p) K.toPreAbstractSimplicialComplex d) (j : ℕ) :
    finrank (ZMod p) (homologyOfCard (ZMod p)
      (augFaces (K.quotient G).toPreAbstractSimplicialComplex) j) =
        if 2 ≤ j ∧ j ≤ d + 1 then 1 else 0 := by
  have hV : Finite (MulAction.orbitRel.Quotient G V) := Quotient.finite _
  have hne : (K.quotient G).toPreAbstractSimplicialComplex ≠ ⊥ := by
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK.ne_bot
    intro h
    have h1 : σ.image (orbitQuotMk G) ∈ (K.quotient G).toPreAbstractSimplicialComplex :=
      mem_quotient_iff_image.mpr ⟨σ, hσ, rfl⟩
    rw [h] at h1
    exact notMem_bot h1
  cases j with
  | zero =>
    rw [ite_eq_right (by omega)]
    have := Fintype.ofFinite (MulAction.orbitRel.Quotient G V)
    exact ManifoldFaceNumbers.finrank_homologyOfCard_zero hne
  | succ j =>
    obtain ⟨g, hg⟩ := exists_generator_of_card_eq_prime hG
    have hempty := isEmpty_fixedPoints_of_free hfree (ne_one_of_generator hG hg)
    have key : rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology j) =
        if j ≤ d then 1 else 0 := by
      rename_i oQ
      let oQ' := orbitQuotientLinearOrder G V
      let oV := orbitLinearOrder G V
      have := isOrbitOrder_orbitLinearOrder G V
      obtain rfl := Subsingleton.elim ‹DecidableEq V› oV.toDecidableEq
      rw [rankENat_homology_order_switch oQ oQ']
      exact rankENat_quotient_homology_of_isEmpty (SmithHypotheses.of_isRegularAction hG hg)
        ⟨d + 1, hK.1⟩ (isModHomologySphere_of_isGorensteinStar hK) j
    have hfin : FiniteDimensional (ZMod p)
        ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology j) :=
      finiteDimensional_of_rankENat_lt_top (by
        rw [key]
        split_ifs <;> simp)
    rw [rankENat_eq_finrank, finrank_relChainComplex_homology (K.quotient G) hne] at key
    have key' : finrank (ZMod p) (homologyOfCard (ZMod p)
        (augFaces (K.quotient G).toPreAbstractSimplicialComplex) (j + 1)) +
          (if j = 0 then 1 else 0) = if j ≤ d then 1 else 0 := by
      exact_mod_cast key
    split_ifs at key' ⊢ <;> omega

end TopComb.SymmetricSpheres
