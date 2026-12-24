module

public import TopComb.AdditiveInvariant.Over.FiberOrbit
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler

/-!
# `Z(f, α)/Aut(α)` is a finite CW complex

Let `G` be a compact group in which the normalizer `NH` has finitely many orbits on `(G/K)^H` for
all closed subgroups (`FiniteFixedOrbits`), `f : Z → X` a `G`-map from a finite `G`-complex and
`α : G/H → X` an object of the component category. The map `Z(f, α)/Aut(α) → Z^H/NH` is a
homeomorphism onto a subset which is open and closed, hence onto a subcomplex of the finite CW
complex `Z^H/NH`. (T. tom Dieck, *Transformation Groups*, p. 232, uses that `Z(f, α)/Aut(α)` is a
compact ENR.)

* `TopComb.exists_subcomplex_of_isClopen`, `finiteCWType_of_isClopen`: an open and closed
  subset of a CW complex is a subcomplex.
* `TopComb.FiniteGComplex.finiteCWType_fiberOrbit`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction TauCeti Metric

namespace TopComb

universe u

/-- An open and closed subset of a CW complex is a subcomplex. -/
theorem exists_subcomplex_of_isClopen {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] {W : Set Y} (hW : IsClopen W) :
    ∃ E : CWComplex.Subcomplex (univ : Set Y), (E : Set Y) = W := by
  have hcell : ∀ (n : ℕ) (e : RelCWComplex.cell (univ : Set Y) n) (w : Y), w ∈ W →
      w ∈ RelCWComplex.closedCell n e → RelCWComplex.closedCell n e ⊆ W := by
    intro n e w hw hwe
    have h1 : IsPreconnected (RelCWComplex.closedCell (C := (univ : Set Y)) n e) :=
      ((convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected).image _
        (RelCWComplex.continuousOn n e)
    exact h1.subset_isClopen hW ⟨w, hwe, hw⟩
  refine ⟨⟨W, fun n ↦ {e | RelCWComplex.closedCell n e ⊆ W}, hW.1, ?_⟩, rfl⟩
  rw [empty_union]
  refine Subset.antisymm (iUnion₂_subset fun n e ↦
    (RelCWComplex.openCell_subset_closedCell n _).trans e.2) fun w hw ↦ ?_
  have h2 : w ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set Y) n), RelCWComplex.openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    trivial
  obtain ⟨n, e, he⟩ := mem_iUnion₂.1 h2
  exact mem_iUnion₂.2 ⟨n, ⟨e, hcell n e w hw (RelCWComplex.openCell_subset_closedCell n e he)⟩, he⟩

/-- An open and closed subset of a finite CW complex has finite CW type. -/
theorem finiteCWType_of_isClopen {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] {W : Set Y} (hW : IsClopen W) :
    FiniteCWType W := by
  obtain ⟨E, rfl⟩ := exists_subcomplex_of_isClopen hW
  exact .of_cwComplex _

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace FiniteGComplex

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

/-- The CW structure of `Z^H/NH` is finite. -/
theorem exists_finite_cwComplex_fixedOrbitSpace (Z : FiniteGComplex G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : T2Space (FixedOrbitSpace H Z.space) ∧
      ∃ _ : CWComplex (univ : Set (FixedOrbitSpace H Z.space)),
        RelCWComplex.Finite (univ : Set (FixedOrbitSpace H Z.space)) := by
  obtain ⟨hT, C, hC⟩ := Z.exists_fixedOrbitCW hH
  have hF : ∀ n (j : Z.complex.cell n), Finite ((Z.complex.cells n).FixedOrbit H j) := fun n j ↦
    FiniteFixedOrbits.finite _ _ hH ((Z.complex.cells n).isClosed_isotropy j)
  have hX : Finite (Σ n, Z.complex.cell n) := Z.finite
  have hfin : Finite (Σ n, RelCWComplex.cell (univ : Set (FixedOrbitSpace H Z.space)) n) :=
    Finite.of_equiv (Σ p : Σ n, Z.complex.cell n, (Z.complex.cells p.1).FixedOrbit H p.2)
      ((Equiv.sigmaAssoc fun n j ↦ (Z.complex.cells n).FixedOrbit H j).trans
        (Equiv.sigmaCongrRight fun n ↦ (hC n).some.symm))
  exact ⟨hT, C, RelCWComplex.finite_of_finite_cells hfin⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- `Z^H` is covered by the `NH`-translates of finitely many disks. -/
theorem exists_disks_fixedSet (Z : FiniteGComplex G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ (ι : Type u) (_ : Finite ι) (d : ι → ℕ) (ψ : ∀ i, C(CubeDisk (d i), Z.space)),
      (∀ i x, ψ i x ∈ fixedSet H Z.space) ∧ ∀ z ∈ fixedSet H Z.space,
        ∃ n ∈ Subgroup.normalizer (H : Set G), ∃ i x, n • ψ i x = z := by
  have hF : ∀ n (j : Z.complex.cell n), Finite ((Z.complex.cells n).FixedOrbit H j) := fun n j ↦
    FiniteFixedOrbits.finite _ _ hH ((Z.complex.cells n).isClosed_isotropy j)
  have hX : Finite (Σ n, Z.complex.cell n) := Z.finite
  refine ⟨Σ p : Σ n, Z.complex.cell n, (Z.complex.cells p.1).FixedOrbit H p.2, inferInstance,
    fun i ↦ i.1.1, fun i ↦ ⟨fun x ↦ (Z.complex.cells i.1.1).fixedRep H i.2 •
      Z.complex.charMap i.1.1 i.1.2 x, by fun_prop⟩, fun i x k hk ↦
      (Z.complex.cells i.1.1).fixedRep_smul_charMap_mem H i.2 x ⟨k, hk⟩, fun z hz ↦ ?_⟩
  obtain ⟨n, j, g, x, hx, rfl⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
  obtain ⟨o, m, k, hk, rfl⟩ := (Z.complex.cells n).exists_eq_mul_fixedRep_mul H
    ((Z.complex.cells n).mem_fixedPointsNormalizer_of_smul_charMap_mem H hx fun k ↦ hz k.1 k.2)
  refine ⟨m, m.2, ⟨⟨n, j⟩, o⟩, x, ?_⟩
  change (m : G) • (Z.complex.cells n).fixedRep H o • (Z.complex.cells n).charMap j x = _
  rw [mul_smul, mul_smul, (Z.complex.cells n).smul_charMap j k hk]

/-- **`Z(f, α)/Aut(α)` is homeomorphic to a finite CW complex**, for a `G`-map `f : Z → X` from a
finite `G`-complex. -/
theorem finiteCWType_fiberOrbit (Z : FiniteGComplex G) {X : GSpaceCat.{u} G}
    (α : OrbitComponent G X) (f : Z.space ⟶ X) : FiniteCWType (FiberOrbit α f) := by
  obtain ⟨hT, C, hC⟩ := Z.exists_finite_cwComplex_fixedOrbitSpace α.isClosed_sub
  obtain ⟨ι, hι, d, ψ, hψ, hcov⟩ := Z.exists_disks_fixedSet α.isClosed_sub
  -- points of one disk lie over one component
  have hj : ∀ i x y, JoinedIn (fixedSet α.sub X) (f.toFun (ψ i x)) (f.toFun (ψ i y)) := by
    intro i x y
    have h1 : PathConnectedSpace (CubeDisk (d i)) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : Fin (d i) → ℝ) 1).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨γ⟩ := h1.joined x y
    refine ⟨(γ.map (ψ i).continuous).map f.toFun.continuous, fun t k hk ↦ ?_⟩
    change k • f.toFun (ψ i (γ t)) = f.toFun (ψ i (γ t))
    rw [← f.map_smul, hψ i _ k hk]
  -- the map to `Z^H/NH`
  let π : FiberOrbit α f → FixedOrbitSpace α.sub Z.space :=
    Quotient.lift (s := orbitRel α.stabilizer (α.fiber f))
      (fun z ↦ (Quotient.mk _ ⟨z.1, z.2.1⟩ : FixedOrbitSpace α.sub Z.space)) (by
      rintro _ b ⟨n, rfl⟩
      exact Quotient.sound (s := orbitRel _ _) ⟨⟨n, n.2.1⟩, rfl⟩)
  have hπ : ∀ z : α.fiber f, π (FiberOrbit.mk z) = Quotient.mk _ ⟨z.1, z.2.1⟩ := fun _ ↦ rfl
  have hπc : Continuous π := by
    rw [FiberOrbit.isOpenQuotientMap_mk.isQuotientMap.continuous_iff]
    exact continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hπi : Function.Injective π := by
    intro p q hpq
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective p
    obtain ⟨w, rfl⟩ := FiberOrbit.mk_surjective q
    obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (α.sub : Set G),
      n • (⟨w.1, w.2.1⟩ : fixedSubMulAction α.sub Z.space) = ⟨z.1, z.2.1⟩ := Quotient.exact hpq
    exact FiberOrbit.mk_eq_mk_iff.2 ⟨n, n.2, congrArg Subtype.val hn⟩
  -- the disks which meet the orbit of `Z(f, α)`
  let good : Set ι := {i | ∃ n ∈ Subgroup.normalizer (α.sub : Set G), ∀ x, n • ψ i x ∈ α.fiber f}
  have hgood : ∀ i x, ∀ n ∈ Subgroup.normalizer (α.sub : Set G), n • ψ i x ∈ α.fiber f →
      ∀ y, n • ψ i y ∈ α.fiber f := by
    intro i x n hn h y
    refine ⟨smul_mem_fixedSet_of_mem_normalizer hn (hψ i y), ?_⟩
    refine (OrbitComponent.mem_component_iff_joinedIn h.2).2 ?_
    rw [f.map_smul, f.map_smul]
    exact (hj i x y).smul_fixedSet fun k hk ↦ (Subgroup.mem_normalizer_iff''.1 hn k).1 hk
  let D : ι → Set (FixedOrbitSpace α.sub Z.space) := fun i ↦
    range fun x ↦ Quotient.mk _ (⟨ψ i x, hψ i x⟩ : fixedSubMulAction α.sub Z.space)
  have hDc : ∀ i, IsClosed (D i) := fun i ↦ (isCompact_range
    (continuous_quotient_mk'.comp ((ψ i).continuous.subtype_mk _))).isClosed
  have hrange : range π = ⋃ i ∈ good, D i := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
      obtain ⟨n, hn, i, x, hz⟩ := hcov z z.2.1
      refine mem_iUnion₂.2 ⟨i, ⟨n, hn, hgood i x n hn (hz ▸ z.2)⟩, x, ?_⟩
      refine (Quotient.sound (s := orbitRel _ _) ⟨⟨n, hn⟩, Subtype.ext hz⟩ : _ = _).symm
    · intro hp
      obtain ⟨i, ⟨n, hn, h⟩, x, rfl⟩ := mem_iUnion₂.1 hp
      exact ⟨FiberOrbit.mk ⟨_, h x⟩, Quotient.sound (s := orbitRel _ _) ⟨⟨n, hn⟩, rfl⟩⟩
  have hcompl : (range π)ᶜ = ⋃ i ∈ goodᶜ, D i := by
    ext p
    constructor
    · intro hp
      induction p using Quotient.inductionOn with
      | _ z =>
        obtain ⟨n, hn, i, x, hz⟩ := hcov z.1 z.2
        have h1 : (Quotient.mk _ z : FixedOrbitSpace α.sub Z.space) ∈ D i :=
          ⟨x, (Quotient.sound (s := orbitRel _ _) ⟨⟨n, hn⟩, Subtype.ext hz⟩ : _ = _).symm⟩
        refine mem_iUnion₂.2 ⟨i, fun hi ↦ hp ?_, h1⟩
        rw [hrange]
        exact mem_iUnion₂.2 ⟨i, hi, h1⟩
    · intro hp
      obtain ⟨i, hi, x, rfl⟩ := mem_iUnion₂.1 hp
      rintro ⟨q, hq⟩
      obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (α.sub : Set G),
        n • (⟨ψ i x, hψ i x⟩ : fixedSubMulAction α.sub Z.space) = ⟨z.1, z.2.1⟩ :=
          Quotient.exact hq
      have hn' : (n : G) • ψ i x = z.1 := congrArg Subtype.val hn
      exact hi ⟨n, n.2, hgood i x n n.2 (hn' ▸ z.2)⟩
  have hclopen : IsClopen (range π) := by
    refine ⟨?_, isClosed_compl_iff.1 ?_⟩
    · rw [hrange]
      exact (toFinite good).isClosed_biUnion fun i _ ↦ hDc i
    · rw [hcompl]
      exact (toFinite goodᶜ).isClosed_biUnion fun i _ ↦ hDc i
  -- compactness
  have hcomp : CompactSpace (FiberOrbit α f) := by
    choose! n hn hnf using fun i (hi : i ∈ good) ↦ hi
    have : (univ : Set (FiberOrbit α f)) =
        ⋃ i : good, range fun x ↦ FiberOrbit.mk ⟨n i • ψ i x, hnf i i.2 x⟩ := by
      refine (eq_univ_of_forall fun p ↦ ?_).symm
      have h1 : π p ∈ ⋃ i ∈ good, D i := hrange ▸ mem_range_self p
      obtain ⟨i, hi, x, hx⟩ := mem_iUnion₂.1 h1
      refine mem_iUnion.2 ⟨⟨i, hi⟩, x, hπi ?_⟩
      rw [← hx]
      exact Quotient.sound (s := orbitRel _ _) ⟨⟨n i, hn i hi⟩, rfl⟩
    refine ⟨this ▸ isCompact_iUnion fun i ↦ isCompact_range ?_⟩
    exact FiberOrbit.continuous_mk.comp (((ψ i).continuous.const_smul _).subtype_mk _)
  have := finiteCWType_of_isClopen hclopen
  exact (hπc.isClosedEmbedding hπi).isEmbedding.toHomeomorph.finiteCWType

end FiniteGComplex

end TopComb
