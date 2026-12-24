module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Arrangement.StrataCohomology
public import TopComb.Cohomology.AlexanderDuality.Duality

/-!
# The homology of the complement of a system of subspaces

Let `A` be a system of subspaces `W x` of `V`, indexed by a finite partially ordered set `L` with a
largest element `⊤` and `W ⊤ = V`, and let `M` be the complement of the union of the `W x` with
`x ≠ ⊤`. By duality and the computation of the cohomology of the union, the group `H_q(M; ℤ)` is the
product over `x ∈ L` of the cohomology with compact supports of the strata in degree `dim V - q`
(`TopComb.FlatSystem.nonempty_homology_complement_equiv`). Hence `H_q(M; ℤ)` for `q > 0` is the
product over `x ≠ ⊤` of the reduced cohomology groups of the order complexes of the open intervals
`(x, ⊤)` in degree `codim (W x) - q - 2`, and `H₀(M; ℤ)` has one further summand `ℤ`
(`TopComb.FlatSystem.nonempty_homology_equiv_of_pos`,
`TopComb.FlatSystem.nonempty_homology_zero_equiv`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology Module Opposite SSet TauCeti
open scoped OnePoint

namespace TopComb.FlatSystem

variable {L V : Type} [PartialOrder L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V)

/-- The complement of the union of the subspaces `W x`, `x ≠ ⊤`. -/
def complement : Set V := (⋃ a ∈ Iio (⊤ : L), (A.space a : Set V))ᶜ

omit [Fintype L] [FiniteDimensional ℝ V] in
/-- A vector belongs to the complement if and only if it lies in no subspace with an index `a < ⊤`.
-/
theorem mem_complement {v : V} : v ∈ A.complement ↔ ∀ a < ⊤, v ∉ A.space a := by
  simp [complement]

omit [Fintype L] [FiniteDimensional ℝ V] in
/-- The complement is not empty. -/
theorem nonempty_complement : Nonempty A.complement :=
  ⟨A.vector ⊤, A.mem_complement.2 fun _ h => A.vector_notMem h⟩

/-- The complement is open. -/
theorem isOpen_complement : IsOpen A.complement :=
  (Finite.isClosed_biUnion (toFinite _)
    fun a _ => (A.space a).isClosed_of_finiteDimensional).isOpen_compl

/-- The additive form of `TopComb.FlatSystem.nonempty_unionPartEquiv`. -/
theorem nonempty_unionPartAddEquiv [TopologicalSpace L] [DiscreteTopology L]
    (htop : A.space ⊤ = ⊤) {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    Nonempty (Cech.cohomology PUnit.{1} (OnePoint V) (A.unionPart (Iio ⊤)) M n ≃+
      ∀ x : L, Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} M n) :=
  (A.nonempty_unionPartEquiv htop M n).map fun e => e.toAddEquiv

/-- **Homology of the complement and strata**: `H_q(M; ℤ)` is the product of the cohomology groups
with compact supports of the strata in the degree `p` with `p + q = dim V`. -/
theorem nonempty_homology_complement_equiv [TopologicalSpace L] [DiscreteTopology L]
    (htop : A.space ⊤ = ⊤) {p q : ℕ} (h : p + q = finrank ℝ V) :
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of A.complement) ≃+
      ∀ x : L, Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} (ModuleCat.of ℤ ℤ) p) := by
  have : Nonempty A.complement := A.nonempty_complement
  let U : TopologicalSpace.Opens V := ⟨A.complement, A.isOpen_complement⟩
  have hU : Nonempty U := this
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) (E := V)
    (d := finrank ℝ V) rfl
  let j : TopCat.of U ⟶ TopCat.of (OnePoint V) :=
    TopCat.ofHom ⟨fun v => ((v : V) : OnePoint V), by fun_prop⟩
  have hj : IsOpenEmbedding j := OnePoint.isOpenEmbedding_coe.comp U.isOpenEmbedding'
  have hC : (range j)ᶜ = A.unionPart (Iio ⊤) := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      refine iff_of_true ?_ (A.infty_mem_unionPart _)
      rintro ⟨v, hv⟩
      exact OnePoint.coe_ne_infty _ hv
    | coe v =>
      rw [A.coe_mem_unionPart]
      constructor
      · intro hv
        by_contra h'
        push Not at h'
        exact hv ⟨⟨v, A.mem_complement.2 h'⟩, rfl⟩
      · rintro ⟨a, ha, hv⟩ ⟨w, hw⟩
        exact A.mem_complement.1 w.2 a ha (OnePoint.coe_injective hw ▸ hv)
  obtain ⟨e⟩ := A.nonempty_unionPartAddEquiv htop (ModuleCat.of ℤ ℤ) p
  exact ⟨(LinearEquiv.ofBijective _ (AlexanderDuality.bijective_duality
    (o.comap U.isOpenEmbedding') rfl (ModuleCat.of ℤ ℤ) hj hC p q h)).symm.toAddEquiv.trans e⟩

omit [Fintype L] in
/-- A product over `L` is the product of the factor of `⊤` and the product over the other elements.
-/
theorem nonempty_piTopEquiv (B : L → Type) [∀ x, AddCommGroup (B x)] :
    Nonempty ((∀ x, B x) ≃+ B ⊤ × ∀ x : Iio (⊤ : L), B x) := by
  classical
  let φ : (∀ x, B x) →+ B ⊤ × ∀ x : Iio (⊤ : L), B x :=
    { toFun := fun f => (f ⊤, fun x => f x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro f g h
    funext x
    by_cases hx : x = ⊤
    · subst hx
      exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨x, Ne.lt_top hx⟩
  · rintro ⟨b, f⟩
    refine ⟨fun x => if h : x = ⊤ then cast (congrArg B h.symm) b else f ⟨x, Ne.lt_top h⟩,
      Prod.ext ?_ (funext fun x => ?_)⟩
    · exact dite_eq_left rfl
    · exact dite_eq_right x.2.ne

/-- The reduced cohomology groups that occur in the formula for `H̃_q(M; ℤ)`: the reduced cohomology
of the order complex of the open interval `(x, ⊤)`, with the reversed order, in degree
`codim (W x) - q - 2`. -/
abbrev intervalCohomology (x : L) (q : ℕ) : ModuleCat.{0} ℤ :=
  augCellCohomology ℤ ℤ (nerve (Ioo x ⊤)ᵒᵈ)
    ((finrank ℝ V - finrank ℝ (A.space x) : ℕ) - (q : ℤ) - 2)

/-- The cohomology with compact supports of the stratum of `x ≠ ⊤` in the degree `p` with
`p + q = dim V`. -/
theorem nonempty_stratum_equiv_intervalCohomology [TopologicalSpace L] {x : L} (hx : x ≠ ⊤)
    {p q : ℕ} (h : p + q = finrank ℝ V) :
    Nonempty (Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} (ModuleCat.of ℤ ℤ) p ≃+
      A.intervalCohomology x q) := by
  obtain ⟨e⟩ := A.nonempty_stratumEquiv hx p
  have h' : finrank ℝ (A.space x) ≤ finrank ℝ V := Submodule.finrank_le _
  exact ⟨(e ≪≫ₗ augCellCohomologyCongr ℤ ℤ _ (by lia)).toAddEquiv⟩

/-- **Homology of the complement in positive degrees**: `H_q(M; ℤ)` is the product over `x ≠ ⊤` of
the reduced cohomology groups `H̃^{codim (W x) - q - 2}` of the open intervals `(x, ⊤)`. -/
theorem nonempty_homology_equiv_of_pos (htop : A.space ⊤ = ⊤) {q : ℕ} (hq : 0 < q) :
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of A.complement) ≃+
      ∀ x : Iio (⊤ : L), A.intervalCohomology x q) := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  rcases le_or_gt q (finrank ℝ V) with h | h
  · have h₁ : finrank ℝ V - q + q = finrank ℝ V := Nat.sub_add_cancel h
    obtain ⟨e⟩ := A.nonempty_homology_complement_equiv htop h₁
    obtain ⟨f⟩ := nonempty_piTopEquiv fun x : L =>
      Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} (ModuleCat.of ℤ ℤ) (finrank ℝ V - q)
    have g := fun x : Iio (⊤ : L) =>
      (A.nonempty_stratum_equiv_intervalCohomology x.2.ne h₁).some
    have h₀ : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint (A.stratum ⊤)) {∞}
        (ModuleCat.of ℤ ℤ) (finrank ℝ V - q)) := by
      have := Cech.subsingleton_cohomology_normed (ModuleCat.of ℤ ℤ) V
        (p := finrank ℝ V - q) (by lia)
      exact (Cech.onePointEquiv (ModuleCat.of ℤ ℤ) (finrank ℝ V - q)
        (A.topStratumHomeomorph htop).symm).injective.subsingleton
    let u := @uniqueOfSubsingleton _ h₀ 0
    exact ⟨(e.trans f).trans (AddEquiv.uniqueProd.trans (AddEquiv.piCongrRight g))⟩
  · let U : TopologicalSpace.Opens V := ⟨A.complement, A.isOpen_complement⟩
    have h₁ : Subsingleton (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) q
        (TopCat.of A.complement)) := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomology_of_lt (M := U) (E := V) (ModuleCat.of ℤ ℤ) rfl h)
    have h₂ : ∀ x : Iio (⊤ : L), Subsingleton (A.intervalCohomology x q) := fun x =>
      subsingleton_augCellCohomology_of_lt ℤ ℤ _ (by lia)
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => (add_zero _).symm⟩⟩

/-- **Homology of the complement in degree zero**: `H₀(M; ℤ)` is the product of `ℤ` and the reduced
cohomology groups `H̃^{codim (W x) - 2}` of the open intervals `(x, ⊤)`. -/
theorem nonempty_homology_zero_equiv (htop : A.space ⊤ = ⊤) :
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) 0 (TopCat.of A.complement) ≃+
      ℤ × ∀ x : Iio (⊤ : L), A.intervalCohomology x 0) := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have h₁ : finrank ℝ V + 0 = finrank ℝ V := add_zero _
  obtain ⟨e⟩ := A.nonempty_homology_complement_equiv htop h₁
  obtain ⟨f⟩ := nonempty_piTopEquiv fun x : L =>
    Cech.cohomology PUnit.{1} (OnePoint (A.stratum x)) {∞} (ModuleCat.of ℤ ℤ) (finrank ℝ V)
  have g := fun x : Iio (⊤ : L) =>
    (A.nonempty_stratum_equiv_intervalCohomology x.2.ne h₁).some
  obtain ⟨u⟩ := Cech.nonempty_normedEquiv (ModuleCat.of ℤ ℤ) V
  let u' := (Cech.onePointEquiv (ModuleCat.of ℤ ℤ) (finrank ℝ V)
    (A.topStratumHomeomorph htop).symm ≪≫ₗ u).toAddEquiv
  exact ⟨(e.trans f).trans (u'.prodCongr (AddEquiv.piCongrRight g))⟩

end TopComb.FlatSystem
