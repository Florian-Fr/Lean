module

public import Mathlib.GroupTheory.CosetCover
public import TopComb.Arrangement.GoreskyMacPherson
public import TopComb.Examples.SubspaceArrangement

/-!
# The formula of Goresky and MacPherson for subspace arrangements

Let `k` be an algebra over `ℝ`, for instance `ℝ` or `ℂ`, and let `A` be a finite arrangement of
`k`-linear subspaces of a finite-dimensional space `V` with the complement `M`. For every ring `R`,
every `R`-module `N` and every `i ≥ 0`,

`H̃ⁱ(M; N) ≅ ⨁_{x ∈ L_A, x > 0̂} H̃_{codim_ℝ(x) - i - 2}(Δ(0̂, x); N)`,

where `L_A` is the intersection lattice and `codim_ℝ(x)` the real codimension of the subspace `x`
(`TopComb.nonempty_reducedCohomology_arrangementComplement_equiv`). There is no condition on the
members of the arrangement: the whole space can be a member, and the arrangement can be empty.

The lattice of the intersections, ordered by inclusion, is a system of subspaces in the sense of
`TopComb.FlatSystem` (`TopComb.arrangementFlatSystem`), because a vector space over `ℝ` is not the
union of finitely many proper subspaces.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Module SSet

namespace TopComb

variable {ι k V : Type} [Ring k] [Algebra ℝ k] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module k V] [IsScalarTower ℝ k V]

section Vector

omit [IsScalarTower ℝ k V] in
/-- A real vector space `K` is not the union of finitely many subspaces that do not contain it. -/
theorem exists_mem_forall_notMem {κ : Type*} [Finite κ] (K : Submodule ℝ V)
    (B : κ → Submodule ℝ V) (h : ∀ j, ¬ K ≤ B j) : ∃ v ∈ K, ∀ j, v ∉ B j := by
  classical
  have := Fintype.ofFinite κ
  by_contra! hc
  refine Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ)
    (s := Finset.univ.image fun j => (B j).comap K.subtype) (fun hT => ?_)
    (eq_univ_of_forall fun v => ?_)
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hT
    exact h j fun v hv => (hj.symm ▸ Submodule.mem_top : (⟨v, hv⟩ : K) ∈ (B j).comap K.subtype)
  · obtain ⟨j, hj⟩ := hc v v.2
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩

end Vector

variable (A : ι → Submodule k V)

/-- Every intersection of members of a finite family contains a vector that lies in no smaller
intersection. -/
theorem exists_flatVector [Finite ι] (a : intersections A) :
    ∃ v ∈ a.1, ∀ b : intersections A, b < a → v ∉ b.1 := by
  have : Finite (intersections A) := finite_range fun I : Set ι => ⨅ i ∈ I, A i
  obtain ⟨v, hv, h⟩ := exists_mem_forall_notMem (a.1.restrictScalars ℝ)
    (fun b : {b : intersections A // b < a} => b.1.1.restrictScalars ℝ)
    fun b hb => b.2.not_ge fun x hx => hb hx
  exact ⟨v, hv, fun b hb => h ⟨b, hb⟩⟩

/-- **The system of the intersections** of a finite family of linear subspaces, ordered by
inclusion. -/
def arrangementFlatSystem [Finite ι] : FlatSystem (intersections A) V where
  space a := a.1.restrictScalars ℝ
  mono _ _ h _ hx := h hx
  exists_mem_inf {a b v} ha hb := ⟨sInf {a, b}, sInf_le (by simp), sInf_le (by simp), by
    change v ∈ sInf (Subtype.val '' {a, b})
    rw [Submodule.mem_sInf]
    rintro _ ⟨c, rfl | rfl, rfl⟩
    exacts [ha, hb]⟩
  vector a := (exists_flatVector A a).choose
  vector_mem a := (exists_flatVector A a).choose_spec.1
  vector_notMem {a b} h := (exists_flatVector A _).choose_spec.2 _ h

/-- The subspace with the largest index is the whole space. -/
theorem arrangementFlatSystem_space_top [Finite ι] :
    (arrangementFlatSystem A).space ⊤ = ⊤ := by
  have h : (⊤ : intersections A).1 = ⊤ := IntersectionLattice.toSubmodule_bot (A := A)
  change (⊤ : intersections A).1.restrictScalars ℝ = ⊤
  rw [h, Submodule.restrictScalars_top]

/-- If no member of the family is the whole space, then the complement of the system of the
intersections is the complement of the family. -/
theorem complement_arrangementFlatSystem [Finite ι] (hA : ∀ i, A i ≠ ⊤) :
    (arrangementFlatSystem A).complement = arrangementComplement A := by
  have h : (⊤ : intersections A).1 = ⊤ := IntersectionLattice.toSubmodule_bot (A := A)
  ext v
  rw [FlatSystem.mem_complement, mem_arrangementComplement]
  constructor
  · intro hv i hi
    refine hv ⟨A i, apply_mem_intersections i⟩ (lt_top_iff_ne_top.2 fun h' => hA i ?_) hi
    exact (congrArg Subtype.val h').trans h
  · intro hv a ha hva
    obtain ⟨I, hI⟩ := a.2
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · refine ha.ne (Subtype.ext (hI.symm.trans ?_))
      rw [h]
      simp
    · refine hv i ((iInf₂_le (f := fun i _ => A i) i hi) ?_)
      rw [hI]
      exact hva

/-- The open interval above a flat, ordered by inclusion, is the open interval below it in the
intersection lattice, with the reversed order. -/
def dualIooEquiv (a : intersections A) :
    (Ioo a ⊤)ᵒᵈ ≃o Ioo (⊥ : IntersectionLattice A) (OrderDual.toDual a) where
  toFun b := ⟨OrderDual.toDual (OrderDual.ofDual b).1, (OrderDual.ofDual b).2.2,
    (OrderDual.ofDual b).2.1⟩
  invFun b := OrderDual.toDual ⟨OrderDual.ofDual b.1, b.2.2, b.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The real codimension of the subspace that belongs to an element of the intersection lattice. -/
def realCodim (x : IntersectionLattice A) : ℕ := finrank ℝ (V ⧸ x.toSubmodule)

/-- The codimension in the system of the intersections is the codimension over the real numbers. -/
theorem codim_arrangementFlatSystem [Finite ι] [FiniteDimensional ℝ V] (a : intersections A) :
    (arrangementFlatSystem A).codim a = realCodim A (OrderDual.toDual a) := by
  have h := (a.1.restrictScalars ℝ).finrank_quotient_add_finrank
  have h' : finrank ℝ (V ⧸ a.1.restrictScalars ℝ) = realCodim A (OrderDual.toDual a) := rfl
  rw [FlatSystem.codim]
  change finrank ℝ V - finrank ℝ (a.1.restrictScalars ℝ) = _
  lia

/-- The elements `a ≠ V` of the lattice of the intersections are the elements `x ≠ 0̂` of the
intersection lattice. -/
def iioTopEquiv : Iio (⊤ : intersections A) ≃ {x : IntersectionLattice A // x ≠ ⊥} where
  toFun a := ⟨OrderDual.toDual a.1, fun h => (mem_Iio.1 a.2).ne h⟩
  invFun x := ⟨OrderDual.ofDual x.1, (bot_lt_iff_ne_bot.2 x.2 : ⊥ < x.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The formula of Goresky and MacPherson for a finite family of proper subspaces. The subspaces can
be contained in each other. -/
theorem nonempty_reducedCohomology_equiv_of_ne_top [Finite ι] [FiniteDimensional ℝ V]
    (h : ∀ i, A i ≠ ⊤) (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (i : ℕ) :
    Nonempty (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of (arrangementComplement A)))
      i ≃ₗ[R] ∀ x : {x : IntersectionLattice A // x ≠ ⊥},
        augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2)) := by
  have : Finite (intersections A) := finite_range fun I : Set ι => ⨅ i ∈ I, A i
  have := Fintype.ofFinite (intersections A)
  obtain ⟨e⟩ := (arrangementFlatSystem A).nonempty_augCellCohomology_complement_equiv
    (arrangementFlatSystem_space_top A) R N i
  rw [FlatSystem.complementSimplices, complement_arrangementFlatSystem A h] at e
  exact ⟨e ≪≫ₗ LinearEquiv.piCongrRight (fun a =>
    augCellHomologyNerveEquiv R N (dualIooEquiv A a.1) _ ≪≫ₗ augCellHomologyCongr R N _ (by
      rw [codim_arrangementFlatSystem]
      rfl)) ≪≫ₗ
    LinearEquiv.piCongrLeft R (fun x : {x : IntersectionLattice A // x ≠ ⊥} =>
      augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2)) (iioTopEquiv A)⟩

/-- **The formula of Goresky and MacPherson**: for a finite arrangement `A` of `k`-linear subspaces
with the intersection lattice `L_A`, the reduced cohomology `H̃ⁱ(M_A; N)` of the complement is
isomorphic for `i ≥ 0` to the product over the elements `x > 0̂` of `L_A` of the reduced homology
groups of the order complexes of the open intervals `(0̂, x)` in degree `codim_ℝ(x) - i - 2`. -/
theorem nonempty_reducedCohomology_arrangementComplement_equiv [Finite ι] [FiniteDimensional ℝ V]
    (hA : IsLinearSubspaceArrangement A) (R : Type) [Ring R] (N : Type) [AddCommGroup N]
    [Module R N] (i : ℕ) :
    Nonempty (augCellCohomology R N (TopCat.toSSet.obj (TopCat.of (arrangementComplement A)))
      i ≃ₗ[R] ∀ x : {x : IntersectionLattice A // x ≠ ⊥},
        augCellHomology R N (nerve (Ioo ⊥ x.1)) ((realCodim A x.1 : ℤ) - i - 2)) := by
  by_cases h : ∃ j, A j = ⊤
  · obtain ⟨j, hj⟩ := h
    have hι : ∀ i, i = j := fun i => by_contra fun hi => hA j i (Ne.symm hi) (hj ▸ le_top)
    have h₁ : IsEmpty {x : IntersectionLattice A // x ≠ ⊥} := ⟨fun x => x.2 (by
      refine IntersectionLattice.toSubmodule_injective ?_
      obtain ⟨I, hI⟩ := (OrderDual.ofDual x.1).2
      rw [IntersectionLattice.toSubmodule_bot]
      refine hI.symm.trans (top_le_iff.1 (le_iInf₂ fun i _ => ?_))
      rw [hι i, hj])⟩
    have h₂ : IsEmpty (arrangementComplement A) := ⟨fun v =>
      mem_arrangementComplement.1 v.2 j (hj ▸ Submodule.mem_top)⟩
    have h₃ : IsEmpty ((TopCat.toSSet.obj (TopCat.of (arrangementComplement A))).obj
        (Opposite.op (SimplexCategory.mk 0))) :=
      ⟨fun s => h₂.false (TopCat.toSSetObj₀Equiv s)⟩
    have h₄ := subsingleton_augCellCohomology_of_isEmpty R N
      (TopCat.toSSet.obj (TopCat.of (arrangementComplement A))) (d := (i : ℤ)) (by lia)
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · push Not at h
    exact nonempty_reducedCohomology_equiv_of_ne_top A h R N i

/-! ### The homology of the complement -/

/-- The reduced cohomology of the order complex of the open interval `(0̂, x)` in the degree
`codim_ℝ(x) - q - 2`, with integral coefficients. -/
abbrev lowerIntervalCohomology (x : IntersectionLattice A) (q : ℕ) : ModuleCat.{0} ℤ :=
  augCellCohomology ℤ ℤ (nerve (Ioo ⊥ x)) ((realCodim A x : ℤ) - q - 2)

/-- The products of the cohomology groups of the intervals for the system of the intersections and
for the intersection lattice are isomorphic. -/
theorem nonempty_pi_intervalCohomology_equiv [Finite ι] [FiniteDimensional ℝ V] (q : ℕ) :
    Nonempty ((∀ a : Iio (⊤ : intersections A), (arrangementFlatSystem A).intervalCohomology a q) ≃+
      ∀ x : {x : IntersectionLattice A // x ≠ ⊥}, lowerIntervalCohomology A x.1 q) := by
  have e : ∀ a : Iio (⊤ : intersections A), (arrangementFlatSystem A).intervalCohomology a q ≃ₗ[ℤ]
      lowerIntervalCohomology A (iioTopEquiv A a).1 q := fun a =>
    (augCellCohomologyEquivOfIso ℤ ℤ
      (AcyclicCat.nerveIsoOfEquivalence (dualIooEquiv A a.1).equivalence) _).symm ≪≫ₗ
        augCellCohomologyCongr ℤ ℤ _ (by
          have h := codim_arrangementFlatSystem A a.1
          rw [FlatSystem.codim] at h
          rw [h]
          rfl)
  exact ⟨(AddEquiv.piCongrRight fun a => (e a).toAddEquiv).trans
    { Equiv.piCongrLeft (fun x : {x : IntersectionLattice A // x ≠ ⊥} =>
        lowerIntervalCohomology A x.1 q) (iioTopEquiv A) with
      map_add' := fun _ _ => rfl }⟩

/-- **The integral homology of the complement in positive degrees**: `H_q(M_A; ℤ)` is the product
over the elements `x > 0̂` of the intersection lattice of the reduced cohomology groups of the
order complexes of the open intervals `(0̂, x)` in degree `codim_ℝ(x) - q - 2`. -/
theorem nonempty_homology_arrangementComplement_equiv [Finite ι] [FiniteDimensional ℝ V]
    (h : ∀ i, A i ≠ ⊤) {q : ℕ} (hq : 0 < q) :
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) q
      (TopCat.of (arrangementComplement A)) ≃+
        ∀ x : {x : IntersectionLattice A // x ≠ ⊥}, lowerIntervalCohomology A x.1 q) := by
  have : Finite (intersections A) := finite_range fun I : Set ι => ⨅ i ∈ I, A i
  have := Fintype.ofFinite (intersections A)
  obtain ⟨e⟩ := (arrangementFlatSystem A).nonempty_homology_equiv_of_pos
    (arrangementFlatSystem_space_top A) hq
  obtain ⟨f⟩ := nonempty_pi_intervalCohomology_equiv A q
  rw [complement_arrangementFlatSystem A h] at e
  exact ⟨e.trans f⟩

/-- **The integral homology of the complement in degree zero**: `H₀(M_A; ℤ)` is the product of `ℤ`
and of the reduced cohomology groups of the order complexes of the open intervals `(0̂, x)` in
degree `codim_ℝ(x) - 2`, for `x > 0̂`. -/
theorem nonempty_homology_zero_arrangementComplement_equiv [Finite ι] [FiniteDimensional ℝ V]
    (h : ∀ i, A i ≠ ⊤) :
    Nonempty (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) 0
      (TopCat.of (arrangementComplement A)) ≃+
        ℤ × ∀ x : {x : IntersectionLattice A // x ≠ ⊥}, lowerIntervalCohomology A x.1 0) := by
  have : Finite (intersections A) := finite_range fun I : Set ι => ⨅ i ∈ I, A i
  have := Fintype.ofFinite (intersections A)
  obtain ⟨e⟩ := (arrangementFlatSystem A).nonempty_homology_zero_equiv
    (arrangementFlatSystem_space_top A)
  obtain ⟨f⟩ := nonempty_pi_intervalCohomology_equiv A 0
  rw [complement_arrangementFlatSystem A h] at e
  exact ⟨e.trans ((AddEquiv.refl ℤ).prodCongr f)⟩

end TopComb
