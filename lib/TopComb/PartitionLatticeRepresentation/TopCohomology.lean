module

public import TopComb.ConfigurationCohomology.Equivariance
public import TopComb.PartitionLatticeRepresentation.ArnoldRelation
public import TopComb.PartitionLatticeRepresentation.Comparison
public import TopComb.PartitionLatticeRepresentation.ForestCount

/-!
# The top cohomology of the configuration space and the homology of the partition lattice

Let `V` be a real vector space of dimension `d ≥ 2`, let `ι` be a set with `n ≥ 1` elements, and let
`F(V, ι)` be the space of the injective families `x : ι → V`. The top cohomology
`H^{(d-1)(n-1)}(F(V, ι); R)` and the homology `H̃_{n-3}(Π̄_ι; R)` of the partition lattice are
representations of the group of the permutations of `ι`, for every commutative ring `R`. This module
proves that they are isomorphic up to the character `sign^d`:

`H^{(d-1)(n-1)}(F(V, ι); R) ≅ sign^d ⊗ H̃_{n-3}(Π̄_ι; R)`.

The character `sign^d` is the determinant of the permutation of the coordinates of `V^ι`. A
permutation `σ` acts on the cohomology by the pullback along `x ↦ x ∘ σ`, that is, along the action
of `σ⁻¹` on `F(V, ι)`.

## Main definitions and results

* `configurationClass R φ u`: the class `α u₀ u₁ * α u₁ u₂ * ⋯` for a word `u`, where `α i j` is the
  class of the direction of `x i - x j`.
* `exists_basis_configurationClass`: the classes of the words that begin with a given element are a
  basis of the top cohomology.
* `exists_topCohomologyEquiv`: the isomorphism; it maps the class of the cycle `ρ_u` of a word `u`
  to `sign(u)^d • configurationClass R φ u`.
* `exists_linearEquiv_topCohomology`: the isomorphism, without reference to words.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
* F. R. Cohen, L. R. Taylor, *On the representation theory associated to the cohomology of
  configuration spaces*, Contemp. Math. 146 (1993), 91–109.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing
  TopComb.ConfigurationCohomology

namespace TopComb.PartitionRep

/-! ### Algebra -/

theorem IsArnoldSystem.map {ι A B : Type*} [Ring A] [Ring B] {ε : ℤˣ} {π : Setoid ι}
    {α : ι → ι → A} (h : IsArnoldSystem ε π α) (F : A →+* B) :
    IsArnoldSystem ε π fun i j => F (α i j) where
  comm i j k l := by
    rw [← map_mul, h.comm, Units.smul_def, map_zsmul, map_mul, Units.smul_def]
  symm i j := by rw [h.symm, map_neg, Units.smul_def, map_zsmul, Units.smul_def]
  arnold h₁ h₂ h₃ h₄ h₅ := by
    rw [← map_mul, h.arnold h₁ h₂ h₃ h₄ h₅, map_add, Units.smul_def, map_zsmul, map_mul, map_mul,
      Units.smul_def]

/-- A family that generates a free module and has the same number of elements as a basis is a
basis. -/
theorem exists_basis_of_top_le_span {R M D W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Finite D] [Finite W] (b : Module.Basis D R M) (w : W → M) (hw : ⊤ ≤ Submodule.span R (range w))
    (h : Nat.card W = Nat.card D) : ∃ b' : Module.Basis W R M, ⇑b' = w := by
  let e : (W →₀ R) ≃ₗ[R] M :=
    (Finsupp.domLCongr ((Finite.card_eq.1 h).some)).trans b.repr.symm
  have : Module.Finite R M := Module.Finite.of_basis b
  have hs : Function.Surjective ((Finsupp.linearCombination R w) ∘ₗ e.symm.toLinearMap) := by
    rw [LinearMap.coe_comp]
    refine Function.Surjective.comp ?_ e.symm.surjective
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact top_le_iff.1 hw
  have hi := OrzechProperty.injective_of_surjective_endomorphism _ hs
  have hl : LinearIndependent R w := fun x y hxy => e.injective (hi (by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      e.symm_apply_apply, hxy]))
  exact ⟨Module.Basis.mk hl hw, Module.Basis.coe_mk hl hw⟩

/-! ### Classes of words -/

section Classes

variable (R : Type) [CommRing R] {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) {ι : Type}

theorem exists_pathProd_eq {X : TopCat.{0}} {α : ι → ι → CohomologyRing R X}
    (h : ∀ i j, ∃ c, α i j = cohomologyOf (e + 1) c) : ∀ (l : List ι) (x : ι),
    ∃ c, pathProd α x l = cohomologyOf ((e + 1) * l.length) c
  | [], _ => ⟨cohomologyOne, rfl⟩
  | a :: l, x => by
    obtain ⟨c, hc⟩ := h x a
    obtain ⟨c', hc'⟩ := exists_pathProd_eq h l a
    have hd : (e + 1) + (e + 1) * l.length = (e + 1) * (a :: l).length := by
      rw [List.length_cons]
      ring
    exact ⟨cohomologyCup hd c c', by rw [pathProd, hc, hc', cohomologyOf_mul hd]⟩

/-- The class of the direction of `x i - x j` on the configuration space. -/
def tupleClass (i j : ι) : CohomologyRing R (TopCat.of (InjTuple V ι)) :=
  ringPull R (blockInclusion ⊤) (pairClass R φ ⊤ i j)

theorem isArnoldSystem_tupleClass :
    IsArnoldSystem (configurationSign e) (⊤ : Setoid ι) (tupleClass R φ (ι := ι)) :=
  (isArnoldSystem_pairClass R φ ⊤).map (ringPull R (blockInclusion ⊤)).toRingHom

theorem exists_tupleClass_eq (i j : ι) : ∃ c, tupleClass R φ i j = cohomologyOf (e + 1) c := by
  obtain ⟨c, hc⟩ := exists_directionClass_eq R φ (pointDiff (V := V) (⊤ : Setoid ι) i j)
  exact ⟨_, (congrArg _ hc).trans (ringPull_cohomologyOf R _ _ c)⟩

/-- A permutation `σ` maps the class of the pair `i`, `j` to the class of the pair `σ i`, `σ j`. -/
theorem ringPull_permuteMap_tupleClass (σ : Equiv.Perm ι) (i j : ι) :
    ringPull R (permuteMap σ) (tupleClass R φ i j) = tupleClass R φ (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij
    by_cases hX : Nonempty (InjTuple V ι)
    · obtain ⟨x⟩ := hX
      have h (k : ι) : pairClass R φ (V := V) (⊤ : Setoid ι) k k = 0 :=
        dite_eq_right fun h => h (blockInclusion ⊤ x) (sub_self _)
      rw [tupleClass, tupleClass, h, h, map_zero, map_zero]
    · have := not_nonempty_iff.1 hX
      have := subsingleton_cohomologyRing_of_isEmpty (R := R) (X := InjTuple V ι)
      exact Subsingleton.elim _ _
  · rw [tupleClass, tupleClass, ← ringPull_comp, pairClass, pairClass,
      ringPull_directionClass R φ _ _ (pointDiff_ne_zero trivial hij),
      ringPull_directionClass R φ _ _ (pointDiff_ne_zero trivial (σ.injective.ne hij))]
    rfl

variable {n : ℕ}

/-- **The class of a word** `u` that contains each element of `ι` once: the product
`α u₀ u₁ * α u₁ u₂ * ⋯` in the top cohomology of the configuration space. -/
def configurationClass (u : Fin (n + 1) ≃ ι) :
    CohomologyGroup R (TopCat.of (InjTuple V ι)) ((e + 1) * n) :=
  wordProd (tupleClass R φ) (List.ofFn u) ((e + 1) * n)

theorem cohomologyOf_configurationClass (u : Fin (n + 1) ≃ ι) :
    cohomologyOf ((e + 1) * n) (configurationClass R φ u) =
      wordProd (tupleClass R φ) (List.ofFn u) := by
  have key : ∀ m, (List.ofFn fun i => u i.succ).length = m → ∃ c, pathProd (tupleClass R φ) (u 0)
      (List.ofFn fun i => u i.succ) = cohomologyOf ((e + 1) * m) c := by
    rintro _ rfl
    exact exists_pathProd_eq R (exists_tupleClass_eq R φ) _ _
  obtain ⟨c, hc⟩ := key n List.length_ofFn
  have h : wordProd (tupleClass R φ) (List.ofFn u) = cohomologyOf ((e + 1) * n) c := by
    rw [List.ofFn_succ]
    exact hc
  rw [configurationClass, h]
  exact congrArg _ (DirectSum.of_eq_same _ _)

theorem cohomologyOf_injective {X : TopCat.{0}} (i : ℕ) :
    Function.Injective (cohomologyOf i : CohomologyGroup R X i →ₗ[R] CohomologyRing R X) :=
  DirectSum.of_injective (β := CohomologyGroup R X) i

/-- **The action of a permutation on the class of a word.** -/
theorem permuteRep_configurationClass (σ : Equiv.Perm ι) (u : Fin (n + 1) ≃ ι) :
    permuteRep R V ι _ σ (configurationClass R φ u) = configurationClass R φ (u.trans σ) := by
  refine cohomologyOf_injective R _ ?_
  have hpath (l : List ι) : ∀ x, ringPull R (permuteMap σ) (pathProd (tupleClass R φ) x l) =
      pathProd (tupleClass R φ) (σ x) (l.map σ) := by
    induction l with
    | nil => exact fun _ => map_one _
    | cons a l ih =>
      intro x
      rw [pathProd, map_mul, ih, ringPull_permuteMap_tupleClass, List.map_cons, pathProd]
  rw [permuteRep_apply, ← ringPull_cohomologyOf, cohomologyOf_configurationClass,
    cohomologyOf_configurationClass, List.ofFn_succ, List.ofFn_succ]
  refine (hpath _ _).trans ?_
  rw [List.map_ofFn]
  rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The top cohomology of the configuration space is spanned by the classes of the words that begin
with a given element. -/
theorem top_le_span_configurationClass (f : Fin (n + 1) ≃ ι) : ⊤ ≤ Submodule.span R
    (range fun w : RootedWord ι n (f (Fin.last n)) => configurationClass R φ w.1) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_injTuple R φ f ((e + 1) * n)
  rw [← b.span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  have h₁ : edgeCount g.1.1 = n + 1 - Nat.card (Quotient ((⊤ : Setoid ι).comap f)) := by
    have : Nat.card (Quotient ((⊤ : Setoid ι).comap f)) = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩,
        ⟨Quotient.mk _ 0⟩⟩
    rw [this, Nat.add_sub_cancel]
    exact Nat.eq_of_mul_eq_mul_left e.succ_pos g.2
  have h₂ := (edgeCount_eq_iff _ g.1.2).1 h₁
  have hfin : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] :=
    List.finRange_succ_last
  have h₃ := blockProd_mem_pathSpan (R := R) (isArnoldSystem_tupleClass R φ) f h₂
    (i₀ := 0) (m := Fin.last n) (L := (List.finRange n).map Fin.castSucc)
    (by rw [← hfin]; exact List.pairwise_lt_finRange _)
    (fun i => by rw [← hfin]; exact ⟨fun _ => trivial, fun _ => List.mem_finRange i⟩)
  have h₄ : injForestClass R φ f g.1.1 =
      ((List.finRange (n + 1)).map (edgeFactor (tupleClass R φ) f g.1.1)).prod := by
    rw [injForestClass, blockForestClass, forestClass, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, edgeFactor]
    split_ifs with hi
    · rw [map_one, map_one]
    · rw [tupleClass]
      congr 1
      have hne : f i ≠ f (g.1.1 i) := fun h => hi (f.injective h).symm
      exact ringPull_directionClass R φ _ _ (pointDiff_ne_zero trivial (Ne.symm hi))
  rw [← hfin, ← h₄, ← hb] at h₃
  have h₅ : pathSpan (tupleClass R φ) R (f (Fin.last n))
      (((List.finRange n).map Fin.castSucc).map f) ≤ (Submodule.span R (range fun
        w : RootedWord ι n (f (Fin.last n)) => configurationClass R φ w.1)).map
          (cohomologyOf ((e + 1) * n)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hp : (f (Fin.last n) :: l).Perm ((List.finRange (n + 1)).map f) := by
      rw [hfin, List.map_append]
      exact (hl.cons _).trans (List.perm_append_singleton _ _).symm
    obtain ⟨w, hw⟩ := exists_ofFn_eq (n := n + 1)
      (hp.nodup_iff.2 ((List.nodup_finRange _).map f.injective))
      (fun x => hp.mem_iff.2 (List.mem_map.2 ⟨f.symm x, List.mem_finRange _, by simp⟩))
      (by rw [hp.length_eq]; simp)
    have hw₀ : w 0 = f (Fin.last n) := by
      rw [List.ofFn_succ] at hw
      exact (List.cons.inj hw).1
    refine ⟨configurationClass R φ w, Submodule.subset_span ⟨⟨w, hw₀⟩, rfl⟩, ?_⟩
    rw [cohomologyOf_configurationClass, hw]
    rfl
  obtain ⟨z, hz, hz'⟩ := h₅ h₃
  exact cohomologyOf_injective R _ hz' ▸ hz

theorem natCard_rootedWord (hι : Fintype.card ι = n + 1) (v : ι) :
    Nat.card (RootedWord ι n v) = n.factorial := by
  obtain ⟨w⟩ := exists_rootedWord hι v
  have h : RootedWord ι n v ≃ {σ : Equiv.Perm ι // σ v = v} :=
    { toFun := fun w' => ⟨w.1.symm.trans w'.1, by
        rw [Equiv.trans_apply, (Equiv.symm_apply_eq _).2 w.2.symm, w'.2]⟩
      invFun := fun σ => ⟨w.1.trans σ.1, by rw [Equiv.trans_apply, w.2, σ.2]⟩
      left_inv := fun w' => Subtype.ext (by ext i; simp)
      right_inv := fun σ => Subtype.ext (by ext i; simp) }
  have h' : Equiv.Perm {x : ι // x ≠ v} ≃ {σ : Equiv.Perm ι // σ v = v} :=
    (Equiv.Perm.subtypeEquivSubtypePerm (· ≠ v)).trans (Equiv.subtypeEquivRight fun σ =>
      ⟨fun h => h v (fun h => h rfl), fun h a ha => by rw [not_not.1 ha, h]⟩)
  rw [Nat.card_congr (h.trans h'.symm), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, hι, Nat.add_sub_cancel]

omit [Fintype ι] [DecidableEq ι] in
theorem natCard_degreeForest_top (f : Fin (n + 1) ≃ ι) :
    Nat.card (DegreeForest f e (⊤ : Setoid ι) ((e + 1) * n)) = n.factorial := by
  classical
  have hq : Nat.card (Quotient ((⊤ : Setoid ι).comap f)) = 1 := Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩, ⟨Quotient.mk _ 0⟩⟩
  have : Fintype (Quotient ((⊤ : Setoid ι).comap f)) := Fintype.ofFinite _
  have h : DegreeForest f e (⊤ : Setoid ι) ((e + 1) * n) ≃
      {g : Fin (n + 1) → Fin (n + 1) // ∀ i, TopEdge ((⊤ : Setoid ι).comap f) i (g i)} :=
    { toFun := fun g => ⟨g.1.1, (edgeCount_eq_iff _ g.1.2).1 (by
        rw [hq, Nat.add_sub_cancel]
        exact Nat.eq_of_mul_eq_mul_left e.succ_pos g.2)⟩
      invFun := fun g => ⟨⟨g.1, fun i => (g.2 i).2.1, fun i => (g.2 i).1⟩, by
        have := (edgeCount_eq_iff ((⊤ : Setoid ι).comap f) (g := g.1)
          ⟨fun i => (g.2 i).2.1, fun i => (g.2 i).1⟩).2 g.2
        rw [hq, Nat.add_sub_cancel] at this
        rw [this]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr h, natCard_topForest]
  have : Subsingleton (Quotient ((⊤ : Setoid ι).comap f)) := (Nat.card_eq_one_iff_unique.1 hq).1
  rw [Fintype.prod_subsingleton _ (Quotient.mk _ 0)]
  have h₂ : {i : Fin (n + 1) // Quotient.mk ((⊤ : Setoid ι).comap f) i = Quotient.mk _ 0} ≃
      Fin (n + 1) := Equiv.subtypeUnivEquiv fun i => Subsingleton.elim _ _
  rw [Nat.card_congr h₂, Nat.card_fin, Nat.add_sub_cancel]

/-- **A basis of the top cohomology of the configuration space**: the classes of the words that
begin with a given element `v` of `ι`. -/
theorem exists_basis_configurationClass (hι : Fintype.card ι = n + 1) (v : ι) :
    ∃ b : Module.Basis (RootedWord ι n v) R
      (CohomologyGroup R (TopCat.of (InjTuple V ι)) ((e + 1) * n)),
      ∀ w, b w = configurationClass R φ w.1 := by
  obtain ⟨w⟩ := exists_rootedWord hι v
  let f : Fin (n + 1) ≃ ι := (Equiv.swap (Fin.last n) 0).trans w.1
  have hf : f (Fin.last n) = v := by simpa [f] using w.2
  obtain ⟨b, -⟩ := exists_basis_injTuple R φ f ((e + 1) * n)
  have hs := top_le_span_configurationClass R φ f
  rw [hf] at hs
  have : Finite (DegreeForest f e (⊤ : Setoid ι) ((e + 1) * n)) := inferInstance
  obtain ⟨b', hb'⟩ := exists_basis_of_top_le_span b _ hs
    ((natCard_rootedWord hι v).trans (natCard_degreeForest_top f).symm)
  exact ⟨b', fun w => congrFun hb' w⟩

/-- **The top cohomology of the configuration space and the homology of the partition lattice.** For
a numbering `w₀` of `ι` there is an isomorphism from the homology of the partition lattice of `ι` in
degree `n - 3` to the cohomology of `F(V, ι)` in degree `(d - 1) (n - 1)` that maps the class of the
cycle `ρ_u` of a word `u` to `sign(u)^d • (α u₀ u₁ * α u₁ u₂ * ⋯)`. Here `ι` has `n + 1` elements
and `V` has the dimension `d = e + 2`. -/
theorem exists_topCohomologyEquiv (w₀ : Fin (n + 1) ≃ ι) :
    ∃ Φ : LatticeHomology R ι (n + 1) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (InjTuple V ι)) ((e + 1) * n),
      (∀ u, Φ (latticeClass R u) = numberingSign w₀ u ^ (e + 2) • configurationClass R φ u) ∧
      ∀ (σ : Equiv.Perm ι) x, permuteRep R V ι _ σ (Φ x) =
        Equiv.Perm.sign σ ^ (e + 2) • Φ (latticeRep R ι (n + 1) σ x) := by
  have hι : Fintype.card ι = n + 1 := (Fintype.card_congr w₀.symm).trans (Fintype.card_fin _)
  obtain ⟨b, hb⟩ := exists_basis_configurationClass R φ hι (w₀ 0)
  let s : RootedWord ι n (w₀ 0) → Rˣ := fun w =>
    Units.map (Int.castRingHom R).toMonoidHom (numberingSign w₀ w.1 ^ (e + 2))
  let Φ := (latticeBasis R (w₀ 0) hι).equiv (b.unitsSMul s) (Equiv.refl _)
  have hΦ (w : RootedWord ι n (w₀ 0)) : Φ (latticeClass R w.1) =
      numberingSign w₀ w.1 ^ (e + 2) • configurationClass R φ w.1 := by
    rw [← latticeBasis_apply R (w₀ 0) hι, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.unitsSMul_apply, hb, Units.smul_def (numberingSign _ _ ^ _),
      ← Int.cast_smul_eq_zsmul R]
    rfl
  have hcomp : (cohomologyOf ((e + 1) * n)) ∘ₗ Φ.toLinearMap =
      latticeToAlgebra R (tupleClass R φ) (e + 1) w₀ := by
    refine (latticeBasis R (w₀ 0) hι).ext fun w => ?_
    rw [latticeToAlgebra, Module.Basis.constr_basis, latticeBasis_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, hΦ, Units.smul_def, map_zsmul, cohomologyOf_configurationClass,
      Units.smul_def]
  have h₁ (u) : Φ (latticeClass R u) =
      numberingSign w₀ u ^ (e + 2) • configurationClass R φ u := by
    refine cohomologyOf_injective R _ ?_
    refine (LinearMap.congr_fun hcomp (latticeClass R u)).trans ?_
    rw [latticeToAlgebra_latticeClass R (isArnoldSystem_tupleClass R φ) (fun _ _ => trivial),
      Units.smul_def, Units.smul_def, map_zsmul, cohomologyOf_configurationClass]
  refine ⟨Φ, h₁, fun σ x => ?_⟩
  have h₂ : (permuteRep R V ι _ σ) ∘ₗ Φ.toLinearMap =
      ((Equiv.Perm.sign σ ^ (e + 2) : ℤˣ) : ℤ) • Φ.toLinearMap ∘ₗ (latticeRep R ι (n + 1) σ) := by
    refine (latticeBasis R (w₀ 0) hι).ext fun w => ?_
    rw [latticeBasis_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, latticeRep_latticeClass, h₁, h₁, Units.smul_def, map_zsmul,
      permuteRep_configurationClass, numberingSign_trans, Units.smul_def, smul_smul, mul_pow,
      ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  exact LinearMap.congr_fun h₂ x

end Classes

/-! ### The isomorphism for a vector space -/

/-- **The top cohomology of the configuration space as a representation.** Let `V` be a real vector
space of dimension `d ≥ 2`, let `ι` be a set with `n ≥ 1` elements and `R` a commutative ring. There
is an isomorphism `Φ` from the reduced homology in degree `n - 3` of the order complex of the
partitions of `ι` different from `⊥` and `⊤` to `H^{(d-1)(n-1)}(F(V, ι); R)` with
`σ • Φ x = sign(σ)^d • Φ (σ • x)` for all permutations `σ` of `ι`. The permutation `σ` acts on the
cohomology by the pullback along `x ↦ x ∘ σ`. For `n ≤ 2` the homology is `R` with the trivial
action, by convention. This is the case of the partition with one block of the theorem in Section
3.4 of P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration
spaces*, arXiv:1207.2852. -/
theorem exists_linearEquiv_topCohomology (R : Type) [CommRing R] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    ∃ Φ : LatticeHomology R ι (Fintype.card ι) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (InjTuple V ι)) ((d - 1) * (Fintype.card ι - 1)),
      ∀ (σ : Equiv.Perm ι) x, permuteRep R V ι _ σ (Φ x) =
        Equiv.Perm.sign σ ^ d • Φ (latticeRep R ι (Fintype.card ι) σ x) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  obtain ⟨Φ, -, hΦ⟩ := exists_topCohomologyEquiv R φ (Fintype.equivFinOfCardEq hn).symm
  rw [hn]
  exact ⟨Φ, hΦ⟩

end TopComb.PartitionRep
