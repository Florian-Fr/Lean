module

public import TopComb.GCW.CellularComparison.Cohomology
public import TopComb.SpectralSequence.CWFiltration

/-!
# Cellular and singular cohomology of CW complexes: naturality

Let `(C, D)` be a relative CW complex with skeleta `Xⁿ`, `R` a commutative ring and `M` an
`R`-module. A chain map from the cellular chains to the singular chains is *skeletal* if it is given
by homomorphisms `Fₙ : Hₙ(Xⁿ, Xⁿ⁻¹; R) → Sₙ(Xⁿ, D; R)` such that `Fₙ c` represents the class `c`
relative to `Xⁿ⁻¹` (`TopComb.IsSkeletalLift`).

* `TopComb.nonempty_homotopy_skeletalChainMap`: two chain maps `V → S(C, D; R)` from a complex of
  projective modules, given by homomorphisms `Vₙ → Sₙ(Xⁿ, D; R)` that represent the same classes in
  `Hₙ(Xⁿ, Xⁿ⁻¹; R)`, are chain homotopic.
* `TopComb.cwCohomologyIso`: the isomorphism `Hⁿ(C*(C, D; M)) ≅ Hⁿ(C, D; M)` of cellular and
  singular cohomology induced by a skeletal chain map. It is natural for cellular maps
  (`TopComb.cwCohomologyIso_inv_naturality`).
* `TopComb.bijective_singularCohomologyMap_iff`: a cellular map induces isomorphisms in cellular
  cohomology if and only if it induces isomorphisms in singular cohomology; the form for CW
  complexes is `TopComb.bijective_singularCohomologyMap_iff_of_isCellular`.
* `TopComb.cwPageOneSingularEquiv`: the page `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1}; M)` of the spectral
  sequence of a filtration by subcomplexes, in singular cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 and Section 3.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex TauCeti HomologicalComplex

universe u

namespace TopComb

/-! ### Representing chains -/

section Algebra

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K : HomologicalComplex (ModuleCat.{u} R) c} {i : ι}

/-- The difference of two cycles represents the difference of their classes. -/
theorem IsCycleOfClass.sub {z z' : K.X i} {x x' : K.homology i} (h : IsCycleOfClass K i z x)
    (h' : IsCycleOfClass K i z' x') : IsCycleOfClass K i (z - z') (x - x') := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨y', rfl, rfl⟩ := h'
  exact ⟨y - y', map_sub _ _ _, map_sub _ _ _⟩

/-- A map from a projective module into the cycles that represent the class `0` lifts through the
differential. -/
theorem exists_comp_d_eq_of_isCycleOfClass_zero (K : HomologicalComplex (ModuleCat.{u} R) c)
    {T : ModuleCat.{u} R} [Projective T] {i j : ι} (hij : c.prev j = i) (z : T ⟶ K.X j)
    (h : ∀ t, IsCycleOfClass K j (z t) 0) : ∃ x : T ⟶ K.X i, x ≫ K.d i j = z := by
  have hz (m : ι) : z ≫ K.d j m = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun t ↦ (h t).d_eq_zero m)
  let y := K.liftCycles z _ rfl (hz _)
  have hy : y ≫ K.homologyπ j = 0 := ModuleCat.hom_ext (LinearMap.ext fun t ↦ by
    have h' : IsCycleOfClass K j (z t) (K.homologyπ j (y t)) :=
      ⟨y t, ConcreteCategory.congr_hom (K.liftCycles_i z _ rfl (hz _)) t, rfl⟩
    exact h'.unique (h t))
  obtain ⟨x, hx⟩ := exists_comp_toCycles_of_projective K i j hij y hy
  refine ⟨x, ?_⟩
  rw [← K.toCycles_i i j, reassoc_of% hx, K.liftCycles_i]

end Algebra

section Lifts

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type u) [CommRing R]

/-- The inclusion `S(Xⁿ, D) → S(Xⁿ⁺¹, D)`. -/
abbrev baseChainsSucc (n : ℕ) : baseChains C R n ⟶ baseChains C R (n + 1) :=
  TopPair.singularChainComplexMap (skeletonBasePairToSucc C n) (ModuleCat.of R R)

/-- The inclusion `S(Xⁿ, D) → S(C, D)`. -/
abbrev baseChainsToComplex (n : ℕ) :
    baseChains C R n ⟶ (complexBasePair C).singularChainComplex (ModuleCat.of R R) :=
  TopPair.singularChainComplexMap (skeletonBasePairToComplex C n) (ModuleCat.of R R)

/-- The inclusions of the skeleta into the complex are compatible. -/
theorem baseChainsSucc_toComplex (n : ℕ) :
    baseChainsSucc C R n ≫ baseChainsToComplex C R (n + 1) = baseChainsToComplex C R n := by
  have h := skeletonBasePairInclusion_comp_toComplex C n.le_succ
  rw [skeletonBasePairInclusion_succ] at h
  rw [baseChainsSucc, baseChainsToComplex, ← singularChainComplexMap_comp_eq, h]

/-- The singular chains of `Xⁿ` are zero relative to `Xⁿ`. -/
theorem baseChainsSucc_proj (n : ℕ) :
    baseChainsSucc C R n ≫ baseChainsProj C R (n + 1) = 0 := by
  rw [baseChainsSucc, baseChainsProj, skeletonBasePairToSucc_def,
    skeletonBasePairToSkeletonPair_succ]
  exact ((skeletonBaseTriple C n).singularChainComplexShortComplex (ModuleCat.of R R)).zero

variable {C R} {V : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The compatibility `∂ a_{n+1} = a_n ∂` of homomorphisms `a_n : V_n → S_n(Xⁿ, D)`. -/
def IsSkeletalFamily (a : ∀ n, V.X n ⟶ (baseChains C R n).X n) : Prop :=
  ∀ n, a (n + 1) ≫ (baseChains C R (n + 1)).d (n + 1) n =
    V.d (n + 1) n ≫ a n ≫ (baseChainsSucc C R n).f n

/-- The chain map `V → S(C, D)` given by compatible homomorphisms `V_n → S_n(Xⁿ, D)`. -/
def skeletalChainMap (a : ∀ n, V.X n ⟶ (baseChains C R n).X n) (ha : IsSkeletalFamily a) :
    V ⟶ (complexBasePair C).singularChainComplex (ModuleCat.of R R) where
  f n := a n ≫ (baseChainsToComplex C R n).f n
  comm' i n h := by
    obtain rfl : n + 1 = i := h
    rw [Category.assoc, (baseChainsToComplex C R (n + 1)).comm, reassoc_of% (ha n),
      ← HomologicalComplex.comp_f, baseChainsSucc_toComplex]

/-- The components of the chain map given by a compatible family. -/
@[simp]
theorem skeletalChainMap_f (a : ∀ n, V.X n ⟶ (baseChains C R n).X n) (ha : IsSkeletalFamily a)
    (n : ℕ) : (skeletalChainMap a ha).f n = a n ≫ (baseChainsToComplex C R n).f n := rfl

/-- The step of the construction of the chain homotopy. -/
private theorem exists_homotopy_step [∀ n, Projective (V.X n)] {n : ℕ}
    {a b : V.X n ⟶ (baseChains C R n).X n}
    (k : ∀ v, ∃ x, IsCycleOfClass
      ((TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
        ((baseChainsProj C R n).f n (a v)) x ∧
      IsCycleOfClass ((TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
      ((baseChainsProj C R n).f n (b v)) x)
    (t : V.X n ⟶ (baseChains C R n).X n) (ht : t ≫ (baseChainsProj C R n).f n = 0)
    (hd : ∀ m, (a - b - t) ≫ (baseChains C R n).d n m = 0) :
    ∃ h : V.X n ⟶ (baseChains C R n).X (n + 1),
      h ≫ (baseChains C R n).d (n + 1) n = a - b - t := by
  refine exists_comp_d_eq_of_isCycleOfClass_zero (baseChains C R n) (by simp) (a - b - t)
    fun v ↦ ?_
  obtain ⟨x, hx⟩ := exists_isCycleOfClass (K := baseChains C R n) (i := n) (z := (a - b - t) v)
    fun m ↦ ConcreteCategory.congr_hom (hd m) v
  obtain ⟨y, hy₁, hy₂⟩ := k v
  have h₁ := hx.map (baseChainsProj C R n)
  have h₂ := hy₁.sub hy₂
  rw [sub_self, ← map_sub] at h₂
  have h₃ : (baseChainsProj C R n).f n ((a - b - t) v) =
      (baseChainsProj C R n).f n (a v - b v) := by
    have := ConcreteCategory.congr_hom ht v
    refine (map_sub ((baseChainsProj C R n).f n).hom (a v - b v) (t v)).trans ?_
    exact (congrArg _ this).trans (sub_zero _)
  rw [h₃] at h₁
  obtain rfl : x = 0 := injective_baseToSkeleton n
    ((h₁.unique h₂).trans (map_zero _).symm)
  exact hx

/-- Two families represent the same classes in `Hₙ(Xⁿ, Xⁿ⁻¹; R)`. -/
def SameClasses (a b : ∀ n, V.X n ⟶ (baseChains C R n).X n) : Prop :=
  ∀ n v, ∃ x, IsCycleOfClass ((TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
    ((baseChainsProj C R n).f n (a n v)) x ∧
      IsCycleOfClass ((TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
        ((baseChainsProj C R n).f n (b n v)) x

/-- The condition on the first `n` stages of the chain homotopy. -/
private def HomotopyStage (a b : ∀ n, V.X n ⟶ (baseChains C R n).X n) :
    ∀ n, (V.X n ⟶ (baseChains C R n).X (n + 1)) → Prop
  | 0, h => h ≫ (baseChains C R 0).d 1 0 = a 0 - b 0
  | n + 1, h => V.d (n + 2) (n + 1) ≫
      (h ≫ (baseChains C R (n + 1)).d (n + 2) (n + 1) - (a (n + 1) - b (n + 1))) = 0

private theorem HomotopyStage.d_comp {a b : ∀ n, V.X n ⟶ (baseChains C R n).X n} {n : ℕ}
    {h : V.X n ⟶ (baseChains C R n).X (n + 1)} (hh : HomotopyStage a b n h) :
    V.d (n + 1) n ≫ (h ≫ (baseChains C R n).d (n + 1) n - (a n - b n)) = 0 := by
  cases n with
  | zero =>
    have h' : h ≫ (baseChains C R 0).d 1 0 = a 0 - b 0 := hh
    rw [h', sub_self, comp_zero]
  | succ n => exact hh

/-- **Uniqueness of skeletal chain maps up to homotopy.** Two chain maps from a complex of
projective modules to the singular chains of `(C, D)`, given by homomorphisms `V_n → S_n(Xⁿ, D)`
that represent the same classes in `Hₙ(Xⁿ, Xⁿ⁻¹; R)`, are chain homotopic. -/
theorem nonempty_homotopy_skeletalChainMap [∀ n, Projective (V.X n)]
    {a b : ∀ n, V.X n ⟶ (baseChains C R n).X n} (ha : IsSkeletalFamily a) (hb : IsSkeletalFamily b)
    (hab : SameClasses a b) :
    Nonempty (Homotopy (skeletalChainMap a ha) (skeletalChainMap b hb)) := by
  obtain ⟨F, hF⟩ := exists_sequence (A := fun n ↦ V.X n ⟶ (baseChains C R n).X (n + 1))
    (P := HomotopyStage a b)
    (Q := fun n h h' ↦ h' ≫ (baseChains C R (n + 1)).d (n + 2) (n + 1) =
      a (n + 1) - b (n + 1) - V.d (n + 1) n ≫ h ≫ (baseChainsSucc C R n).f (n + 1))
    (by
      obtain ⟨h, hh⟩ := exists_homotopy_step (hab 0) 0 zero_comp fun m ↦ by
        rw [(baseChains C R 0).shape 0 m (by simp), comp_zero]
      exact ⟨h, hh.trans (sub_zero _)⟩)
    (fun n h hh ↦ by
      have h₁ : ∀ m,
          (a (n + 1) - b (n + 1) - V.d (n + 1) n ≫ h ≫ (baseChainsSucc C R n).f (n + 1)) ≫
          (baseChains C R (n + 1)).d (n + 1) m = 0 := fun m ↦ by
        by_cases hm : m = n
        · subst hm
          have h₂ := hh.d_comp =≫ (baseChainsSucc C R m).f m
          rw [zero_comp] at h₂
          rw [Preadditive.sub_comp, Preadditive.sub_comp, ha m, hb m, Category.assoc,
            Category.assoc, (baseChainsSucc C R m).comm, ← neg_eq_zero, ← h₂]
          simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
          abel
        · rw [(baseChains C R (n + 1)).shape (n + 1) m (by simpa using hm), comp_zero]
      obtain ⟨h', hh'⟩ := exists_homotopy_step (hab (n + 1))
        (V.d (n + 1) n ≫ h ≫ (baseChainsSucc C R n).f (n + 1)) (by
          rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, baseChainsSucc_proj,
            HomologicalComplex.zero_f, comp_zero, comp_zero]) h₁
      refine ⟨h', ?_, hh'⟩
      change V.d (n + 2) (n + 1) ≫ (h' ≫ (baseChains C R (n + 1)).d (n + 2) (n + 1) - _) = 0
      rw [hh', sub_sub_cancel_left, Preadditive.comp_neg, V.d_comp_d_assoc, zero_comp, neg_zero])
  have h₀ : (F 0).1 ≫ (baseChains C R 0).d 1 0 = a 0 - b 0 := (F 0).2
  let H (n : ℕ) : V.X n ⟶ ((complexBasePair C).singularChainComplex (ModuleCat.of R R)).X (n + 1) :=
    (F n).1 ≫ (baseChainsToComplex C R n).f (n + 1)
  let G (i j : ℕ) : V.X i ⟶ ((complexBasePair C).singularChainComplex (ModuleCat.of R R)).X j :=
    if h : i + 1 = j then H i ≫ eqToHom (by rw [h]) else 0
  have hG (n : ℕ) : G n (n + 1) = H n := (dite_eq_left rfl).trans (Category.comp_id _)
  refine ⟨{ hom := G, zero := fun i j h ↦ dite_eq_right h, comm := fun n ↦ ?_ }⟩
  cases n with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, hG, zero_add,
      Category.assoc, (baseChainsToComplex C R 0).comm, reassoc_of% h₀, Preadditive.sub_comp]
    exact (sub_add_cancel _ _).symm
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, hG, hG, Category.assoc,
      (baseChainsToComplex C R (n + 1)).comm, reassoc_of% (hF n), Preadditive.sub_comp,
      Preadditive.sub_comp, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      baseChainsSucc_toComplex, add_sub_cancel]
    exact (sub_add_cancel _ _).symm

end Lifts

/-! ### Skeletal chain maps from the cellular chains -/

section Skeletal

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type u) [CommRing R]

/-- Homomorphisms from the cellular chains that represent the classes of the cellular chains
relative to the previous skeleton, and are compatible with the differentials. -/
structure IsSkeletalLift
    (F : ∀ n, (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ (baseChains C R n).X n) : Prop where
  family : IsSkeletalFamily F
  represents (n : ℕ) (c : (cellularChainComplex C (ModuleCat.of R R)).X n) :
    IsCycleOfClass ((TauCeti.skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
      ((baseChainsProj C R n).f n (F n c))
      (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n) c)

/-- Skeletal chain maps from the cellular to the singular chains exist. -/
theorem exists_isSkeletalLift : ∃ F, IsSkeletalLift C R F := by
  let ρ : PUnit.{u + 1} → (TopCat.of C ⟶ TopCat.of C) := fun _ ↦ 𝟙 _
  have hcell : ∀ g, IsCellular C C (ρ g) := fun _ ↦ isCellular_id C
  have hone : ρ 1 = 𝟙 _ := rfl
  have hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g := fun _ _ ↦ (Category.comp_id _).symm
  have hproj := projective_relCellular_trivial C R
  obtain ⟨F, hF⟩ := exists_sequence
    (A := fun n ↦ (relCellularActionComplex C ρ hcell hone hmul R).X n ⟶
      (pairActionComplex (basePairAction C ρ hcell hone hmul n) R).X n)
    (P := IsCellularStage C ρ hcell hone hmul R)
    (Q := fun n f f' ↦ f' ≫ (pairActionComplex (basePairAction C ρ hcell hone hmul (n + 1)) R).d
      (n + 1) n = (relCellularActionComplex C ρ hcell hone hmul R).d (n + 1) n ≫ f ≫
        (baseSucc C ρ hcell hone hmul R n).f n)
    (have := hproj 0; exists_stage_zero) fun n f hf ↦ have := hproj (n + 1); exists_stage_succ hf
  let κ (n : ℕ) := eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n)
  let F' (n : ℕ) : cellularChainGroup C (ModuleCat.of R R) n ⟶ (baseChains C R n).X n :=
    ModuleCat.ofHom (F n).1.hom.toLinearMap
  refine ⟨fun n ↦ κ n ≫ F' n, fun n ↦ ?_, fun n c ↦ (F n).2.represents _⟩
  have key : F' (n + 1) ≫ (baseChains C R (n + 1)).d (n + 1) n =
      cellularDifferential C (ModuleCat.of R R) n ≫ F' n ≫ (baseChainsSucc C R n).f n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    have h := congrArg (fun φ ↦ φ.hom c) (hF n)
    refine (pairActionComplex_d_apply (basePairAction C ρ hcell hone hmul (n + 1)) R n _).symm.trans
      (h.trans ?_)
    exact congrArg (fun y ↦ ((baseSucc C ρ hcell hone hmul R n).f n).hom ((F n).1.hom y))
      (relCellular_d_apply C ρ hcell hone hmul R n c)
  rw [Category.assoc, key, cellularChainComplex_d]
  simp only [κ, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable {C R} in
/-- A skeletal chain map induces the comparison isomorphism on homology. -/
theorem IsSkeletalLift.homologyMap_eq
    {F : ∀ n, (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ (baseChains C R n).X n}
    (hF : IsSkeletalLift C R F) (n : ℕ) : homologyMap (skeletalChainMap F hF.family) n =
      (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom := by
  rw [← cancel_epi (homologyπ _ n)]
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  let c := (cellularChainComplex C (ModuleCat.of R R)).iCycles n y
  have hc (m : ℕ) : (cellularChainComplex C (ModuleCat.of R R)).d n m c = 0 :=
    ConcreteCategory.congr_hom ((cellularChainComplex C (ModuleCat.of R R)).iCycles_d n m) y
  obtain ⟨a, ha⟩ := exists_isCycleOfClass (K := baseChains C R n) (i := n) (z := F n c) fun m ↦ by
    by_cases hm : m + 1 = n
    · subst hm
      refine (ConcreteCategory.congr_hom (hF.family m) c).trans ?_
      refine (congrArg (F m ≫ (baseChainsSucc C R m).f m) (hc m)).trans ?_
      exact map_zero (F m ≫ (baseChainsSucc C R m).f m).hom
    · exact ConcreteCategory.congr_hom ((baseChains C R n).shape n m (by simpa using hm)) (F n c)
  have ha' : a = (cellularCyclesIso C (ModuleCat.of R R) n).hom y := by
    refine injective_baseToSkeleton n
      (((ha.map (baseChainsProj C R n)).unique (hF.represents n c)).trans ?_)
    have h₁ : (cellularChainComplex C (ModuleCat.of R R)).iCycles n =
        (cellularCyclesIso C (ModuleCat.of R R) n).hom ≫
          (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n)
            (ModuleCat.of R R) n ≫
              eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm := by
      rw [← cellularCyclesIso_inv_comp_iCycles, Iso.hom_inv_id_assoc]
    have h₂ : (cellularChainComplex C (ModuleCat.of R R)).iCycles n ≫
        eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n) =
          (cellularCyclesIso C (ModuleCat.of R R) n).hom ≫
            (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n)
              (ModuleCat.of R R) n := by
      rw [h₁]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact ConcreteCategory.congr_hom h₂ y
  have h₃ := ha.map (baseChainsToComplex C R n)
  have h₄ : IsCycleOfClass (cellularChainComplex C (ModuleCat.of R R)) n c
      ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n y) := ⟨y, rfl, rfl⟩
  refine ((h₄.map (skeletalChainMap F hF.family)).unique h₃).trans ?_
  rw [ha']
  exact (ConcreteCategory.congr_hom
    (homologyπ_comp_cellularSingularHomologyIso_hom C (ModuleCat.of R R) n) y).symm

/-- The terms of the cellular chain complex are projective. -/
instance projective_cellularChainComplex_X (n : ℕ) :
    Projective ((cellularChainComplex C (ModuleCat.of R R)).X n) := by
  have := Module.Projective.of_basis (cwBasis C R n)
  exact (IsProjective.iff_projective _).1 this

/-- A skeletal chain map from the cellular chains to the singular chains of `(C, D)`. -/
def cwSingularMap : cellularChainComplex C (ModuleCat.of R R) ⟶
    (complexBasePair C).singularChainComplex (ModuleCat.of R R) :=
  skeletalChainMap (exists_isSkeletalLift C R).choose (exists_isSkeletalLift C R).choose_spec.family

/-- The chain map induces the comparison isomorphism on homology. -/
theorem homologyMap_cwSingularMap (n : ℕ) : homologyMap (cwSingularMap C R) n =
    (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom :=
  (exists_isSkeletalLift C R).choose_spec.homologyMap_eq n

/-- The chain map from the cellular to the singular chains is a quasi-isomorphism. -/
instance quasiIso_cwSingularMap : QuasiIso (cwSingularMap C R) :=
  (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
    rw [homologyMap_cwSingularMap]
    infer_instance)

end Skeletal

/-! ### Naturality -/

section Naturality

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D C : Set X} [RelCWComplex C D] {D' C' : Set Y} [RelCWComplex C' D'] (R : Type u) [CommRing R]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- **The comparison map is natural up to chain homotopy** for cellular maps. -/
theorem nonempty_homotopy_cwSingularMap : Nonempty (Homotopy
    (cwSingularMap C R ≫
      TopPair.singularChainComplexMap (complexBasePairMap C C' hf) (ModuleCat.of R R))
    (cellularChainComplexMap C C' hf (ModuleCat.of R R) ≫ cwSingularMap C' R)) := by
  let F := (exists_isSkeletalLift C R).choose
  have hF : IsSkeletalLift C R F := (exists_isSkeletalLift C R).choose_spec
  let F' := (exists_isSkeletalLift C' R).choose
  have hF' : IsSkeletalLift C' R F' := (exists_isSkeletalLift C' R).choose_spec
  let S (n : ℕ) : baseChains C R n ⟶ baseChains C' R n :=
    TopPair.singularChainComplexMap (skeletonBasePairMap C C' hf n) (ModuleCat.of R R)
  let φ := cellularChainComplexMap C C' hf (ModuleCat.of R R)
  have hS (n : ℕ) : S n ≫ baseChainsSucc C' R n = baseChainsSucc C R n ≫ S (n + 1) := by
    have h := skeletonBasePairMap_comp_inclusion C C' hf n.le_succ
    rw [skeletonBasePairInclusion_succ, skeletonBasePairInclusion_succ] at h
    exact (singularChainComplexMap_comp_eq _ _ _).symm.trans
      ((congrArg (fun g ↦ TopPair.singularChainComplexMap g (ModuleCat.of R R)) h).trans
        (singularChainComplexMap_comp_eq _ _ _))
  have hS' (n : ℕ) : S n ≫ baseChainsProj C' R n = baseChainsProj C R n ≫
      TopPair.singularChainComplexMap (skeletonPairMap C C' hf n) (ModuleCat.of R R) :=
    (singularChainComplexMap_comp_eq _ _ _).symm.trans
      ((congrArg (fun g ↦ TopPair.singularChainComplexMap g (ModuleCat.of R R))
        (skeletonBasePairMap_comp_toSkeletonPair C C' hf n)).trans
          (singularChainComplexMap_comp_eq _ _ _))
  have hS'' (n : ℕ) : S n ≫ baseChainsToComplex C' R n = baseChainsToComplex C R n ≫
      TopPair.singularChainComplexMap (complexBasePairMap C C' hf) (ModuleCat.of R R) :=
    (singularChainComplexMap_comp_eq _ _ _).symm.trans
      ((congrArg (fun g ↦ TopPair.singularChainComplexMap g (ModuleCat.of R R))
        (skeletonBasePairMap_comp_toComplex C C' hf n)).trans
          (singularChainComplexMap_comp_eq _ _ _))
  have ha : IsSkeletalFamily fun n ↦ F n ≫ (S n).f n := fun n ↦ by
    rw [Category.assoc, (S (n + 1)).comm, reassoc_of% (hF.family n), Category.assoc,
      ← HomologicalComplex.comp_f, ← hS, HomologicalComplex.comp_f]
  have hb : IsSkeletalFamily fun n ↦ φ.f n ≫ F' n := fun n ↦ by
    rw [Category.assoc, hF'.family n, φ.comm_assoc, Category.assoc]
  have hab : SameClasses (fun n ↦ F n ≫ (S n).f n) fun n ↦ φ.f n ≫ F' n := fun n c ↦ by
    refine ⟨cellularChainGroupMap C C' hf (ModuleCat.of R R) n
      (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n) c), ?_, ?_⟩
    · have h := (hF.represents n c).map
        (TopPair.singularChainComplexMap (skeletonPairMap C C' hf n) (ModuleCat.of R R))
      have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hS' n) n) (F n c)
      rw [cellularChainGroupMap_def]
      exact (congrArg (fun z ↦ IsCycleOfClass
        ((TauCeti.skeletonPair C' n).singularChainComplex (ModuleCat.of R R)) n z _) h₁).mpr h
    · have h := hF'.represents n (φ.f n c)
      have h₁ : φ.f n ≫ eqToHom (cellularChainComplex_X C' (ModuleCat.of R R) n) =
          eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n) ≫
            cellularChainGroupMap C C' hf (ModuleCat.of R R) n := by
        rw [cellularChainComplexMap_f]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact (ConcreteCategory.congr_hom h₁ c) ▸ h
  obtain ⟨H⟩ := nonempty_homotopy_skeletalChainMap ha hb hab
  refine ⟨(Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))⟩
  · ext1 n
    refine (Category.assoc _ _ _).trans ?_
    rw [skeletalChainMap_f, Category.assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, hS'']
  · ext1 n
    exact Category.assoc _ _ _

variable (C) (M : ModuleCat.{u} R)

/-- The dual map from the singular to the cellular cochains is a quasi-isomorphism. -/
theorem quasiIso_cwSingularMap_dual :
    QuasiIso ((ChainComplex.linearYonedaFunctor R M).map (cwSingularMap C R).op) :=
  _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ R M

/-- **Cellular cohomology is singular cohomology**: `Hⁿ(C*(C, D; M)) ≅ Hⁿ(C, D; M)` for a relative
CW complex `(C, D)` and an arbitrary module `M`. The inverse is induced by a skeletal chain map from
the cellular to the singular chains; by `TopComb.IsSkeletalLift.cwCohomologyIso_inv_eq` it does not
depend on the choice of this map. -/
def cwCohomologyIso (n : ℕ) : (cwCochains C R M).homology n ≅
    (complexBasePair C).singularCohomology (ModuleCat.of R R) R M n :=
  have := quasiIso_cwSingularMap_dual C R M
  (asIso (homologyMap ((ChainComplex.linearYonedaFunctor R M).map (cwSingularMap C R).op) n)).symm

/-- The inverse of the comparison is induced by the chain map from cellular to singular chains. -/
theorem cwCohomologyIso_inv (n : ℕ) : (cwCohomologyIso C R M n).inv =
    homologyMap ((ChainComplex.linearYonedaFunctor R M).map (cwSingularMap C R).op) n := rfl

variable {C}

/-- Every skeletal chain map induces the comparison isomorphism in cohomology. -/
theorem IsSkeletalLift.cwCohomologyIso_inv_eq
    {F : ∀ n, (cellularChainComplex C (ModuleCat.of R R)).X n ⟶ (baseChains C R n).X n}
    (hF : IsSkeletalLift C R F) (n : ℕ) : (cwCohomologyIso C R M n).inv =
      homologyMap ((ChainComplex.linearYonedaFunctor R M).map
        (skeletalChainMap F hF.family).op) n := by
  obtain ⟨H⟩ := nonempty_homotopy_skeletalChainMap
    (exists_isSkeletalLift C R).choose_spec.family hF.family fun n c ↦
      ⟨_, (exists_isSkeletalLift C R).choose_spec.represents n c, hF.represents n c⟩
  exact (H.linearYonedaFunctorMap R M).homologyMap_eq n

/-- **Naturality of the comparison** of cellular and singular cohomology for cellular maps. -/
theorem cwCohomologyIso_inv_naturality (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (complexBasePairMap C C' hf) n ≫ (cwCohomologyIso C R M n).inv =
      (cwCohomologyIso C' R M n).inv ≫ homologyMap (cwCochainsMap R M hf) n := by
  obtain ⟨H⟩ := nonempty_homotopy_cwSingularMap R hf
  have h := (H.linearYonedaFunctorMap R M).homologyMap_eq n
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, homologyMap_comp, homologyMap_comp] at h
  exact h

/-- **Isomorphisms in cellular and in singular cohomology.** A cellular map induces a bijection
`Hⁿ(C', D'; M) → Hⁿ(C, D; M)` in singular cohomology if and only if it induces a bijection in
cellular cohomology. -/
theorem bijective_singularCohomologyMap_iff (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (complexBasePairMap C C' hf) n) ↔
        Function.Bijective (homologyMap (cwCochainsMap R M hf) n) := by
  rw [← ConcreteCategory.isIso_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
  have h := cwCohomologyIso_inv_naturality R hf M n
  constructor <;> intro
  · have : IsIso ((cwCohomologyIso C' R M n).inv ≫ homologyMap (cwCochainsMap R M hf) n) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_left (cwCohomologyIso C' R M n).inv _
  · have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (complexBasePairMap C C' hf) n ≫ (cwCohomologyIso C R M n).inv) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (cwCohomologyIso C R M n).inv

end Naturality

/-! ### CW complexes and pairs of subcomplexes -/

section Absolute

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} (C : Set X) [RelCWComplex C D] [IsEmpty D] {D' C' : Set Y} [RelCWComplex C' D']
  [IsEmpty D'] (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- **The cellular cohomology of a CW complex is its singular cohomology**:
`Hⁿ(C*(C; M)) ≅ Hⁿ(C; M)`. A CW complex is a relative CW complex with empty base. -/
def cwAbsoluteCohomologyIso (n : ℕ) : (cwCochains C R M).homology n ≅
    (TopCat.of C).singularCohomology (ModuleCat.of R R) R M n :=
  have : IsEmpty (complexBasePair C).snd := TauCeti.isEmpty_complexBasePair_snd C
  have h := (complexBasePair C).isIso_singularCohomologyπ_of_isEmpty (ModuleCat.of R R) R M n
  cwCohomologyIso C R M n ≪≫
    @asIso _ _ _ _ ((complexBasePair C).singularCohomologyπ (ModuleCat.of R R) R M n) h

variable {C} {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- The comparison for CW complexes is natural for cellular maps. -/
theorem cwAbsoluteCohomologyIso_hom_naturality (n : ℕ) :
    (cwAbsoluteCohomologyIso C' R M n).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) f n =
      homologyMap (cwCochainsMap R M hf) n ≫ (cwAbsoluteCohomologyIso C R M n).hom := by
  have h₁ := cwCohomologyIso_inv_naturality R hf M n
  have h₂ := TopPair.singularCohomologyπ_naturality (R := ModuleCat.of R R) (k := R) (M := M)
    (complexBasePairMap C C' hf) n
  rw [complexBasePairMap_fst] at h₂
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h₁
  change ((cwCohomologyIso C' R M n).hom ≫ _) ≫ _ = _ ≫ (cwCohomologyIso C R M n).hom ≫ _
  rw [Category.assoc]
  refine (congrArg ((cwCohomologyIso C' R M n).hom ≫ ·) h₂).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((h₁ =≫ _).trans (Category.assoc _ _ _))

/-- A cellular map of CW complexes induces a bijection `Hⁿ(C'; M) → Hⁿ(C; M)` in singular cohomology
if and only if it induces a bijection in cellular cohomology. -/
theorem bijective_singularCohomologyMap_iff_of_isCellular (n : ℕ) :
    Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) f n) ↔
      Function.Bijective (homologyMap (cwCochainsMap R M hf) n) := by
  rw [← ConcreteCategory.isIso_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
  have h := cwAbsoluteCohomologyIso_hom_naturality R M hf n
  constructor <;> intro
  · have : IsIso (homologyMap (cwCochainsMap R M hf) n ≫
        (cwAbsoluteCohomologyIso C R M n).hom) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (cwAbsoluteCohomologyIso C R M n).hom
  · have : IsIso ((cwAbsoluteCohomologyIso C' R M n).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) f n) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (cwAbsoluteCohomologyIso C' R M n).hom _

end Absolute

section Pairs

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D C : Set X} [RelCWComplex C D]
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The relative cellular cohomology of `(C, E)`, for a subcomplex `E`, is the singular cohomology
`Hⁿ(C, E; M)`. -/
def cwRelCohomologyIso (E : Subcomplex C) (n : ℕ) : (cwRelCochains R M E).homology n ≅
    (TopPair.ofInclusion (X := TopCat.of X) E.subset_complex).singularCohomology
      (ModuleCat.of R R) R M n :=
  letI := E.relCWComplex
  cwCohomologyIso C (D := (E : Set X)) R M n ≪≫
    eqToIso (congrArg (fun P : TopPair ↦ P.singularCohomology (ModuleCat.of R R) R M n)
      (complexBasePair_eq_ofInclusion C (D := (E : Set X))))

/-- **The page `E₁` in singular cohomology**: `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1}; M)`. -/
def cwPageOneSingularEquiv (G : ℤ →o Subcomplex C) (p : ℤ) {q : ℤ} {n : ℕ} (hn : p + q = n) :
    ((cwFiltration R M G).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (TopPair.ofInclusion (X := TopCat.of X) (s := (G (p - 1) : Set X)) (t := (G p : Set X))
        (G.monotone (show p - 1 ≤ p by lia))).singularCohomology (ModuleCat.of R R) R M n :=
  (cwPageOneEquiv R M G p hn).trans (cwRelCohomologyIso R M (cwStage G p) n ≪≫
    eqToIso (congrArg (fun P : TopPair ↦ P.singularCohomology (ModuleCat.of R R) R M n)
      (TopPair.ofInclusion_congr _ _ (coe_cwStage G p) rfl))).toLinearEquiv

end Pairs

end TopComb
