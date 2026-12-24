module

public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.DualityGysin
public import TopComb.CechBorel.Gysin
public import TopComb.CechBorel.OrbitSpace
public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.CechBorel.DualityInvolution
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

/-!
# The mod 2 Čech cohomology ring of the real projective spaces

* `CechBorel.orbitRingEquiv`: `Ȟⁿ(Y/G; ℤ_p) ≅ Ȟⁿ_G(Y; ℤ_p)` for a free action of a finite group `G`,
  with `CechBorel.orbitRingEquiv_cup` and `CechBorel.orbitRingEquiv_one`.
* `CechBorel.isCohomologyProjectiveSpace_orbits`: if `ℤ₂` acts freely on a connected space
  `Y ∼₂ Sⁿ`, `n ≥ 1`, such that `Ȟⁱ(Y/ℤ₂; ℤ₂) = 0` for `i > n`, then `Y/ℤ₂ ∼₂ Pⁿ(1)`.
* `CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace`: `ℝPⁿ ∼₂ Pⁿ(1)`, `n ≥ 1`.

The proof uses the exact sequence
`Ȟⁱ(Y) → Ȟⁱ_G(Y) → Ȟⁱ⁺¹_G(Y) → Ȟⁱ⁺¹(Y)`, in which the map in the middle is the product with the
generator `s` of `H¹(Bℤ₂; ℤ₂)`: the classes `sⁱ · 1` are generators in the degrees `i ≤ n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Orbits

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [ParacompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  (hfree : ∀ (y : Y) (g : G), g • y = y → g = 1)

omit [Finite G] [T2Space Y] [ParacompactSpace Y] [ContinuousConstSMul G Y] [TopologicalSpace Y] in
theorem orbitMk_smul (g : G) (y : Y) : (Quotient.mk (MulAction.orbitRel G Y) (g • y)) =
    (1 : G →* PUnit.{1}) g • Quotient.mk (MulAction.orbitRel G Y) y :=
  Quotient.sound ⟨g, rfl⟩

/-- The map `Ȟⁿ(Y/G; ℤ_p) → Ȟⁿ_G(Y; ℤ_p)` of the orbit map. -/
def orbitRingMap (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (Y : Type u) [TopologicalSpace Y]
    [MulAction G Y] (n : ℕ) :
    Cech.CohomologyGroup (ZMod p) (MulAction.orbitRel.Quotient G Y) n →ₗ[ZMod p]
      BorelGroup p G Y n :=
  ((trivialGroupIso _ (Fp.{u} p) n).inv ≫ cohomologyInMap (A := Set.univ)
    (A' := Set.univ) (1 : G →* PUnit.{1})
    (f := Quotient.mk (MulAction.orbitRel G Y)) continuous_quotient_mk'
    orbitMk_smul (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.ofTrivial _ LinearMap.id) n).hom

include hfree in
theorem bijective_orbitRingMap (n : ℕ) : Function.Bijective (orbitRingMap p G Y n) := by
  have key : ∀ (S : Set (MulAction.orbitRel.Quotient G Y))
      (_ : S = Quotient.mk (MulAction.orbitRel G Y) '' ∅)
      (h : (∅ : Set Y) ⊆ Quotient.mk (MulAction.orbitRel G Y) ⁻¹' S),
      IsIso ((trivialGroupIso S (Fp.{u} p) n).inv ≫ cohomologyInMap (A := Set.univ)
    (A' := Set.univ) (1 : G →* PUnit.{1})
        (f := Quotient.mk (MulAction.orbitRel G Y)) continuous_quotient_mk'
        orbitMk_smul (Set.subset_univ _) h
        (CoeffHom.ofTrivial _ LinearMap.id) n) := by
    rintro S rfl h
    exact isIso_fromOrbits (G := G) (∅ : Set Y) smul_empty_subset (fun y _ => hfree y) (Fp.{u} p) n
  have := key ∅ (Set.image_empty _).symm (Set.empty_subset _)
  exact ConcreteCategory.bijective_of_isIso _

/-- **The cohomology of the orbit space of a free action** of a finite group is the
Čech–Borel cohomology. -/
def orbitRingEquiv (n : ℕ) :
    Cech.CohomologyGroup (ZMod p) (MulAction.orbitRel.Quotient G Y) n ≃ₗ[ZMod p]
      BorelGroup p G Y n :=
  LinearEquiv.ofBijective _ (bijective_orbitRingMap hfree n)

theorem orbitRingEquiv_cup {a b n : ℕ} (h : a + b = n)
    (x : Cech.CohomologyGroup (ZMod p) (MulAction.orbitRel.Quotient G Y) a)
    (y : Cech.CohomologyGroup (ZMod p) (MulAction.orbitRel.Quotient G Y) b) :
    orbitRingEquiv hfree n (Cech.ringCup h x y) =
      borelCup h (orbitRingEquiv hfree a x) (orbitRingEquiv hfree b y) := by
  have e := trivialGroupIso_ringCup h ((trivialGroupIso _ (Fp.{u} p) a).inv.hom x)
    ((trivialGroupIso _ (Fp.{u} p) b).inv.hom y)
  rw [trivialGroupIso_hom_inv, trivialGroupIso_hom_inv] at e
  have e' := congrArg (trivialGroupIso _ (Fp.{u} p) n).inv.hom e
  rw [trivialGroupIso_inv_hom] at e'
  refine (congrArg (cohomologyInMap (A := Set.univ)
    (A' := Set.univ) (1 : G →* PUnit.{1})
    (f := Quotient.mk (MulAction.orbitRel G Y)) continuous_quotient_mk'
    orbitMk_smul (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.ofTrivial _ LinearMap.id) n).hom e'.symm).trans ?_
  exact cohomologyInMap_cup (α := (1 : G →* PUnit.{1})) continuous_quotient_mk'
      orbitMk_smul
      (scalarPairing (trivialCoeff G (Fp.{u} p))) _
      (Set.empty_subset (∅ ∪ ∅)) _ _ (Set.empty_subset _) (Set.empty_subset _) _
      (CoeffHom.ofTrivial _ LinearMap.id)
      (CoeffHom.ofTrivial _ LinearMap.id) _ (fun _ _ => rfl) h _ _

theorem orbitRingEquiv_one : orbitRingEquiv hfree 0
    (Cech.one PUnit.{1} (MulAction.orbitRel.Quotient G Y) (ZMod p)) = borelOne := by
  have e := congrArg (trivialGroupIso _ (Fp.{u} p) 0).inv.hom
    (trivialGroupIso_one (p := p) (X := MulAction.orbitRel.Quotient G Y))
  rw [trivialGroupIso_inv_hom] at e
  refine (congrArg (cohomologyInMap (A := Set.univ)
    (A' := Set.univ) (1 : G →* PUnit.{1})
    (f := Quotient.mk (MulAction.orbitRel G Y)) continuous_quotient_mk'
    orbitMk_smul (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.ofTrivial _ LinearMap.id) 0).hom e.symm).trans ?_
  exact cohomologyInMap_unitClass (α := (1 : G →* PUnit.{1})) continuous_quotient_mk'
    orbitMk_smul (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p))
    (ULift.up 1) (fun _ => rfl) fun _ => rfl

end Orbits

section Ring

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Homogeneous classes `β₀, …, βₙ` of the degrees `0, …, n` that generate the groups of these
degrees are a basis of `⨁ᵢ Vᵢ`, if the groups of higher degree vanish. -/
theorem bijective_sum_of_generators {n : ℕ} (β : ∀ i, V i) (h0 : ∀ i ≤ n, β i ≠ 0)
    (h1 : ∀ i ≤ n, ∀ x : V i, ∃ c : k, c • β i = x) (h2 : ∀ i > n, Subsingleton (V i)) :
    Function.Bijective fun c : Fin (n + 1) → k => ∑ j, c j • DirectSum.of V j (β j) := by
  classical
  have e : ∀ (c : Fin (n + 1) → k) (j : Fin (n + 1)),
      (∑ i, c i • DirectSum.of V i (β i)) (j : ℕ) = c j • β j := fun c j => by
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
    · exact (DFinsupp.smul_apply _ _ _).trans (congrArg _ (DirectSum.of_eq_same (j : ℕ) (β j)))
    · intro i _ hij
      exact (DFinsupp.smul_apply _ _ _).trans ((congrArg _ (DirectSum.of_eq_of_ne (i : ℕ) j (β i)
        fun h => hij (Fin.ext h.symm))).trans (smul_zero _))
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨fun c c' h => funext fun j => ?_, fun x => ?_⟩
  · have h' := congrArg (fun x : DirectSum ℕ V => x (j : ℕ)) h
    dsimp only at h'
    rw [e, e] at h'
    exact smul_left_injective k (h0 j (by omega)) h'
  · choose c hc using fun j : Fin (n + 1) => h1 j (by omega) (x j)
    refine ⟨c, DFinsupp.ext fun i => ?_⟩
    by_cases hi : i ≤ n
    · exact (e c ⟨i, by omega⟩).trans (hc ⟨i, by omega⟩)
    · have := h2 i (by omega)
      exact Subsingleton.elim _ _

end Ring

section Two

variable {G : Type} [Group G] (hG : Nat.card G = 2) {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [ConnectedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [T2Space (MulAction.orbitRel.Quotient G Y)] (hfree : ∀ (y : Y) (g : G), g • y = y → g = 1)
  {n : ℕ} (hn : 1 ≤ n)
  (hY : IsModCohomologySphere 2 Y n)
  (hbig : ∀ i > n, Subsingleton
    (Cech.CohomologyGroup (ZMod 2) (MulAction.orbitRel.Quotient G Y) i))

include hG hfree hn hY hbig in
/-- **Free involutions on cohomology spheres**: if `G = ℤ₂` acts freely on the connected space
`Y ∼₂ Sⁿ`, `n ≥ 1`, and `Ȟⁱ(Y/G; ℤ₂) = 0` for `i > n`, then `Y/G ∼₂ Pⁿ(1)`. -/
theorem isCohomologyProjectiveSpace_orbits :
    IsCohomologyProjectiveSpace (ZMod 2) (MulAction.orbitRel.Quotient G Y) n 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ two_ne_zero)
  have : Fact (Nat.card G).Prime := ⟨hG ▸ Nat.prime_two⟩
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have : ConnectedSpace (MulAction.orbitRel.Quotient G Y) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  let Φ := fun i => orbitRingEquiv (p := 2) hfree i
  let s : HBG.{u} 2 G 1 := sOne 2 hG g hg
  let L : ∀ i, BorelGroup 2 G Y i →ₗ[ZMod 2] BorelGroup 2 G Y (i + 1) := fun i =>
    act Set.univ ∅ (trivialCoeff G (Fp.{u} 2)) (Nat.add_comm 1 i) s
  have hA' : ∀ g : G, g • (∅ : Set Y) ⊆ ∅ := smul_empty_subset
  have hC : ∀ i, 0 < i → i < n → Subsingleton (Cech.CohomologyGroup (ZMod 2) Y i) :=
    fun i h0 hi => subsingleton_of_isModCohomologySphere hY (by omega) (by omega)
  have hb : ∀ i > n, Subsingleton (BorelGroup 2 G Y i) := fun i hi =>
    have := hbig i hi
    (Φ i).symm.toEquiv.subsingleton
  let β : ∀ i, BorelGroup 2 G Y i := fun i => Nat.rec borelOne (fun i x => L i x) i
  have hYn : finrank (ZMod 2) (Cech.CohomologyGroup (ZMod 2) Y n) = 1 := by
    have h1 := hY n
    rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
    have : FiniteDimensional (ZMod 2) (Cech.CohomologyGroup (ZMod 2) Y n) :=
      finiteDimensional_of_rankENat_lt_top (h1.trans_lt (ENat.natCast_lt_top _))
    exact_mod_cast (rankENat_eq_finrank (M := Cech.CohomologyGroup (ZMod 2) Y n)).symm.trans h1
  -- they are not zero
  have h0 : ∀ i ≤ n, β i ≠ 0 := by
    intro i
    induction i with
    | zero =>
      intro _ h
      refine one_ne_zero_of_nonempty (k := ZMod 2) (Y := Y) ?_
      rw [← toCech_borelOne (p := 2) (G := G) (X := Y)]
      exact (congrArg _ h).trans (map_zero _)
    | succ i ih =>
      intro hi h
      obtain ⟨y, hy⟩ := ((exact_gysin_two_transfer 2 hG g hg (∅ : Set Y) rfl i hA').2 (β i)).1 h
      refine ih (by omega) (hy.symm.trans ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · obtain ⟨c, rfl⟩ := exists_smul_one_eq_of_connectedSpace y
        refine ((exact_gysin_two_transfer 2 hG g hg (∅ : Set Y) rfl 0 hA').1 _).2
          ⟨c • borelOne, (map_smul _ _ _).trans ?_⟩
        rw [toCech_borelOne]
      · have := hC i hi0 (by omega)
        rw [Subsingleton.elim y 0, map_zero]
  -- the generators in the degrees up to `n`
  have hgen : ∀ i ≤ n, ∀ x : BorelGroup 2 G Y i, ∃ c : ZMod 2, c • β i = x := by
    intro i
    induction i with
    | zero =>
      intro _ x
      obtain ⟨c, hc⟩ := exists_smul_one_eq_of_connectedSpace ((Φ 0).symm x)
      refine ⟨c, (Φ 0).symm.injective (((Φ 0).symm.map_smul c _).trans ?_)⟩
      refine Eq.trans ?_ hc
      exact congrArg (c • ·) ((LinearEquiv.symm_apply_eq _).2 (orbitRingEquiv_one hfree).symm)
    | succ i ih =>
      intro hi x
      rcases hi.lt_or_eq with hlt | rfl
      · have := hC (i + 1) (Nat.succ_pos i) hlt
        obtain ⟨y, rfl⟩ := (exact_gysin_two 2 hG g hg (∅ : Set Y) rfl i hA' x).1
          (Subsingleton.elim (α := Cech.CohomologyGroup (ZMod 2) Y (i + 1)) _ _)
        obtain ⟨c, rfl⟩ := ih (by omega) y
        exact ⟨c, (map_smul (L i) c _).symm⟩
      · have := hb (i + 1 + 1) (Nat.lt_succ_self _)
        obtain ⟨y, rfl⟩ := ((exact_gysin_two_transfer 2 hG g hg (∅ : Set Y) rfl (i + 1) hA').2 x).1
          (Subsingleton.elim (α := BorelGroup 2 G Y (i + 1 + 1)) _ _)
        obtain ⟨y₀, hy₀⟩ := ((exact_gysin_two_transfer 2 hG g hg (∅ : Set Y) rfl (i + 1) hA').2
          (β (i + 1))).1 (Subsingleton.elim (α := BorelGroup 2 G Y (i + 1 + 1)) _ _)
        have hy : y₀ ≠ 0 := by
          rintro rfl
          exact h0 (i + 1) le_rfl (hy₀.symm.trans (map_zero _))
        obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' y₀ hy).1 hYn y
        exact ⟨c, (congrArg (c • ·) hy₀.symm).trans (map_smul _ _ _).symm⟩
  -- the powers of the class of degree one
  let a := (Φ 1).symm (β 1)
  let γ : ∀ i, Cech.CohomologyGroup (ZMod 2) (MulAction.orbitRel.Quotient G Y) i := fun i =>
    (Φ i).symm (β i)
  have hpow : ∀ i, DirectSum.of (Cech.CohomologyGroup (ZMod 2) (MulAction.orbitRel.Quotient G Y))
      1 a ^ i = DirectSum.of _ i (γ i) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero]
      exact congrArg (DirectSum.of _ 0)
        ((LinearEquiv.eq_symm_apply (Φ 0)).2 (orbitRingEquiv_one hfree))
    | succ i ih =>
      rw [pow_succ', ih, of_mul_of_eq (Nat.add_comm 1 i)]
      refine congrArg _ ((LinearEquiv.eq_symm_apply (Φ (i + 1))).2 ?_)
      refine (orbitRingEquiv_cup hfree (Nat.add_comm 1 i) a (γ i)).trans ?_
      refine (congrArg₂ (fun x y => borelCup (Nat.add_comm 1 i) x y)
        ((Φ 1).apply_symm_apply (β 1)) ((Φ i).apply_symm_apply (β i))).trans ?_
      refine (act_cup (scalarPairing (trivialCoeff G (Fp.{u} 2))) (Set.empty_subset (∅ ∪ ∅))
        (Nat.add_comm 1 0) (Nat.add_comm 1 i) (Nat.zero_add i) (Nat.add_comm 1 i) s borelOne
          (β i)).trans ?_
      exact congrArg (L i) (borelCup_one_left (Nat.zero_add i) (β i))
  refine (isTruncatedPolynomial_iff le_rfl).2 ⟨a, ?_⟩
  simp only [hpow]
  refine bijective_sum_of_generators γ (fun i hi h => h0 i hi ?_) (fun i hi x => ?_) hbig
  · exact ((Φ i).symm.map_eq_zero_iff).1 h
  · obtain ⟨c, hc⟩ := hgen i hi (Φ i x)
    refine ⟨c, (((Φ i).symm.map_smul c (β i)).symm.trans (congrArg (Φ i).symm hc)).trans ?_⟩
    exact (Φ i).symm_apply_apply x

end Two

section Projective

open TauCeti Metric

variable (n : ℕ)

/-- The antipodal action is free. -/
theorem antipodal_free (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (g : ℤˣ)
    (h : g • y = y) : g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact absurd (by simpa using h) (ne_neg_of_mem_unit_sphere ℝ y).symm

/-- `ℝPⁿ` is the orbit space of the antipodal action. -/
def antipodalOrbitHomeomorph :
    MulAction.orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      RealProjectiveSpace n where
  toFun := Quotient.lift (RealProjectiveSpace.mk n) fun x y ⟨g, hg⟩ => by
    refine (RealProjectiveSpace.mk_eq_mk_iff n x y).2 ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl (hg.symm.trans (one_smul _ _))
    · exact Or.inr (hg.symm.trans (Sphere.neg_one_smul y))
  invFun := RealProjectiveSpace.lift n (Quotient.mk (MulAction.orbitRel ℤˣ _)) fun x =>
    Quotient.sound ⟨-1, Sphere.neg_one_smul x⟩
  left_inv x := Quotient.inductionOn x fun y => RealProjectiveSpace.lift_mk n _ _ y
  right_inv x := by
    induction x using RealProjectiveSpace.inductionOn with
    | h x => rw [RealProjectiveSpace.lift_mk]; rfl
  continuous_toFun := (RealProjectiveSpace.continuous_mk n).quotient_lift _
  continuous_invFun := (RealProjectiveSpace.isQuotientMap_mk n).continuous_iff.2
    ((continuous_quotient_mk' (s := MulAction.orbitRel ℤˣ _)).congr fun x =>
      (RealProjectiveSpace.lift_mk n _ _ x).symm)

/-- `ℝPⁿ` has dimension `n`. -/
theorem isLocallyEuclidean_realProjectiveSpace :
    IsLocallyEuclidean n (RealProjectiveSpace n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  refine isLocallyEuclidean_iff.2 fun x => ?_
  induction x using RealProjectiveSpace.inductionOn with
  | h y =>
    have h1 : IsLocallyEuclideanAt y n := by
      have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) y
      rwa [finrank_euclideanSpace_fin] at h
    obtain ⟨e, he, hee⟩ := (RealProjectiveSpace.isCoveringMap_mk n).isLocalHomeomorph y
    let t : e.source := ⟨y, he⟩
    have h2 : IsLocallyEuclideanAt t n :=
      .of_map e.open_source.isOpenEmbedding_subtypeVal h1
    have h3 := h2.map e.isOpenEmbedding_restrict
    rw [hee]
    exact h3

/-- **The mod 2 cohomology ring of `ℝPⁿ`**, `n ≥ 1`: `ℝPⁿ ∼₂ Pⁿ(1)`. -/
theorem isCohomologyProjectiveSpace_realProjectiveSpace {n : ℕ} (hn : 1 ≤ n) :
    IsCohomologyProjectiveSpace (ZMod 2) (RealProjectiveSpace n) n 1 := by
  let e := antipodalOrbitHomeomorph n
  have := e.symm.t2Space
  have := e.symm.compactSpace
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.lt_succ_of_le hn) 0 zero_le_one)
  refine Cech.IsCohomologyProjectiveSpace.of_homeomorph ?_ e.symm
  exact isCohomologyProjectiveSpace_orbits (G := ℤˣ) (by simp) (antipodal_free n) hn
    (isModCohomologySphere_sphere 2 finrank_euclideanSpace_fin (by omega)) fun i hi =>
      subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
        ((isLocallyEuclidean_realProjectiveSpace n).homeomorph e.symm) (Fp.{0} 2) hi

end Projective

end TopComb.CechBorel
