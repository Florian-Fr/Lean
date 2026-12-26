module

public import TopComb.Smith.Acyclic
public import TopComb.Smith.Realization
public import TopComb.Smith.Singular
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Group homology from actions with finite stabilizers

Let a group `G` act regularly (in the sense of G. Bredon) on a simplicial complex `K`, and let `k`
be a commutative ring such that the stabilizers of the simplices are finite and their orders are
units of `k`.

* `TopComb.DavisComplex.isAcyclic_of_contractibleSpace`: a complex with a contractible realization
  is acyclic.
* `TopComb.DavisComplex.projective_of_permutation`: a permutation representation with such
  stabilizers is projective, by averaging over the stabilizers.
* `TopComb.DavisComplex.chainResolution`: if `K` is acyclic over `k`, then the simplicial chains of
  `K` are a projective resolution of the trivial representation.
* `TopComb.DavisComplex.groupHomologyIsoQuotient`: hence **the homology of `G` with coefficients
  in `k` is the homology of the orbit complex `K/G`.**
* `TopComb.DavisComplex.nonempty_groupHomologyIsoOrbitSpace`: for contractible `K` it is the
  singular homology of the orbit space of the realization.

## References

* K. S. Brown, *Cohomology of groups*, Springer, 1982.
* G. E. Bredon, *Introduction to compact transformation groups*, Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open Finsupp Representation MonoidalCategory

universe u

namespace TopComb.DavisComplex

/-! ### Contractible complexes are acyclic -/

/-- A complex with a contractible realization is acyclic with all coefficients. -/
theorem isAcyclic_of_contractibleSpace {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [ContractibleSpace K.Realization] (k : Type u) [CommRing k] :
    IsAcyclic K k := by
  let e (n : ℕ) := (HomologicalComplex.homologyFunctor _ _ n).mapIso (relChainComplexBotIso K k) ≪≫
    orderedSimplicialHomologyIsoSingularHomology K k n
  have hsurj : Function.Surjective (relAugmentation K ⊥ k) := fun r => by
    obtain ⟨x⟩ : Nonempty K.Realization := inferInstance
    obtain ⟨v, -⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
    exact ⟨single ⟨RealizationCell.vertex K v, fun h => h.elim⟩ r, relAugmentation_single ..⟩
  refine ⟨fun i => ?_, ?_, hsurj⟩
  · refine ModuleCat.subsingleton_of_isZero (IsZero.of_iso ?_ (e (i + 1)))
    exact isZero_singularHomologyFunctor_of_contractibleSpace _ _ i.succ_ne_zero
  · let X := relChainComplex K ⊥ k
    let φ : X.X 0 ⟶ ModuleCat.of k k := ModuleCat.ofHom (relAugmentation K ⊥ k)
    have hφ : X.d 1 0 ≫ φ = 0 := by
      ext y
      exact relAugmentation_boundary K k y
    let ψ : X.homology 0 ⟶ ModuleCat.of k k :=
      X.isoHomologyι₀.hom ≫ X.descOpcycles φ 1 (by simp) hφ
    have hψ : Function.Surjective ψ := fun r => by
      obtain ⟨x, hx⟩ := hsurj r
      have h : X.pOpcycles 0 ≫ X.isoHomologyι₀.inv ≫ ψ = φ := by simp [ψ]
      exact ⟨X.isoHomologyι₀.inv (X.pOpcycles 0 x), (congr($h x)).trans hx⟩
    let e₀ : X.homology 0 ≅ ModuleCat.of k k :=
      e 0 ≪≫ asIso ((TopCat.of K.Realization).singularHomology₀ε (ModuleCat.of k k))
    have hinj : Function.Injective (e₀.inv ≫ ψ) :=
      OrzechProperty.injective_of_surjective_endomorphism (e₀.inv ≫ ψ).hom
        (hψ.comp e₀.toLinearEquiv.symm.surjective)
    have h₁ : IsIso (e₀.inv ≫ ψ) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨hinj, hψ.comp e₀.toLinearEquiv.symm.surjective⟩
    have h₂ : IsIso ψ := IsIso.of_isIso_comp_left e₀.inv ψ
    have : IsIso (X.descOpcycles φ 1 (by simp) hφ) :=
      IsIso.of_isIso_comp_left X.isoHomologyι₀.hom _
    have h := ((ChainComplex.isIso_descOpcycles_iff X φ hφ).mp this).1
    rw [ShortComplex.moduleCat_exact_iff] at h
    exact fun x hx => h x hx

/-! ### Permutation representations with finite stabilizers -/

/-- **A permutation representation with finite stabilizers whose orders are invertible is
projective.** -/
theorem projective_of_permutation {k G X : Type u} [CommRing k] [Group G] [MulAction G X]
    (ρ : Representation k G (X →₀ k)) (hρ : ∀ g x r, ρ g (single x r) = single (g • x) r)
    (hX : ∀ x : X, Finite (MulAction.stabilizer G x) ∧
      IsUnit (Nat.card (MulAction.stabilizer G x) : k)) :
    Projective (Rep.of ρ) := by
  classical
  refine ⟨fun {M N} f e he => ?_⟩
  choose s hs using (Rep.epi_iff_surjective e).mp he
  let q (x : X) : X := (Quotient.mk (MulAction.orbitRel G X) x).out
  have hq (x : X) : ∃ g : G, g • q x = x :=
    (MulAction.orbitRel G X).symm (Quotient.mk_out (s := MulAction.orbitRel G X) x)
  have hq' (g : G) (x : X) : q (g • x) = q x := congrArg Quotient.out
    (Quotient.sound (s := MulAction.orbitRel G X) (MulAction.mem_orbit x g))
  choose t ht using hq
  have hfin (x : X) := (hX x).1
  let := fun x : X => Fintype.ofFinite (MulAction.stabilizer G x)
  let m (x : X) : M := (((hX x).2.unit⁻¹ : kˣ) : k) •
    ∑ h : MulAction.stabilizer G x, M.ρ h (s (f.hom (single x 1)))
  have hm (x : X) (g : G) (hg : g • x = x) : M.ρ g (m x) = m x := by
    simp only [m, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : MulAction.stabilizer G x)) _ _ fun h => ?_
    simp
  have hm' (x : X) : e.hom (m x) = f.hom (single x 1) := by
    have h (h : MulAction.stabilizer G x) :
        e.hom (M.ρ h (s (f.hom (single x 1)))) = f.hom (single x 1) := by
      rw [Rep.hom_comm_apply, hs, ← Rep.hom_comm_apply]
      exact congrArg _ ((hρ _ _ _).trans (by rw [show (h : G) • x = x from h.2]))
    simp only [m, map_smul, map_sum, h, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    rw [IsUnit.val_inv_mul, one_smul]
  let φ (x : X) : M := M.ρ (t x) (m (q x))
  have hφ (g : G) (x : X) : φ (g • x) = M.ρ g (φ x) := by
    have h : ((t x)⁻¹ * g⁻¹ * t (g • x)) • q x = q x := by
      have := ht (g • x)
      rw [hq'] at this
      rw [mul_smul, mul_smul, this, inv_smul_smul, inv_smul_eq_iff, ht]
    have h' := hm _ _ h
    simp only [φ, hq']
    nth_rw 2 [← h']
    simp only [← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  refine ⟨Rep.ofHom ⟨Finsupp.linearCombination k φ, fun g => lhom_ext fun x r => ?_⟩, ?_⟩
  · simp [hρ, hφ]
  · refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| lhom_ext fun x r => ?_
    have h : e.hom (φ x) = f.hom (single x 1) := by
      simp only [φ]
      rw [Rep.hom_comm_apply, hm', ← Rep.hom_comm_apply]
      exact congrArg _ ((hρ _ _ _).trans (by rw [ht]))
    have h' : single x r = r • single x (1 : k) := by simp
    simp only [Rep.hom_comp]
    change e.hom (linearCombination k φ (single x r)) = f.hom (single x r)
    rw [linearCombination_single, map_smul, h, h', map_smul]

/-! ### The chains as a resolution -/

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (G : Type u) [Group G]
  [MulAction G V] (k : Type u) [CommRing k]

instance isInvariant_bot : IsInvariant (⊥ : PreAbstractSimplicialComplex V) G :=
  ⟨fun _ _ h => h.elim⟩

section Complex

variable [K.IsSimplicialAction G]

/-- The simplicial chains of a complex with a simplicial action, as a complex of
representations. -/
def chainComplexRep : ChainComplex (Rep.{u} k G) ℕ :=
  ChainComplex.of (fun n => Rep.of (chainRep (K := K) (L := ⊥) (G := G) k n))
    (fun n => Rep.ofHom ⟨RelChain.boundary k n, fun g => boundary_comp_chainRep k g n⟩) fun n =>
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| by
        simpa using RelChain.boundary_boundary (K := K) (L := ⊥) (R := k) n

theorem chainComplexRep_d (n : ℕ) : (chainComplexRep K G k).d (n + 1) n =
    Rep.ofHom ⟨RelChain.boundary k n, fun g => boundary_comp_chainRep k g n⟩ := by
  simp only [chainComplexRep, ChainComplex.of_d]

variable {K k} in
/-- The chains of an acyclic complex are exact in positive degrees. -/
theorem exists_boundary_eq (h : IsAcyclic K k) {n : ℕ} {x : RelChain K ⊥ k (n + 1)}
    (hx : RelChain.boundary k n x = 0) : ∃ y, RelChain.boundary k (n + 1) y = x := by
  have h₁ : (relChainComplex K ⊥ k).ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (@ModuleCat.isZero_of_subsingleton _ _ _ (h.1 n))
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h₁
  obtain ⟨y, hy⟩ := h₁ x ((congr(($(relChainComplex_d (K := K) (L := ⊥) k n)).hom x)).trans hx)
  exact ⟨y, (congr(($(relChainComplex_d (K := K) (L := ⊥) k (n + 1))).hom y)).symm.trans hy⟩

variable [LinearOrder (MulAction.orbitRel.Quotient G V)] [IsOrbitOrder G V]

variable {K} in
/-- The augmentation of the chains, as a map of representations. -/
def augmentationRep (hA : ConditionA' K G) :
    Rep.of (chainRep (K := K) (L := ⊥) (G := G) k 0) ⟶ Rep.trivial k G k :=
  Rep.ofHom ⟨relAugmentation K ⊥ k, fun g => lhom_ext fun c r => by
    simp [chainRep_single k hA]⟩

variable {K} in
/-- The augmentation of the chain complex. -/
def chainAugmentation (hA : ConditionA' K G) :
    chainComplexRep K G k ⟶ (ChainComplex.single₀ (Rep.{u} k G)).obj (Rep.trivial k G k) :=
  ((chainComplexRep K G k).toSingle₀Equiv _).symm ⟨augmentationRep G k hA, by
    rw [chainComplexRep_d]
    exact Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext
      (relAugmentation_boundary K k)⟩

variable {K} in
theorem quasiIso_chainAugmentation (hA : ConditionA' K G) (h : IsAcyclic K k) :
    QuasiIso (chainAugmentation G k hA) where
  quasiIsoAt m := by
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      have hf : (chainAugmentation G k hA).f 0 = augmentationRep G k hA :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat k)),
          ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hx' : relAugmentation K ⊥ k x = 0 := (congr(($hf).hom x)).symm.trans hx
        obtain ⟨y, hy⟩ := h.2.1 x hx'
        exact ⟨y, (congr(($(chainComplexRep_d K G k 0)).hom y)).trans hy⟩
      · refine (Rep.epi_iff_surjective _).mpr fun r => ?_
        obtain ⟨x, hx⟩ := h.2.2 r
        exact ⟨x, (congr(($hf).hom x)).trans hx⟩
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat k)),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, hy⟩ := exists_boundary_eq h
        ((congr(($(chainComplexRep_d K G k m)).hom x)).symm.trans hx)
      exact ⟨y, (congr(($(chainComplexRep_d K G k (m + 1))).hom y)).trans hy⟩

end Complex

/-! ### The homology of the orbit complex -/

section Regular

variable [IsRegularAction K G]

omit [LinearOrder V] in
variable {K G k} in
/-- For a regular action the stabilizer of a simplex is contained in the stabilizers of its
vertices. So its order is a unit if the orders of the stabilizers of the vertices are units. -/
theorem finite_stabilizer_cell
    (h : ∀ v : V, Finite (MulAction.stabilizer G v) ∧
      IsUnit (Nat.card (MulAction.stabilizer G v) : k)) {n : ℕ} (c : RelCell K ⊥ n) :
    Finite (MulAction.stabilizer G c) ∧ IsUnit (Nat.card (MulAction.stabilizer G c) : k) := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces c.cell.1.2).1
  have hle : MulAction.stabilizer G c ≤ MulAction.stabilizer G v := fun g hg =>
    (IsRegularAction.conditionA' (K := K) (G := G)).smul_eq_of_map_eq c.cell.1.2
      (congrArg (fun d : RelCell K ⊥ n => d.cell.1.1) hg) v hv
  have := (h v).1
  refine ⟨Finite.of_injective _ (Subgroup.inclusion_injective hle), ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
  have h' := (h v).2
  rw [hm, Nat.cast_mul] at h'
  exact isUnit_of_mul_isUnit_left h'

variable [LinearOrder (MulAction.orbitRel.Quotient G V)] [IsOrbitOrder G V]

variable {K} in
/-- **The chains of an acyclic complex with a regular action are a projective resolution** of the
trivial representation, if the orders of the stabilizers are finite and invertible. -/
def chainResolution (h : IsAcyclic K k) (hst : ∀ v : V, Finite (MulAction.stabilizer G v) ∧
    IsUnit (Nat.card (MulAction.stabilizer G v) : k)) :
    ProjectiveResolution (Rep.trivial k G k) where
  complex := chainComplexRep K G k
  projective n := projective_of_permutation (chainRep (K := K) (L := ⊥) (G := G) k n)
    (fun g c r => chainRep_single k IsRegularAction.conditionA' g c r) (finite_stabilizer_cell hst)
  π := chainAugmentation G k IsRegularAction.conditionA'
  quasiIso := quasiIso_chainAugmentation G k IsRegularAction.conditionA' h

/-- The map from the coinvariants of the chains of `K` to the chains of `K/G`. -/
def coinvariantsToQuotient (n : ℕ) :
    ((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).obj
        (Rep.of (chainRep (K := K) (L := ⊥) (G := G) k n)) ⟶
      ModuleCat.of k (RelChain (K.quotient G) (preQuotient G ⊥) k n) :=
  ModuleCat.ofHom (Coinvariants.lift _
    (quotientChainMap (K := K) (L := ⊥) (G := G) k n ∘ₗ (TensorProduct.lid k _).toLinearMap)
    fun g => TensorProduct.ext' fun a x => by
      have h := LinearMap.congr_fun
        (quotientChainMap_comp_chainRep (K := K) (L := ⊥) k g n) x
      rw [LinearMap.comp_apply] at h
      simp [h])

omit [IsOrbitOrder G V] in
theorem coinvariantsToQuotient_mk (n : ℕ) (a : k) (x : RelChain K ⊥ k n) :
    (coinvariantsToQuotient K G k n).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k G k) (Rep.of (chainRep k n)) a x) =
      a • quotientChainMap (G := G) k n x := by
  change quotientChainMap (G := G) k n (TensorProduct.lid k _ (a ⊗ₜ x)) = _
  rw [TensorProduct.lid_tmul, map_smul]

theorem isIso_coinvariantsToQuotient (n : ℕ) : IsIso (coinvariantsToQuotient K G k n) := by
  have hbot : (⊥ : PreAbstractSimplicialComplex V) ≤ K.toPreAbstractSimplicialComplex := bot_le
  let mk' := Rep.coinvariantsTensorMk (Rep.trivial k G k)
    (Rep.of (chainRep (K := K) (L := ⊥) (G := G) k n))
  let σ := Finsupp.linearCombination k fun d =>
    mk' (1 : k) (single (liftCell (G := G) hbot d) (1 : k))
  have h₁ : (coinvariantsToQuotient K G k n) ≫ ModuleCat.ofHom σ = 𝟙 _ := by
    refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a => lhom_ext fun c r => ?_)
    change σ ((coinvariantsToQuotient K G k n).hom (mk' a (single c r))) = mk' a (single c r)
    obtain ⟨g, hg⟩ := exists_smul_eq_of_orbitCell_eq hbot
      (orbitCell_liftCell hbot (orbitCell G hbot c))
    have h : mk' a (single c r) = mk' a (single (liftCell hbot (orbitCell G hbot c)) r) := by
      have h' := Coinvariants.mk_self_apply
        ((Rep.trivial k G k).ρ.tprod (chainRep (K := K) (L := ⊥) (G := G) k n)) g
        (a ⊗ₜ single (liftCell hbot (orbitCell G hbot c)) r)
      rw [Representation.tprod_apply, TensorProduct.map_tmul,
        chainRep_single k IsRegularAction.conditionA', hg] at h'
      exact h'
    rw [coinvariantsToQuotient_mk, quotientChainMap_single_eq hbot, h, smul_single,
      linearCombination_single]
    have h₁ : single (liftCell hbot (orbitCell G hbot c)) r =
      r • single (liftCell hbot (orbitCell G hbot c)) (1 : k) := by simp
    have h₂ : mk' a = a • mk' (1 : k) := by rw [← map_smul]; simp
    rw [h₁, map_smul, h₂, LinearMap.smul_apply, smul_smul, smul_eq_mul, mul_comm]
  have h₂ : ModuleCat.ofHom σ ≫ (coinvariantsToQuotient K G k n) = 𝟙 _ := by
    refine ModuleCat.hom_ext (lhom_ext fun d r => ?_)
    change (coinvariantsToQuotient K G k n).hom (σ (single d r)) = single d r
    rw [linearCombination_single, map_smul, coinvariantsToQuotient_mk,
      quotientChainMap_single_eq hbot, orbitCell_liftCell]
    simp
  exact ⟨_, h₁, h₂⟩

/-- The coinvariants of the chains of `K` are the chains of the orbit complex. -/
def coinvariantsIso :
    (chainComplexRep K G k).coinvariantsTensorObj (Rep.trivial k G k) ≅
      relChainComplex (K.quotient G) (preQuotient G ⊥) k :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => @asIso _ _ _ _ (coinvariantsToQuotient K G k n)
      (isIso_coinvariantsToQuotient K G k n))
    (by
      rintro i j (rfl : j + 1 = i)
      refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a => LinearMap.ext fun x => ?_)
      have h₁ : (relChainComplex (K.quotient G) (preQuotient G ⊥) k).d (j + 1) j =
        ModuleCat.ofHom (RelChain.boundary k j) := relChainComplex_d k j
      have h₂ := LinearMap.congr_fun (RelChain.boundary_comp_map (R := k)
        (K.quotientProjSimplicialMap G) quotientProjSimplicialMap_mapsTo j) x
      let mk' (n : ℕ) := Rep.coinvariantsTensorMk (Rep.trivial k G k)
        (Rep.of (chainRep (K := K) (L := ⊥) (G := G) k n))
      have h₃ : (((chainComplexRep K G k).coinvariantsTensorObj (Rep.trivial k G k)).d
          (j + 1) j).hom (mk' (j + 1) a x) = mk' j a (RelChain.boundary k j x) :=
        congrArg (mk' j a) (congr(($(chainComplexRep_d K G k j)).hom x))
      have h₄ := (congr(($h₁).hom ((coinvariantsToQuotient K G k (j + 1)).hom
        (mk' (j + 1) a x)))).trans ((congrArg (RelChain.boundary k j)
          (coinvariantsToQuotient_mk K G k (j + 1) a x)).trans (map_smul ..))
      exact (h₄.trans (congrArg (a • ·) h₂)).trans
        ((coinvariantsToQuotient_mk K G k j a _).symm.trans
          (congrArg (coinvariantsToQuotient K G k j).hom h₃.symm)))

variable {K} in
/-- **The homology of a group with a regular action on an acyclic complex** is the homology of the
orbit complex, if the orders of the stabilizers are finite and invertible in the ring of
coefficients. -/
def groupHomologyIsoQuotient (h : IsAcyclic K k)
    (hst : ∀ v : V, Finite (MulAction.stabilizer G v) ∧
      IsUnit (Nat.card (MulAction.stabilizer G v) : k)) (n : ℕ) :
    groupHomology (Rep.trivial k G k) n ≅
      (relChainComplex (K.quotient G) (preQuotient G ⊥) k).homology n :=
  groupHomologyIso _ n (chainResolution G k h hst) ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (coinvariantsIso K G k)

end Regular

/-- **The homology of a group with a regular action on a contractible complex** is the singular
homology of the orbit space, if the orders of the stabilizers are finite and invertible in the ring
of coefficients. -/
theorem nonempty_groupHomologyIsoOrbitSpace {V : Type u} (K : AbstractSimplicialComplex V)
    (G : Type u) [Group G] [MulAction G V] [IsRegularAction K G] [ContractibleSpace K.Realization]
    (k : Type u) [CommRing k] (hst : ∀ v : V, Finite (MulAction.stabilizer G v) ∧
      IsUnit (Nat.card (MulAction.stabilizer G v) : k)) (n : ℕ) :
    letI := realizationMulAction K G
    Nonempty (groupHomology (Rep.trivial k G k) n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (MulAction.orbitRel.Quotient G K.Realization))) := by
  let _ := realizationMulAction K G
  let _ := orbitQuotientLinearOrder G V
  let _ := orbitLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  refine ⟨groupHomologyIsoQuotient G k (isAcyclic_of_contractibleSpace K k) hst n ≪≫
    eqToIso (by rw [preQuotient_bot]; rfl) ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (relChainComplexBotIso (K.quotient G) k) ≪≫
    orderedSimplicialHomologyIsoSingularHomology (K.quotient G) k n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (realizationQuotientHomeomorph K G).symm)⟩

end TopComb.DavisComplex
