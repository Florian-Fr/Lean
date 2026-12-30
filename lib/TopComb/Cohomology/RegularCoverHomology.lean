module

public import TopComb.Cohomology.CoinvariantComplexes
public import TopComb.Cohomology.SpherePeriodAction
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

/-!
# The homology of the base of a regular cover beyond the connectivity of the total space

Let `q : E → B` be the quotient map of a covering space action of a group `G`, and let `E` be path
connected with `H_i(E; ℤ) = 0` for `0 < i ≤ n`.

* `RegularCover.nsmul_homology_eq_zero`: if `H_{n+2}(E; ℤ) = 0`, `G` acts trivially on
  `H_{n+1}(E; ℤ)` and is perfect, then a number that annihilates `H_{n+2}(G; ℤ)` also annihilates
  `H_{n+2}(B; ℤ)`.
* `RegularCover.groupHomology_eq_zero`: if `G` is finite and acts trivially on `H_{n+1}(E; ℤ)`, this
  group is torsion free, and `H_{n+2}(B; ℤ) = 0`, then `H_{n+2}(G; ℤ) = 0`. For instance, the group
  `H_4(G; ℤ)` is zero if `G` acts freely on `S³`.

Both follow from the exact sequence
`H_1(G; H_{n+1}(E)) → H_{n+2}(B) → H_{n+2}(G; ℤ) → H_{n+1}(E)_G`
of low degrees in the spectral sequence of the cover, in the form of
`TopComb.Cohomology.CoinvariantComplexes`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Chapter VII, Section 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits groupHomology TopComb.SpherePeriod TauCeti AlgebraicTopology

namespace TopComb.RegularCover

variable {G : Type} [Group G]

/-- A representation with trivial underlying module is zero. -/
theorem isZero_of_underlying {N : Rep.{0} ℤ G} (h : IsZero ((underlying G).obj N)) : IsZero N :=
  (IsZero.iff_id_eq_zero _).mpr ((underlying G).map_injective (h.eq_of_src _ _))

/-- The coefficients of the coinvariants of `ℤ ⊗ N` are those of `H_0(G; N)`. -/
def coinvariantsIso : (Rep.coinvariantsTensor ℤ G).obj (Rep.trivial ℤ G ℤ) ≅ functor ℤ G 0 :=
  Functor.isoWhiskerRight (MonoidalCategory.leftUnitorNatIso (Rep.{0} ℤ G))
    (Rep.coinvariantsFunctor ℤ G) ≪≫
      (NatIso.ofComponents (fun N => H0Iso N) fun f => map_id_comp_H0Iso_hom f).symm

section Chains

variable (E : Type) [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

/-- The singular chains of a `G`-space as a complex of representations. -/
abbrev chains : ChainComplex (Rep.{0} ℤ G) ℕ := singularChainsRep ℤ (TopCat.of E) G

/-- The homology of the complex of representations is the homology of the space. -/
def chainsHomologyIso (i : ℕ) : (chains (G := G) E).homology i ≅ homologyRep G ℤ E i :=
  homologyIso _ ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (singularChainsRepForget₂Iso ℤ (TopCat.of E) G)) fun g => by
      have h : action (chains (G := G) E) g ≫
          (singularChainsRepForget₂Iso ℤ (TopCat.of E) G).hom =
          (singularChainsRepForget₂Iso ℤ (TopCat.of E) G).hom ≫
            (singularChains ℤ).map (smulTop G E g) := by
        ext i x
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f]
        exact LinearMap.congr_fun
          (singularChainsRepresentation_apply (k := ℤ) (E := TopCat.of E) i g) x
      change HomologicalComplex.homologyMap _ i ≫ HomologicalComplex.homologyMap _ i =
        HomologicalComplex.homologyMap _ i ≫ HomologicalComplex.homologyMap
          ((singularChains ℤ).map (smulTop G E g)) i
      rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_comp]

/-- `H_i(E; ℤ)`. -/
abbrev intHomology (E : Type) [TopologicalSpace E] (i : ℕ) : ModuleCat.{0} ℤ :=
  ((singularChains ℤ).obj (TopCat.of E)).homology i

theorem isZero_chainsHomology {i : ℕ} (h : IsZero (intHomology E i)) :
    IsZero ((chains (G := G) E).homology i) :=
  isZero_of_underlying (h.of_iso ((underlying G).mapIso (chainsHomologyIso E i)))

/-- The homology of a path connected `G`-space in degree zero is the trivial representation. -/
def chainsHomologyZeroIso [PathConnectedSpace E] :
    (chains (G := G) E).homology 0 ≅ Rep.trivial ℤ G ℤ :=
  chainsHomologyIso E 0 ≪≫ augmentation G E

end Chains

/-- An annihilator of a homology group of a complex of abelian groups, tested on chains. -/
theorem nsmul_homology_eq_zero_iff (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n r : ℕ) :
    (∀ x : C.homology (n + 1), r • x = 0) ↔
      ∀ c : C.X (n + 1), C.d (n + 1) n c = 0 → ∃ e, C.d (n + 2) (n + 1) e = r • c := by
  constructor
  · intro h c hc
    let z := C.moduleCatCyclesMk c n (ChainComplex.next_nat_succ n) hc
    have hz : C.iCycles (n + 1) z = c := C.iCycles_moduleCatCyclesMk ..
    have h1 : C.homologyπ (n + 1) (r • z) = 0 := by rw [map_nsmul]; exact h _
    obtain ⟨e, he⟩ := (C.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ (n + 1)) _).mp h1
    refine ⟨e, ?_⟩
    refine (C.moduleCat_iCycles_toCycles_apply (n + 1) (n + 2) e).symm.trans ?_
    exact (congrArg (C.iCycles (n + 1)) he).trans (by rw [map_nsmul, hz])
  · intro h x
    obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective (n + 1) x
    rw [← map_nsmul]
    obtain ⟨e, he⟩ := h (C.iCycles (n + 1) z) (C.moduleCat_d_iCycles_apply (n + 1) n z)
    refine (C.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ (n + 1)) _).mpr ⟨e, ?_⟩
    apply C.moduleCat_iCycles_injective (n + 1)
    refine (C.moduleCat_iCycles_toCycles_apply (n + 1) (n + 2) e).trans (he.trans ?_)
    rw [map_nsmul]

/-- `H_1(G; N) = 0` for a trivial representation of a perfect group. -/
theorem isZero_groupHomology_one (hG : commutator G = ⊤) (N : Rep.{0} ℤ G) [N.IsTrivial] :
    IsZero (groupHomology N 1) := by
  have h0 : Subsingleton (Group.Abelianization G) := by
    rw [Group.Abelianization, hG]
    exact QuotientGroup.subsingleton_quotient_top
  have h1 : Subsingleton (Additive (Group.Abelianization G)) := h0
  have h2 := (H1AddEquivOfIsTrivial N).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  [ContinuousConstSMul G E] {q : C(E, B)} (c : IsQuotientCoveringMap q G)

/-- The chains of the base are the coinvariants of the chains of the total space. -/
def coinvariantChainsIso :
    ((functor ℤ G 0).mapHomologicalComplex _).obj (chains (G := G) E) ≅
      (singularChains ℤ).obj (TopCat.of B) :=
  (NatIso.mapHomologicalComplex (coinvariantsIso (G := G)) _).symm.app _ ≪≫
    IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso
      (E := TopCat.of E) (B := TopCat.of B) (p := TopCat.ofHom q) c ℤ

include c

theorem nsmul_homology_base_iff (n r : ℕ) :
    (∀ x : intHomology B (n + 1), r • x = 0) ↔
      ∀ y : groupHomology ((chains (G := G) E).X (n + 1)) 0,
        Coinvariants.d₀ (chains (G := G) E) (n + 1) n y = 0 →
          ∃ e, Coinvariants.d₀ (chains (G := G) E) (n + 2) (n + 1) e = r • y := by
  refine Iff.trans ?_ (nsmul_homology_eq_zero_iff
    (((functor ℤ G 0).mapHomologicalComplex _).obj (chains (G := G) E)) n r)
  let e := ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
    (coinvariantChainsIso c)).toLinearEquiv
  refine ⟨fun h x => e.injective ?_, fun h x => e.symm.injective ?_⟩
  · rw [map_nsmul, map_zero]
    exact h _
  · rw [map_nsmul, map_zero]
    exact h _

variable [PathConnectedSpace E] {n : ℕ} (hE : ∀ i, 0 < i → i ≤ n → IsZero (intHomology E i))

include hE in
/-- The group `H_{n+2}(G; ℤ)` by dimension shifting along the chains of the total space. -/
theorem nonempty_groupHomology_iso : Nonempty (groupHomology (Rep.trivial ℤ G ℤ) (n + 2) ≅
    groupHomology (boundaries (chains (G := G) E) n) 1) := by
  have := c.isCancelSMul
  obtain ⟨e⟩ := Coinvariants.nonempty_iso_boundaries (chains (G := G) E) n
    (fun i h h' => isZero_chainsHomology E (hE i h h')) 0
  rw [zero_add] at e
  exact ⟨(functor ℤ G (n + 2)).mapIso (chainsHomologyZeroIso E).symm ≪≫ e⟩

include hE in
/-- **Annihilators of the homology of the base**: let `q : E → B` be the quotient map of a covering
space action of a perfect group `G` on a path connected space with `H_i(E; ℤ) = 0` for `0 < i ≤ n`
and for `i = n + 2`, such that `G` acts trivially on `H_{n+1}(E; ℤ)`. If `r` annihilates
`H_{n+2}(G; ℤ)`, then `r` annihilates `H_{n+2}(B; ℤ)`. -/
theorem nsmul_homology_eq_zero (h₂ : IsZero (intHomology E (n + 2)))
    (ht : ∀ (g : G) x, (homologyRep G ℤ E (n + 1)).ρ g x = x) (hG : commutator G = ⊤) {r : ℕ}
    (hr : ∀ x : groupHomology (Rep.trivial ℤ G ℤ) (n + 2), r • x = 0) (x : intHomology B (n + 2)) :
    r • x = 0 := by
  have := c.isCancelSMul
  have : (homologyRep G ℤ E (n + 1)).IsTrivial := ⟨fun g => LinearMap.ext (ht g)⟩
  obtain ⟨e⟩ := nonempty_groupHomology_iso c hE
  refine (nsmul_homology_base_iff c (n + 1) r).mpr (fun y hy => Coinvariants.exists_eq_nsmul _
    ((isZero_groupHomology_one hG (homologyRep G ℤ E (n + 1))).of_iso
      ((functor ℤ G 1).mapIso (chainsHomologyIso E (n + 1))))
    (isZero_chainsHomology E h₂) (fun z => ?_) y hy) x
  apply e.symm.toLinearEquiv.injective
  rw [map_nsmul, map_zero]
  exact hr _

include hE in
/-- **Vanishing group homology from a free action**: let `q : E → B` be the quotient map of a
covering space action of a finite group `G` on a path connected space with `H_i(E; ℤ) = 0` for
`0 < i ≤ n`, such that `G` acts trivially on `H_{n+1}(E; ℤ)` and this group is torsion free. If
`H_{n+2}(B; ℤ) = 0`, then `H_{n+2}(G; ℤ) = 0`. -/
theorem groupHomology_eq_zero [Finite G]
    (ht : ∀ (g : G) x, (homologyRep G ℤ E (n + 1)).ρ g x = x)
    (hf : ∀ (r : ℕ) (x : intHomology E (n + 1)), r ≠ 0 → r • x = 0 → x = 0)
    (hB : IsZero (intHomology B (n + 2))) (x : groupHomology (Rep.trivial ℤ G ℤ) (n + 2)) :
    x = 0 := by
  have := c.isCancelSMul
  have hT : (homologyRep G ℤ E (n + 1)).IsTrivial := ⟨fun g => LinearMap.ext (ht g)⟩
  obtain ⟨e⟩ := nonempty_groupHomology_iso c hE
  apply e.toLinearEquiv.injective
  rw [map_zero]
  refine Coinvariants.eq_zero_of_boundaries (chains (G := G) E) (r := Nat.card G) (fun y hy => ?_)
    (fun z => natCard_nsmul_eq_zero z) (fun y hy => ?_) _
  · let e' := ((functor ℤ G 0).mapIso (chainsHomologyIso E (n + 1)) ≪≫
      H0IsoOfIsTrivial (homologyRep G ℤ E (n + 1))).toLinearEquiv
    apply e'.injective
    rw [map_zero]
    exact hf (Nat.card G) (e' y) Nat.card_pos.ne'
      ((map_nsmul e' _ y).symm.trans ((congrArg e' hy).trans (map_zero e')))
  · have := ModuleCat.subsingleton_of_isZero hB
    obtain ⟨b, hb⟩ := (nsmul_homology_base_iff c (n + 1) 1).mp (fun _ => Subsingleton.elim _ _) y hy
    exact ⟨b, hb.trans (one_smul ℕ y)⟩

end TopComb.RegularCover
