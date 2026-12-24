module

public import TopComb.GCW.CellularComparison.SimplexGenerators
public import TopComb.GCW.ObstructionLie.DiscreteTheorems
public import TopComb.TransformationGroups.RepresentationObstruction.SkeletonHomotopy

/-!
# Extension of maps over complexes with vanishing relative homology

Let `(C, D)` be a relative `G`-complex of a discrete group `G` which acts freely on `C - D`, and let
`T` be a simply connected `G`-space.

* `TopComb.RelGCWComplex.subsingleton_cellularCohomology`: if `H_*(C, D; ℤ) = 0`, then the
  equivariant cellular cohomology of `(C, D)` vanishes for every coefficient module.
* `TopComb.RelGCWComplex.exists_extension`: in this case every equivariant map `D → T` extends to an
  equivariant map `C → T`.
* `TopComb.RelGCWComplex.exists_homotopy_extension`: moreover every equivariant homotopy on `D`
  between the restrictions of two maps `C → T` extends to `C`.

The obstructions are in the groups `H^{n+1}(C, D; π_n(T))` (T. tom Dieck, *Transformation Groups*,
II.3).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval CategoryTheory Limits ZeroObject

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)

/-- **Vanishing of the equivariant cohomology**: if `G` acts freely on `C - D` and
`H_*(C, D; ℤ) = 0`, then `𝔥ⁿ_G(C, D; M) = 0` for every `ℤ[G]`-module `M`. -/
theorem subsingleton_cellularCohomology
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (hK : ∀ n, IsZero ((TopPair.ofInclusion (X := TopCat.of X) K.base_subset).singularHomology
      (ModuleCat.of ℤ ℤ) n)) (M : Rep ℤ G) (n : ℕ) :
    Subsingleton (K.cellularCohomology ℤ M n) := by
  let := K.toRelCWComplex
  have h1 : ∀ n, IsZero ((TauCeti.cellularChainComplex C (ModuleCat.of ℤ ℤ)).homology n) :=
    fun n => ((TauCeti.complexBasePair_eq_ofInclusion C).symm ▸ hK n :
      IsZero ((TauCeti.complexBasePair C).singularHomology (ModuleCat.of ℤ ℤ) n)).of_iso
        (TauCeti.cellularSingularHomologyIso C (ModuleCat.of ℤ ℤ) n)
  have h2 : ∀ n, IsZero ((((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _).obj
      (K.cellularChains ℤ)).homology n) := fun n =>
    (h1 n).of_iso (HomologicalComplex.homologyMapIso (K.cellularChainsForgetIso ℤ) n)
  let φ : K.cellularChains ℤ ⟶ (0 : ChainComplex (Rep ℤ G) ℕ) := 0
  have hφ : QuasiIso φ := quasiIso_of_forget φ ((quasiIso_iff _).2 fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
      have h3 : IsZero ((((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _).obj
          (0 : ChainComplex (Rep ℤ G) ℕ)).homology n) :=
        (HomologicalComplex.homologyFunctor _ _ n).map_isZero
          (Functor.map_isZero _ (isZero_zero _))
      exact ⟨h3.iso (h2 n) |>.hom, (h2 n).eq_of_src _ _, h3.eq_of_src _ _⟩))
  have hX : ∀ n, IsZero ((0 : ChainComplex (Rep ℤ G) ℕ).X n) := fun n =>
    (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
  have e := repHomComplexIso φ hφ (fun n => Projective.of_iso
    (K.cellularChainsIsoFree ℤ n (K.isotropy_eq_bot_of_free hfree n)) inferInstance)
    (fun n => Projective.of_iso ((hX n).iso (isZero_zero _)).symm inferInstance) M n
  have h4 : IsZero ((repHomComplex (0 : ChainComplex (Rep ℤ G) ℕ) M).X n) := by
    have : Subsingleton ((repHomComplex (0 : ChainComplex (Rep ℤ G) ℕ) M).X n) :=
      ⟨fun f g => (hX n).eq_of_src (Y := M) f g⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero
    ((ShortComplex.isZero_homology_of_isZero_X₂ _ h4).of_iso e.symm)

/-! ### Extension of maps -/

section Extension

variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- **Extension of maps**: let `G` act freely on `C - D`, let the equivariant cohomology of `(C, D)`
vanish for all coefficients, and let `Y` be a simply connected `G`-space. Then every equivariant map
`D → Y` extends to `C`. -/
theorem exists_extension (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (hK : ∀ (M : Rep ℤ G) n, Subsingleton (K.cellularCohomology ℤ M n)) (κ : X → Y)
    (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧
      ∀ a ∈ D, L a = κ a := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let P : ℕ → Type := fun d => {a : SkeletonGMap K (Y := Y) (d + 2) //
    ∀ p : K.skeletonLT (d + 2 + 1), p.1 ∈ D → a.toFun p = κ p.1}
  have hm : ∀ {d e : ℕ}, d ≤ e → ∀ {x}, x ∈ K.skeletonLT (d + 2) → x ∈ K.skeletonLT (e + 2 + 1) :=
    fun h _ hx => K.skeletonLT_mono (by omega) hx
  have h0 : Nonempty (P 0) := by
    obtain ⟨L, hL, hLG, hLκ⟩ := K.exists_extend_skeletonLT_of_free hfree (m := 2)
      (Y := Y) (fun k hk z => by
        interval_cases k
        · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := z)).subsingleton
        · have : Subsingleton (FundamentalGroup Y z) := inferInstance
          exact (HomotopyGroup.pi1EquivFundamentalGroup (x := z)).subsingleton) κ hκ hκG
    exact ⟨⟨⟨⟨fun p => L p, continuousOn_iff_continuous_domRestrict.1 hL⟩,
      fun g p => hLG g p.1 p.2⟩, fun p hp => hLκ _ hp⟩⟩
  have hstep : ∀ d (a : P d), ∃ b : P (d + 1), ∀ x (hx : x ∈ K.skeletonLT (d + 2)),
      b.1.toFun ⟨x, hm d.le_succ hx⟩ = a.1.toFun ⟨x, hm le_rfl hx⟩ := fun d a => by
    obtain ⟨b, hb⟩ := (K.simpleObstructionClass_eq_zero_iff_restrictSucc
      (isNSimple_of_simplyConnected (Y := Y) (d + 2)) y₀ (K.isotropy_eq_bot_of_free hfree _)
      (K.isotropy_eq_bot_of_free hfree _) a.1).1 (Subsingleton.elim (h := hK _ _) _ _)
    refine ⟨⟨b, fun p hp => ?_⟩, fun x hx => (hb x hx).symm⟩
    have hp' := K.base_subset_skeletonLT (d + 2) hp
    exact (hb p.1 hp').symm.trans (a.2 ⟨p.1, hm le_rfl hp'⟩ hp)
  choose next hnext using hstep
  let a : ∀ d, P d := fun d => Nat.rec h0.some (fun d x => next d x) d
  have ha : ∀ d e (h : d ≤ e) x (hx : x ∈ K.skeletonLT (d + 2)),
      (a e).1.toFun ⟨x, hm h hx⟩ = (a d).1.toFun ⟨x, hm le_rfl hx⟩ := fun d e h x hx => by
    induction e, h using Nat.le_induction with
    | base => rfl
    | succ e he ih => exact (hnext e (a e) x (K.skeletonLT_mono (by omega) hx)).trans ih
  let L : X → Y := fun x => if h : ∃ d, x ∈ K.skeletonLT (d + 2) then
    (a (Nat.find h)).1.toFun ⟨x, hm le_rfl (Nat.find_spec h)⟩ else y₀
  have hL : ∀ d x (hx : x ∈ K.skeletonLT (d + 2)), L x = (a d).1.toFun ⟨x, hm le_rfl hx⟩ :=
    fun d x hx => by
      have h : ∃ d, x ∈ K.skeletonLT (d + 2) := ⟨d, hx⟩
      exact (dite_eq_left h).trans (ha _ _ (Nat.find_min' h hx) x (Nat.find_spec h)).symm
  refine ⟨L, K.continuousOn_of_skeletonLT fun n => ?_, fun g x hx => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.mono (s := K.skeletonLT (n + 2)) ?_ (K.skeletonLT_mono (by omega))
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : domRestrict (K.skeletonLT (n + 2)) L =
        fun p => (a n).1.toFun ⟨p.1, hm le_rfl p.2⟩ := funext fun p => hL n p.1 p.2
    rw [this]
    fun_prop
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset hx)
    have hx' : x ∈ K.skeletonLT (n + 2) := K.skeletonLT_mono (by omega) hn
    rw [hL n x hx', hL n _ (K.smul_mem_skeletonLT g hx')]
    exact (a n).1.map_smul g ⟨x, _⟩
  · rw [hL 0 x (K.base_subset_skeletonLT _ hx)]
    exact (a 0).2 _ hx

omit K in
/-- **Extension of homotopies**: let `G` act freely on `X - D`, let the equivariant cohomology of
`(X, D)` vanish for all coefficients, and let `Y` be a simply connected `G`-space. Let `f₀` and `f₁`
be equivariant maps `X → Y`. Every equivariant homotopy between their restrictions to `D` extends to
an equivariant homotopy between `f₀` and `f₁`. -/
theorem exists_homotopy_extension (K : RelGCWComplex.{0, 0} G (univ : Set X) D)
    (hfree : ∀ x ∉ D, MulAction.stabilizer G x = ⊥)
    (hK : ∀ (M : Rep ℤ G) n, Subsingleton (K.cellularCohomology ℤ M n)) (f₀ f₁ : C(X, Y))
    (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (H : C(I × D, Y)) (hH0 : ∀ x : D, H (0, x) = f₀ x) (hH1 : ∀ x : D, H (1, x) = f₁ x)
    (hHG : ∀ (g : G) t (x : D), H (t, ⟨g • x, K.smul_mem_base g x.2⟩) = g • H (t, x)) :
    ∃ F : C(I × X, Y), (∀ x, F (0, x) = f₀ x) ∧ (∀ x, F (1, x) = f₁ x) ∧
      (∀ t (x : D), F (t, x) = H (t, x)) ∧ ∀ (g : G) t x, F (t, g • x) = g • F (t, x) := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let κ : GCyl X → Y := fun p => if p.1 = 0 then f₀ p.2 else if p.1 = 1 then f₁ p.2 else
    if h : p.2 ∈ D then H (p.1, ⟨p.2, h⟩) else y₀
  have hκ0 : ∀ p : GCyl X, p.1 = 0 → κ p = f₀ p.2 := fun p hp => ite_eq_left hp
  have hκ1 : ∀ p : GCyl X, p.1 = 1 → κ p = f₁ p.2 := fun p hp =>
    (ite_eq_right (hp.trans_ne one_ne_zero)).trans (ite_eq_left hp)
  have hκD : ∀ (p : GCyl X) (h : p.2 ∈ D), κ p = H (p.1, ⟨p.2, h⟩) := fun p h => by
    by_cases h0 : p.1 = 0
    · rw [hκ0 p h0, h0, hH0]
    · by_cases h1 : p.1 = 1
      · rw [hκ1 p h1, h1, hH1]
      · exact (ite_eq_right h0).trans ((ite_eq_right h1).trans (dite_eq_left h))
  have hfst : Continuous fun p : GCyl X => p.1 := continuous_fst (X := I) (Y := X)
  have hsnd : Continuous fun p : GCyl X => p.2 := continuous_snd (X := I) (Y := X)
  have hκ : ContinuousOn κ (cylBase (C := univ) (D := D)) := by
    have hc (t : I) : IsClosed {p : GCyl X | p.1 = t} := isClosed_singleton.preimage hfst
    have hD : IsClosed {p : GCyl X | p.2 ∈ D} := K.isClosed_base.preimage hsnd
    refine ContinuousOn.mono (s := ({p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1}) ∪
      {p : GCyl X | p.2 ∈ D}) (ContinuousOn.union_of_isClosed
        (ContinuousOn.union_of_isClosed ?_ ?_ (hc 0) (hc 1)) ?_ ((hc 0).union (hc 1)) hD)
      fun p hp => hp.imp_left fun h => h.1
    · exact (f₀.continuous.comp hsnd).continuousOn.congr fun p hp => hκ0 p hp
    · exact (f₁.continuous.comp hsnd).continuousOn.congr fun p hp => hκ1 p hp
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : domRestrict {p : GCyl X | p.2 ∈ D} κ = fun p => H (p.1.1, ⟨p.1.2, p.2⟩) :=
        funext fun p => hκD p.1 p.2
      rw [this]
      exact H.continuous.comp ((hfst.comp continuous_subtype_val).prodMk
        ((hsnd.comp continuous_subtype_val).subtype_mk _))
  have hκG : ∀ (g : G), ∀ p ∈ cylBase (C := univ) (D := D), κ (g • p) = g • κ p :=
    fun g p hp => by
      rcases hp with ⟨h | h, -⟩ | h
      · exact (hκ0 (g • p) h).trans ((h₀ g p.2).trans (congrArg (g • ·) (hκ0 p h).symm))
      · exact (hκ1 (g • p) h).trans ((h₁ g p.2).trans (congrArg (g • ·) (hκ1 p h).symm))
      · exact (hκD (g • p) (K.smul_mem_base g h)).trans
          ((hHG g p.1 ⟨p.2, h⟩).trans (congrArg (g • ·) (hκD p h).symm))
  have hfree' : ∀ p ∈ {p : GCyl X | p.2 ∈ (univ : Set X)}, p ∉ cylBase (C := univ) (D := D) →
      MulAction.stabilizer G p = ⊥ := fun p _ hp => by
    rw [GCyl.stabilizer_eq]
    exact hfree _ fun h => hp (.inr h)
  have : T2Space (GCyl X) := inferInstanceAs (T2Space (I × X))
  obtain ⟨L, hL, hLG, hLκ⟩ := K.cylinder.exists_extension hfree' (fun M n => by
    cases n with
    | zero =>
      have h := K.isZero_cylinder_cellularCochains_zero ℤ M
      exact ModuleCat.subsingleton_of_isZero
        (ShortComplex.isZero_homology_of_isZero_X₂ _ h)
    | succ n =>
      exact (K.cellularCohomologySuspensionIso ℤ M n).toLinearEquiv.toEquiv.subsingleton_congr.1
        (hK M n)) κ hκ hκG
  have hL' : Continuous L := continuousOn_univ.1 (hL.mono fun _ _ => mem_univ _)
  refine ⟨⟨fun p => L p, hL'⟩, fun x => ?_, fun x => ?_, fun t x => ?_, fun g t x => ?_⟩
  · exact (hLκ _ (.inl ⟨.inl rfl, mem_univ _⟩)).trans (hκ0 _ rfl)
  · exact (hLκ _ (.inl ⟨.inr rfl, mem_univ _⟩)).trans (hκ1 _ rfl)
  · exact (hLκ _ (.inr x.2)).trans (hκD (t, x.1) x.2)
  · exact hLG g (t, x) (mem_univ _)

end Extension

end TopComb.RelGCWComplex
