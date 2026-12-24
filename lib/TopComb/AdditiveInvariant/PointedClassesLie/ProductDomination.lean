module

public import TopComb.AdditiveInvariant.PointedClassesLie.RetractSums
public import TopComb.AdditiveInvariant.PointedClassesLie.Telescope

/-!
# Products of finite-dimensional complexes

Let `G` be a compact Lie group, and let `X` and `Y` be finite-dimensional `G`-complexes with
finitely many orbit types. The product `G/H × G/K` of two orbits has no given cell structure, so
`X × Y` with the diagonal action has no given one either. This file shows that the product in the
category of delta-generated spaces has the `G`-homotopy type of a finite-dimensional `G`-complex
with finitely many orbit types.

* `RelGCWComplex.exists_diskAttachment`: a skeleton is obtained from the preceding one by attaching
  `T × Dⁿ`, where `T` is a disjoint union of orbits of finitely many types;
* `DiskAttachment.deltaProd`: the product of an attachment with a `G`-space;
* `IsBoundedGComplex.exists_gHomotopyEquivalent_deltaProd`: the theorem on products.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

/-! ### Skeleta -/

/-- The skeleton of a relative `G`-complex, as an invariant subset. -/
def RelGCWComplex.skeletonSub {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] {C D : Set X} (K : RelGCWComplex G C D) (n : ℕ) : SubMulAction G X :=
  ⟨K.skeletonLT n, fun g _ hx ↦ K.smul_mem_skeletonLT g hx⟩

variable {G : Type} [Group G] [TopologicalSpace G]

section Skeleta

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}

/-- **Skeleta as attachments.** Let `G` be a compact Lie group. The `n`-th skeleton of a relative
`G`-complex with finitely many orbit types is obtained from the preceding one by attaching
`T × Dⁿ`, where `T` is a disjoint union of copies of finitely many orbits. -/
theorem RelGCWComplex.exists_diskAttachment [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : RelGCWComplex G C D)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) (n : ℕ) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T), IsRetractSum G T ∧
      Nonempty (DiskAttachment G (K.skeletonSub n) T (K.skeletonSub (n + 1)) n) := by
  let c := K.cells n
  obtain ⟨T, _, _, hT, k, s, hk, hs, hss⟩ := c.exists_retractSum hG (hfin.subset (by
    rintro _ ⟨j, rfl⟩
    exact ⟨K.charMap n j (CubeDisk.center n), congrArg OrbitType.mk
      (K.stabilizer_charMap_center n j)⟩))
  have hk1 (p : T × FixedDisk G n) : k.1 p ∈ K.skeletonLT (n + 1) := by
    obtain ⟨j, g, hg⟩ := hs p.1
    have h := c.smul_charMap_mem j g p.2
    exact ((congrArg (fun t ↦ k.1 (t, p.2)) hg).symm.trans (hk j g p.2)) ▸ h
  have hk2 (t : T) (x : FixedDisk.sphere G n) : k.1 (t, x.1) ∈ K.skeletonLT n := by
    obtain ⟨j, g, rfl⟩ := hs t
    exact (hk j g x.1) ▸ c.smul_mem_base g _ (c.charMap_mem_base j x.1 x.2)
  refine ⟨T, _, _, hT, ⟨{
    incl := ⟨⟨fun x ↦ ⟨x.1, K.skeletonLT_subset_succ n x.2⟩, by fun_prop⟩, fun _ _ ↦ rfl⟩
    char := ⟨⟨fun p ↦ ⟨k.1 p, hk1 p⟩, by fun_prop⟩, fun g p ↦ Subtype.ext (k.2 g p)⟩
    attach := ⟨⟨fun p ↦ ⟨k.1 (p.1, p.2.1), hk2 p.1 p.2⟩, by fun_prop⟩,
      fun g p ↦ Subtype.ext (k.2 g (p.1, p.2.1))⟩
    isQuotientMap := ?_
    char_boundary := fun _ _ ↦ rfl
    incl_injective := fun x y h ↦ Subtype.ext (congrArg (fun z ↦ (z.1 : X)) h)
    char_injective := ?_
    char_ne_incl := ?_ }⟩⟩
  · let q : K.skeletonLT n ⊕ (Σ _ : c.ι, G × CubeDisk n) → K.skeletonSub n ⊕ (T × FixedDisk G n) :=
      Sum.map id fun p ↦ (s p.1 p.2.1, p.2.2)
    have hq : Continuous q := by
      refine continuous_id.sumMap (continuous_sigma fun j ↦ ?_)
      exact ((s j).continuous.comp continuous_fst).prodMk continuous_snd
    refine IsQuotientMap.of_comp hq (by fun_prop) ?_
    have h := c.isQuotientMap_total (K.isClosed_skeletonLT n)
    have he : c.total = Sum.elim (fun x ↦ ⟨x.1, K.skeletonLT_subset_succ n x.2⟩)
        (fun p ↦ ⟨k.1 p, hk1 p⟩) ∘ q := by
      funext x
      rcases x with x | ⟨j, g, x⟩
      · rfl
      · exact Subtype.ext (hk j g x).symm
    rw [he] at h
    exact h
  · rintro ⟨t, x⟩ ⟨t', x'⟩ hx h
    obtain ⟨j, g, rfl⟩ := hs t
    obtain ⟨j', g', rfl⟩ := hs t'
    have h1 : g • c.charMap j x = g' • c.charMap j' x' :=
      (hk j g x).symm.trans ((Subtype.ext_iff.1 h).trans (hk j' g' x'))
    have hx' : x'.radius < 1 := by
      refine x'.radius_lt_one_or.resolve_right fun h2 ↦ c.charMap_notMem_base j x hx ?_
      rw [← c.smul_mem_base_iff (g := g), h1, c.smul_mem_base_iff]
      exact c.charMap_mem_base j' x' h2
    obtain ⟨rfl, rfl, h2⟩ := c.injective hx hx' h1
    exact Prod.ext (hss j g g' h2) rfl
  · rintro ⟨t, x⟩ a hx h
    obtain ⟨j, g, rfl⟩ := hs t
    have h1 : g • c.charMap j x = a.1 := (hk j g x).symm.trans (Subtype.ext_iff.1 h)
    exact c.charMap_notMem_base j x hx ((c.smul_mem_base_iff (g := g)).1 (h1 ▸ a.2))

end Skeleta

/-! ### Products with a fixed space -/

section Products

variable {A W B Z : Type} [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace Z] [MulAction G A] [MulAction G W] [MulAction G B] [MulAction G Z] {n : ℕ}

/-- A function on `(P ⊕ Q) × R` is continuous if its restrictions to `P × R` and `Q × R` are. -/
theorem continuous_of_sum_prod {P Q R S : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace S] {F : (P ⊕ Q) × R → S}
    (h₁ : Continuous fun p : P × R ↦ F (.inl p.1, p.2))
    (h₂ : Continuous fun p : Q × R ↦ F (.inr p.1, p.2)) : Continuous F :=
  (Homeomorph.sumProdDistrib.symm.comp_continuous_iff').1 (h₁.sumElim h₂ |>.congr fun p ↦ by
    rcases p with p | p <;> rfl)

instance : DeltaGeneratedSpace (FixedDisk G n) :=
  TauCeti.instDeltaGeneratedSpaceClosedBall (0 : Fin n → ℝ) 1

instance : LocallyCompactSpace (FixedDisk G n) :=
  inferInstanceAs (LocallyCompactSpace (CubeDisk n))

/-- **The product of an attachment with a `G`-space**, in the category of delta-generated spaces. -/
def DiskAttachment.deltaProd [DeltaGeneratedSpace A] [DeltaGeneratedSpace W]
    [DeltaGeneratedSpace (FixedDisk.sphere G n)] [LocallyCompactSpace (FixedDisk.sphere G n)]
    (D : DiskAttachment G A W B n) (Z : Type) [TopologicalSpace Z] [MulAction G Z] :
    DiskAttachment G (DeltaProd A Z) (DeltaProd W Z) (DeltaProd B Z) n where
  incl := ⟨⟨fun p ↦ (D.incl.1 p.1, p.2), DeltaProd.continuous_mk
    (D.incl.1.continuous.comp DeltaProd.continuous_fst) DeltaProd.continuous_snd⟩,
    fun g p ↦ Prod.ext (D.incl.2 g p.1) rfl⟩
  char := ⟨⟨fun p ↦ (D.char.1 (p.1.1, p.2), p.1.2), DeltaProd.continuous_mk
    (D.char.1.continuous.comp ((DeltaProd.continuous_fst.comp continuous_fst).prodMk
      continuous_snd)) (DeltaProd.continuous_snd.comp continuous_fst)⟩,
    fun g p ↦ Prod.ext (D.char.2 g (p.1.1, p.2)) rfl⟩
  attach := ⟨⟨fun p ↦ (D.attach.1 (p.1.1, p.2), p.1.2), DeltaProd.continuous_mk
    (D.attach.1.continuous.comp ((DeltaProd.continuous_fst.comp continuous_fst).prodMk
      continuous_snd)) (DeltaProd.continuous_snd.comp continuous_fst)⟩,
    fun g p ↦ Prod.ext (D.attach.2 g (p.1.1, p.2)) rfl⟩
  isQuotientMap := by
    have hi : Continuous fun p : DeltaProd A Z ↦ (show DeltaProd B Z from (D.incl.1 p.1, p.2)) :=
      DeltaProd.continuous_mk (D.incl.1.continuous.comp DeltaProd.continuous_fst)
        DeltaProd.continuous_snd
    have hc : Continuous fun p : DeltaProd W Z × FixedDisk G n ↦
        (show DeltaProd B Z from (D.char.1 (p.1.1, p.2), p.1.2)) :=
      DeltaProd.continuous_mk (D.char.1.continuous.comp ((DeltaProd.continuous_fst.comp
        continuous_fst).prodMk continuous_snd)) (DeltaProd.continuous_snd.comp continuous_fst)
    refine ⟨⟨le_antisymm ?_ (continuous_iff_coinduced_le.1 (hi.sumElim hc))⟩, ?_⟩
    · -- the identity to the quotient topology is continuous
      let q : DeltaProd A Z ⊕ (DeltaProd W Z × FixedDisk G n) → DeltaProd B Z :=
        Sum.elim (fun p ↦ (D.incl.1 p.1, p.2)) fun p ↦ (D.char.1 (p.1.1, p.2), p.1.2)
      let Q : TopologicalSpace (DeltaProd B Z) := .coinduced q inferInstance
      have hq : @Continuous _ _ _ Q q := continuous_coinduced_rng
      refine continuous_id_iff_le.1 ?_
      refine @DeltaProd.continuous_of B Z (DeltaProd B Z) _ _ Q id fun m y ↦ ?_
      refine @IsQuotientMap.continuous_lift_prod_left _ _ _ _ _ _ _ Q _ _ D.isQuotientMap _ ?_
      refine @continuous_of_sum_prod _ _ _ (DeltaProd B Z) _ _ _ Q _ ?_ ?_
      · exact hq.comp (continuous_inl.comp (DeltaProd.continuous_mk continuous_fst
          (y.continuous.comp continuous_snd)))
      · have h : Continuous fun p : (W × FixedDisk G n) × (Fin m → ℝ) ↦
            ((show DeltaProd W Z from (p.1.1, y p.2)), p.1.2) :=
          (DeltaProd.continuous_mk (continuous_fst.comp continuous_fst)
            (y.continuous.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst)
        exact hq.comp (continuous_inr.comp h)
    · rintro ⟨b, z⟩
      obtain ⟨a | p, rfl⟩ := D.isQuotientMap.surjective b
      · exact ⟨.inl (a, z), rfl⟩
      · exact ⟨.inr ((p.1, z), p.2), rfl⟩
  char_boundary w x := Prod.ext (D.char_boundary w.1 x) rfl
  incl_injective p q h := by
    obtain ⟨a, z⟩ := p
    obtain ⟨a', z'⟩ := q
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (show (D.incl.1 a, z) = (D.incl.1 a', z') from h)
    exact congrArg (fun a ↦ (a, z)) (D.incl_injective h1)
  char_injective p p' hp h := by
    obtain ⟨⟨w, z⟩, x⟩ := p
    obtain ⟨⟨w', z'⟩, x'⟩ := p'
    have h' : (D.char.1 (w, x), z) = (D.char.1 (w', x'), z') := h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (D.char_injective (w, x) (w', x') hp h1)
    rfl
  char_ne_incl p a hp h := D.char_ne_incl (p.1.1, p.2) a.1 hp (congrArg Prod.fst h)

end Products

/-! ### The theorem on products -/

/-- The empty `G`-space is dominated by the empty complex. -/
theorem isBoundedlyDominated_of_isEmpty [IsTopologicalGroup G] (X : Type) [TopologicalSpace X]
    [MulAction G X] [IsEmpty X] : IsBoundedlyDominated G X := by
  let E := (FiniteGComplex.emptyComplex G).space
  have h : IsBoundedGComplex G E :=
    ⟨⟨continuous_of_const fun p ↦ isEmptyElim p.2⟩, ⟨(FiniteGComplex.emptyComplex G).complex, 0,
      eq_univ_of_forall isEmptyElim⟩, by rw [range_eq_empty]; exact finite_empty⟩
  refine .of_dominated (GHomotopyEquivalent.of_homeomorph
    { toEquiv := Equiv.equivOfIsEmpty X E
      continuous_toFun := continuous_of_const fun x ↦ isEmptyElim x
      continuous_invFun := continuous_of_const fun x ↦ isEmptyElim x }
    fun _ x ↦ isEmptyElim x).gDominated h.isBoundedlyDominated

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z] [CompactSpace G]

/-- If the products of `Z` with the disjoint unions of copies of finitely many compact `G`-ENRs are
dominated by finite-dimensional `G`-complexes with finitely many orbit types, then so are the
products of `Z` with all such complexes. -/
theorem IsBoundedGComplex.isBoundedlyDominated_deltaProd_of_retractSum
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsBoundedGComplex G X)
    (hZ : ∀ (T : Type) [TopologicalSpace T] [MulAction G T], IsRetractSum G T →
      IsBoundedlyDominated G (DeltaProd T Z)) : IsBoundedlyDominated G (DeltaProd X Z) := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  obtain ⟨K, N, hN⟩ := hX.exists_complex
  have key (n : ℕ) : IsBoundedlyDominated G (DeltaProd (K.skeletonSub n) Z) := by
    induction n with
    | zero =>
      have : IsEmpty (DeltaProd (K.skeletonSub 0) Z) :=
        ⟨fun p ↦ (K.skeletonLT_zero.subset p.1.2 : p.1.1 ∈ (∅ : Set X))⟩
      exact isBoundedlyDominated_of_isEmpty _
    | succ n ih =>
      obtain ⟨T, _, _, hT, ⟨D⟩⟩ := K.exists_diskAttachment hG hX.finite_orbitTypeOf n
      have := hT.deltaGeneratedSpace
      have : DeltaGeneratedSpace (K.skeletonSub n) := K.deltaGeneratedSpace_skeletonLT hG n
      have hS := FixedDisk.isGENR_sphere hG n
      have : DeltaGeneratedSpace (FixedDisk.sphere G n) := hS.isENR.deltaGeneratedSpace
      have hc : CompactSpace (FixedDisk.sphere G n) := isCompact_iff_compactSpace.1
        (isClosed_eq FixedDisk.continuous_radius continuous_const).isCompact
      have := hS.isENR.locallyCompactSpace
      refine (D.deltaProd Z).isBoundedlyDominated ih (hZ T hT) (.of_dominated ?_
        (hZ (T × FixedDisk.sphere G n) (hT.prod hG hS.isRetractSum)))
      let e : DeltaProd T Z × FixedDisk.sphere G n ≃ₜ DeltaProd (T × FixedDisk.sphere G n) Z :=
        { toFun := fun p ↦ (show DeltaProd (T × FixedDisk.sphere G n) Z from
            ((p.1.1, p.2), p.1.2))
          invFun := fun p ↦ ((show DeltaProd T Z from (p.1.1, p.2)), p.1.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := DeltaProd.continuous_mk ((DeltaProd.continuous_fst.comp
            continuous_fst).prodMk continuous_snd) (DeltaProd.continuous_snd.comp continuous_fst)
          continuous_invFun := (DeltaProd.continuous_mk (continuous_fst.comp
            DeltaProd.continuous_fst) DeltaProd.continuous_snd).prodMk
              (continuous_snd.comp DeltaProd.continuous_fst) }
      exact (GHomotopyEquivalent.of_homeomorph e fun _ _ ↦ rfl).gDominated
  let e : DeltaProd X Z ≃ₜ DeltaProd (K.skeletonSub N) Z :=
    { toFun := fun p ↦ (show DeltaProd (K.skeletonSub N) Z from
        (⟨p.1, hN.symm.subset (mem_univ p.1)⟩, p.2))
      invFun := fun p ↦ (show DeltaProd X Z from (p.1.1, p.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := DeltaProd.continuous_mk
        (DeltaProd.continuous_fst.subtype_mk _) DeltaProd.continuous_snd
      continuous_invFun := DeltaProd.continuous_mk (continuous_subtype_val.comp
        DeltaProd.continuous_fst) DeltaProd.continuous_snd }
  exact .of_dominated (GHomotopyEquivalent.of_homeomorph e fun _ _ ↦ rfl).gDominated (key N)

omit [TopologicalSpace G] [CompactSpace G] in
/-- The two orders of the factors give `G`-homeomorphic products. -/
theorem gHomotopyEquivalent_deltaProd_swap :
    GHomotopyEquivalent G (DeltaProd X Y) (DeltaProd Y X) :=
  .of_homeomorph
    { toFun := fun p : DeltaProd X Y ↦ (show DeltaProd Y X from (p.2, p.1))
      invFun := fun p : DeltaProd Y X ↦ (show DeltaProd X Y from (p.2, p.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := DeltaProd.continuous_swap
      continuous_invFun := DeltaProd.continuous_swap } fun _ _ ↦ rfl

/-- **Products of complexes.** Let `G` be a compact Lie group. The product, in the category of
delta-generated spaces, of two finite-dimensional `G`-complexes with finitely many orbit types is
dominated by such a complex. -/
theorem IsBoundedGComplex.isBoundedlyDominated_deltaProd
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsBoundedGComplex G X)
    (hY : IsBoundedGComplex G Y) : IsBoundedlyDominated G (DeltaProd X Y) := by
  refine hX.isBoundedlyDominated_deltaProd_of_retractSum hG fun T _ _ hT ↦ ?_
  refine .of_dominated gHomotopyEquivalent_deltaProd_swap.gDominated
    (hY.isBoundedlyDominated_deltaProd_of_retractSum hG fun T' _ _ hT' ↦ ?_)
  have := hT.deltaGeneratedSpace
  have := hT.locallyCompactSpace
  have := hT'.deltaGeneratedSpace
  exact .of_dominated (GHomotopyEquivalent.of_homeomorph DeltaProd.homeomorphProd
    fun _ _ ↦ rfl).gDominated ((hT'.prod hG hT).isBoundedlyDominated hG)

/-- **Products of complexes have the homotopy type of complexes.** Let `G` be a compact Lie group.
The product, in the category of delta-generated spaces, of two finite-dimensional `G`-complexes
with finitely many orbit types is `G`-homotopy equivalent to such a complex. -/
theorem IsBoundedGComplex.exists_gHomotopyEquivalent_deltaProd
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsBoundedGComplex G X)
    (hY : IsBoundedGComplex G Y) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E), IsBoundedGComplex G E ∧
      GHomotopyEquivalent G (DeltaProd X Y) E := by
  have := hG.isTopologicalGroup
  exact (hX.isBoundedlyDominated_deltaProd hG hY).exists_gHomotopyEquivalent

end TopComb
