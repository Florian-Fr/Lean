module

public import TopComb.EquivariantHomotopy.HomotopyRepLie.ComplexApproximation
public import TopComb.EquivariantHomotopy.SuspensionLie.StrataLifts
public import TopComb.GCW.WhiteheadSets

/-!
# Homotopy types of `G`-complexes and equivariant neighbourhood retracts

Let `G` be a compact Lie group.

* `HasComplexType G X`: the `G`-space `X` has the `G`-homotopy type of a `G`-complex.
* `HasComplexType.of_domination`: a `G`-space which is dominated by a `G`-complex has the
  `G`-homotopy type of a `G`-complex.
* `exists_lift_of_exhaustion`: let the `G`-space `N` be the union of compact `G`-ENRs `C_n`, each
  contained in the interior of the next one, and let `f : Y → Z` be a `G`-map such that all `f^H`,
  `H` closed, have the disk lifting property. Then every `G`-map `N → Z` lifts to `Y` up to
  `G`-homotopy.
* `IsGENR.hasComplexType_of_compactSpace`: compact `G`-ENRs have the `G`-homotopy type of
  `G`-complexes.

The complexes are not finite in general, and there is no bound for their dimension.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction unitInterval

namespace TopComb

universe u v

/-! ### Spaces of the homotopy type of a complex -/

/-- The `G`-space `X` has the `G`-homotopy type of a `G`-complex. -/
def HasComplexType (G : Type u) [Group G] [TopologicalSpace G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
    (_ : GCWComplex G (univ : Set E)), GHomotopyEquivalent G X E

section ComplexType

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y : Type u} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

theorem HasComplexType.congr (hX : HasComplexType G X) (h : GHomotopyEquivalent G X Y) :
    HasComplexType G Y := by
  obtain ⟨E, _, _, hE, K, hK⟩ := hX
  exact ⟨E, _, _, hE, K, h.symm.trans hK⟩

/-- Maps whose restrictions to the fixed sets of closed subgroups have the disk lifting property are
`ν`-equivalences for every `ν`. -/
theorem isNuEquivalence_of_hasDiskLifting {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] (f : GMap G Y Z)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ q, HasDiskLifting (fixedSetMap f.1 f.2 H) q) :
    IsNuEquivalence f.1 f.2 fun _ ↦ ⊤ :=
  fun H hH _ _ ↦ isNConnected_iff_hasDiskLifting.2 fun q _ ↦ hf H hH q

/-- A map `f : E → X` of a `G`-complex to `X` such that all `f^H` are weak equivalences is a
`G`-homotopy equivalence if it has a right inverse up to `G`-homotopy. -/
theorem gHomotopyEquivalent_of_section [IsTopologicalGroup G] [ContinuousSMul G X]
    {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (K : GCWComplex G (univ : Set E)) (f : GMap G E X)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ q, HasDiskLifting (fixedSetMap f.1 f.2 H) q)
    (s : GMap G X E) (hs : IsGHomotopic G (f.1.comp s.1) (ContinuousMap.id X)) :
    GHomotopyEquivalent G X E := by
  refine ⟨s, f, hs, ?_⟩
  have h := (K.bijective_mapRight (ν := fun _ ↦ ⊤) (fun n _ _ _ ↦ ENat.natCast_lt_top n) f
    (isNuEquivalence_of_hasDiskLifting f hf)).1
  refine Quotient.exact (h (a₁ := Quotient.mk _ (s.comp f)) (a₂ := Quotient.mk _ GMap.id)
    (Quotient.sound ?_))
  exact hs.comp_right f

/-- **Dominated spaces.** Let `G` be a locally compact group. A `G`-space `X` which is dominated by
a `G`-complex `E`, that is, `r i` is `G`-homotopic to the identity for `G`-maps `i : X → E` and
`r : E → X`, has the `G`-homotopy type of a `G`-complex. -/
theorem HasComplexType.of_domination [IsTopologicalGroup G] [LocallyCompactSpace G]
    [ContinuousSMul G X] {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (K : GCWComplex G (univ : Set E)) (i : GMap G X E) (r : GMap G E X)
    (h : IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id X)) : HasComplexType G X := by
  obtain ⟨Γ, _, _, hΓ, KΓ, f, hf⟩ := exists_complexApproximation G X
  obtain ⟨q, hq⟩ := K.surjective_mapRight (ν := fun _ ↦ ⊤) (fun n _ _ _ ↦ le_top) f
    (isNuEquivalence_of_hasDiskLifting f hf) (Quotient.mk _ r)
  induction q using Quotient.inductionOn with | h L =>
  have hL : IsGHomotopic G (f.1.comp L.1) r.1 := Quotient.exact hq
  exact ⟨Γ, _, _, hΓ, KΓ, gHomotopyEquivalent_of_section KΓ f hf (L.comp i)
    ((hL.comp_right i).trans h)⟩

end ComplexType

/-! ### Lifts over exhausted spaces -/

section Exhaustion

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  {N : Type v} [TopologicalSpace N] [T2Space N] [MulAction G N] [ContinuousSMul G N]

/-- A lift of the `G`-map `b : N → Z` along `f : Y → Z` up to a `G`-homotopy, defined over the
subset `C` of `N`. -/
structure PartialHomotopyLift (f : GMap G Y Z) (b : GMap G N Z) (C : Set N) where
  /-- The homotopy. -/
  homotopy : I × N → Z
  /-- The lift. -/
  lift : N → Y
  continuousOn_homotopy : ContinuousOn homotopy (univ ×ˢ C)
  continuousOn_lift : ContinuousOn lift C
  homotopy_smul : ∀ (g : G) t, ∀ x ∈ C, homotopy (t, g • x) = g • homotopy (t, x)
  lift_smul : ∀ (g : G), ∀ x ∈ C, lift (g • x) = g • lift x
  homotopy_zero : ∀ x ∈ C, homotopy (0, x) = b.1 x
  homotopy_one : ∀ x ∈ C, homotopy (1, x) = f.1 (lift x)

omit [T2Space N] [ContinuousSMul G N] in
/-- **Extension of lifts.** Let `A ⊆ B` be closed invariant subsets of `N` which are compact
`G`-ENRs, and let the maps `f^H` have the disk lifting property for all closed `H`. Then a lift up
to homotopy over `A` extends to `B`. -/
theorem PartialHomotopyLift.exists_extension (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {f : GMap G Y Z}
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ q, HasDiskLifting (fixedSetMap f.1 f.2 H) q)
    {b : GMap G N Z} {A B : SubMulAction G N} (hAB : A ≤ B) (hAc : IsClosed (A : Set N))
    (hBc : IsCompact (B : Set N)) (hA : IsGENR G A) (hB : IsGENR G B)
    (s : PartialHomotopyLift f b (A : Set N)) :
    ∃ s' : PartialHomotopyLift f b (B : Set N), (∀ t, ∀ x ∈ A, s'.homotopy (t, x) =
      s.homotopy (t, x)) ∧ ∀ x ∈ A, s'.lift x = s.lift x := by
  classical
  have := hG.isTopologicalGroup
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  have := hB.continuousSMul
  have := hB.isENR.metrizableSpace
  let A' : SubMulAction G B :=
    { carrier := {x | (x : N) ∈ A}
      smul_mem' := fun g x hx ↦ A.smul_mem g hx }
  have hA' : IsClosed (A' : Set B) := hAc.preimage continuous_subtype_val
  let e : A ≃ₜ A' :=
    { toFun := fun x ↦ ⟨⟨x, hAB x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hAG : IsGENR G A' := hA.of_homeomorph e fun _ _ ↦ rfl
  -- the lifting problem on `B`
  let h : I × B → Z := fun p ↦ if (p.2 : N) ∈ A then s.homotopy (p.1, p.2) else b.1 p.2
  have hA1 (t : I) (x : B) (hx : (x : N) ∈ A) : h (t, x) = s.homotopy (t, x) := ite_eq_left hx
  have h0 (x : B) : h (0, x) = b.1 x := by
    by_cases hx : (x : N) ∈ A
    · exact (hA1 0 x hx).trans (s.homotopy_zero x hx)
    · exact ite_eq_right hx
  have hcts : ContinuousOn h ({0} ×ˢ univ ∪ univ ×ˢ (A' : Set B)) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod isClosed_univ)
      (isClosed_univ.prod hA')
    · refine ContinuousOn.congr (f := fun p : I × B ↦ b.1 p.2) (by fun_prop) ?_
      rintro ⟨t, x⟩ ⟨ht, -⟩
      obtain rfl : t = 0 := ht
      exact h0 x
    · refine ContinuousOn.congr (f := fun p : I × B ↦ s.homotopy (p.1, p.2))
        (s.continuousOn_homotopy.comp (by fun_prop) fun p hp ↦ ⟨trivial, hp.2⟩) ?_
      rintro ⟨t, x⟩ ⟨-, hx⟩
      exact hA1 t x hx
  have hZ := hB.isENR_orbitSpace hG
  have := hZ.metrizableSpace
  obtain ⟨n, hn⟩ := hZ.exists_hasCoveringDimLE
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, h7⟩ := hB.hasExtensionLifting hG hA' hAG f.1 f.2
    (fun x _ ↦ ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hn, fun q _ ↦
      hf _ (isClosed_stabilizer_of_continuousSMul x) q⟩) h hcts (by
      rintro g t x (⟨ht, -⟩ | ⟨-, hx⟩)
      · obtain rfl : t = 0 := ht
        rw [h0, h0]
        exact b.2 g x
      · rw [hA1 t x hx, hA1 t (g • x) (A.smul_mem g hx)]
        exact s.homotopy_smul g t x hx) (fun x ↦ s.lift x)
      (s.continuousOn_lift.comp continuous_subtype_val.continuousOn fun x hx ↦ hx)
      (fun g x hx ↦ s.lift_smul g x hx) fun x hx ↦
        ((hA1 1 x hx).trans (s.homotopy_one x hx)).symm
  let y₀ : N → Y := s.lift
  have hHB (t : I) (x : N) (hx : x ∈ B) : (if hx : x ∈ B then H (t, ⟨x, hx⟩) else b.1 x) =
      H (t, ⟨x, hx⟩) := dite_eq_left hx
  have hLB (x : N) (hx : x ∈ B) : (if hx : x ∈ B then L ⟨x, hx⟩ else y₀ x) = L ⟨x, hx⟩ :=
    dite_eq_left hx
  refine ⟨{
    homotopy := fun p ↦ if hx : p.2 ∈ B then H (p.1, ⟨p.2, hx⟩) else b.1 p.2
    lift := fun x ↦ if hx : x ∈ B then L ⟨x, hx⟩ else y₀ x
    continuousOn_homotopy := ?_
    continuousOn_lift := ?_
    homotopy_smul := fun g t x hx ↦ ?_
    lift_smul := fun g x hx ↦ ?_
    homotopy_zero := fun x hx ↦ ?_
    homotopy_one := fun x hx ↦ ?_ }, fun t x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : ↥((univ : Set I) ×ˢ (B : Set N)) ↦
      H (p.1.1, ⟨p.1.2, p.2.2⟩)) ?_ fun p ↦ (hHB _ _ p.2.2).symm
    exact h1.comp_continuous (by fun_prop) fun _ ↦ ⟨trivial, trivial⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun x : (B : Set N) ↦ L ⟨x, x.2⟩) ?_ fun x ↦ (hLB _ x.2).symm
    exact h4.comp_continuous (by fun_prop) fun _ ↦ trivial
  · refine (hHB t _ (B.smul_mem g hx)).trans ((h2 g t ⟨x, hx⟩ trivial).trans ?_)
    exact congrArg (g • ·) (hHB t x hx).symm
  · refine (hLB _ (B.smul_mem g hx)).trans ((h5 g ⟨x, hx⟩ trivial).trans ?_)
    exact congrArg (g • ·) (hLB x hx).symm
  · exact (hHB 0 x hx).trans ((h3 (0, ⟨x, hx⟩) (.inl ⟨rfl, trivial⟩)).trans (h0 _))
  · refine (hHB 1 x hx).trans ((h7 ⟨x, hx⟩ trivial).symm.trans ?_)
    exact congrArg f.1 (hLB x hx).symm
  · exact (hHB t x (hAB hx)).trans ((h3 (t, ⟨x, hAB hx⟩) (.inr ⟨trivial, hx⟩)).trans
      (hA1 t _ hx))
  · exact (hLB x (hAB hx)).trans (h6 ⟨x, hAB hx⟩ hx)

/-- **Lifts over exhausted spaces.** Let the `G`-space `N` be the union of invariant subspaces `C_n`
which are compact `G`-ENRs, each contained in the interior of the next one. Let `f : Y → Z` be a
`G`-map such that for all closed subgroups `H` the map `f^H` has the disk lifting property in all
dimensions. Then for every `G`-map `b : N → Z` there is a `G`-map `s : N → Y` with `f s`
`G`-homotopic to `b`. -/
theorem exists_lift_of_exhaustion (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : GMap G Y Z)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ q, HasDiskLifting (fixedSetMap f.1 f.2 H) q)
    (C : ℕ → SubMulAction G N) (hCc : ∀ n, IsCompact (C n : Set N)) (hC : ∀ n, IsGENR G (C n))
    (hint : ∀ n, (C n : Set N) ⊆ interior (C (n + 1))) (hU : ⋃ n, (C n : Set N) = univ)
    (b : GMap G N Z) : ∃ s : GMap G N Y, IsGHomotopic G (f.1.comp s.1) b.1 := by
  classical
  have hmono (n : ℕ) : C n ≤ C (n + 1) := (hint n).trans interior_subset
  have hle {m n : ℕ} (h : m ≤ n) : C m ≤ C n := monotone_nat_of_le_succ hmono h
  -- the start: the empty set
  obtain ⟨s₀⟩ : Nonempty (PartialHomotopyLift f b (C 0 : Set N)) := by
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
    · -- then `N` is empty
      have hN : IsEmpty N := ⟨fun x ↦ by
        have h1 := hf (stabilizer G x) (isClosed_stabilizer_of_continuousSMul x) 0
          ⟨fun z ↦ by
            have h := z.2
            simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at h, by
            refine continuous_iff_continuousAt.2 fun z ↦ ?_
            have h := z.2
            simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at h⟩
          (.const _ ⟨b.1 x, fun g ↦ (b.2 g x).symm.trans (congrArg b.1 g.2)⟩) fun z ↦ by
            have h := z.2
            simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at h
        obtain ⟨a, -⟩ := h1
        exact hY.elim (a (CubeDisk.center 0)).1⟩
      exact ⟨{
        homotopy := fun p ↦ b.1 p.2
        lift := fun x ↦ hN.elim x
        continuousOn_homotopy := by fun_prop
        continuousOn_lift := fun x ↦ hN.elim x
        homotopy_smul := fun _ _ x ↦ hN.elim x
        lift_smul := fun _ x ↦ hN.elim x
        homotopy_zero := fun x ↦ hN.elim x
        homotopy_one := fun x ↦ hN.elim x }⟩
    · let s : PartialHomotopyLift f b ((⊥ : SubMulAction G N) : Set N) :=
        { homotopy := fun p ↦ b.1 p.2
          lift := fun _ ↦ y
          continuousOn_homotopy := by fun_prop
          continuousOn_lift := continuousOn_const
          homotopy_smul := fun _ _ _ h ↦ h.elim
          lift_smul := fun _ _ h ↦ h.elim
          homotopy_zero := fun _ h ↦ h.elim
          homotopy_one := fun _ h ↦ h.elim }
      obtain ⟨s', -⟩ := s.exists_extension hG hf bot_le isClosed_empty (hCc 0)
        (Or.inl ⟨fun x ↦ x.2.elim⟩) (hC 0)
      exact ⟨s'⟩
  choose next hnH hnL using fun n (s : PartialHomotopyLift f b (C n : Set N)) ↦
    s.exists_extension hG hf (hmono n) (hCc n).isClosed (hCc (n + 1)) (hC n) (hC (n + 1))
  let s : ∀ n, PartialHomotopyLift f b (C n : Set N) := fun n ↦
    Nat.rec (motive := fun n ↦ PartialHomotopyLift f b (C n : Set N)) s₀ (fun n t ↦ next n t) n
  have hH {m n : ℕ} (h : m ≤ n) (t : I) (x : N) (hx : x ∈ C m) :
      (s n).homotopy (t, x) = (s m).homotopy (t, x) := by
    induction h with
    | refl => rfl
    | step h ih => exact (hnH _ (s _) t x (hle h hx)).trans ih
  have hL {m n : ℕ} (h : m ≤ n) (x : N) (hx : x ∈ C m) : (s n).lift x = (s m).lift x := by
    induction h with
    | refl => rfl
    | step h ih => exact (hnL _ (s _) x (hle h hx)).trans ih
  have hex (x : N) : ∃ n, x ∈ C n := mem_iUnion.1 (hU.symm ▸ mem_univ x)
  let ν : N → ℕ := fun x ↦ Nat.find (hex x)
  have hν (x : N) : x ∈ C (ν x) := Nat.find_spec (hex x)
  let Φ : I × N → Z := fun p ↦ (s (ν p.2)).homotopy p
  let L : N → Y := fun x ↦ (s (ν x)).lift x
  have hΦ (n : ℕ) (t : I) (x : N) (hx : x ∈ C n) : Φ (t, x) = (s n).homotopy (t, x) :=
    (hH (Nat.find_min' (hex x) hx) t x (hν x)).symm
  have hL' (n : ℕ) (x : N) (hx : x ∈ C n) : L x = (s n).lift x :=
    (hL (Nat.find_min' (hex x) hx) x (hν x)).symm
  have hnhds (x : N) : (C (ν x + 1) : Set N) ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hint _ (hν x))
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun p ↦ by
    have h1 : (univ ×ˢ (C (ν p.2 + 1) : Set N) : Set (I × N)) ∈ 𝓝 p :=
      prod_mem_nhds Filter.univ_mem (hnhds p.2)
    exact (((s (ν p.2 + 1)).continuousOn_homotopy).congr fun q hq ↦
      hΦ _ q.1 q.2 hq.2).continuousAt h1
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun x ↦
    (((s (ν x + 1)).continuousOn_lift).congr fun y hy ↦ hL' _ y hy).continuousAt (hnhds x)
  refine ⟨⟨⟨L, hLc⟩, fun g x ↦ ?_⟩, IsGHomotopic.symm ⟨⟨Φ, hΦc⟩, fun g t x ↦ ?_,
    fun x ↦ (s _).homotopy_zero x (hν x), fun x ↦ (s _).homotopy_one x (hν x)⟩⟩
  · change L (g • x) = g • L x
    rw [hL' (ν x) x (hν x), hL' (ν x) _ ((C (ν x)).smul_mem g (hν x))]
    exact (s _).lift_smul g x (hν x)
  · change Φ (t, g • x) = g • Φ (t, x)
    rw [hΦ (ν x) t x (hν x), hΦ (ν x) t _ ((C (ν x)).smul_mem g (hν x))]
    exact (s _).homotopy_smul g t x (hν x)

end Exhaustion

/-- **Compact `G`-ENRs have the homotopy type of `G`-complexes**, for a compact Lie group `G`. -/
theorem IsGENR.hasComplexType_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] (hX : IsGENR G X) :
    HasComplexType G X := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  obtain ⟨Γ, _, _, hΓ, K, f, hf⟩ := exists_complexApproximation G X
  let e : X ≃ₜ (⊤ : SubMulAction G X) :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨s, hs⟩ := exists_lift_of_exhaustion hG f hf (fun _ ↦ (⊤ : SubMulAction G X))
    (fun _ ↦ isCompact_univ) (fun _ ↦ hX.of_homeomorph e fun _ _ ↦ rfl)
    (fun _ ↦ interior_univ.symm.subset) (iUnion_const univ) GMap.id
  exact ⟨Γ, _, _, hΓ, K, gHomotopyEquivalent_of_section K f hf s hs⟩

end TopComb
