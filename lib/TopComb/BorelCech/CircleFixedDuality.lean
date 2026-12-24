module

public import TopComb.BorelCech.CircleDuality

/-!
# Fixed point sets of circle actions on Poincaré duality pairs

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.6.1 (p. 401), for the circle
and coefficients in a field `k` of characteristic zero: let the circle act on a paracompact
Hausdorff space `X` with finitistic orbit space, and let `(X, A)`, `A` invariant, be a Poincaré
duality pair over `k` of formal dimension `n`. If `X` is totally nonhomologous to zero in the Borel
construction, then for every component `F₀` of the fixed point set `F` the pair `(F₀, F₀ ∩ A)` is a
Poincaré duality pair over `k` of a formal dimension `r ≤ n`, the number `n − r` is even, and if
`r = n`, then `F` is connected and the restrictions `Ȟ^*(X) → Ȟ^*(F)` and
`Ȟ^*(X, A) → Ȟ^*(F, F ∩ A)` are isomorphisms (`BorelCech.isPoincareDualityPair_fixedPoints_circle`).

The algebra is contained in `TopComb.GysinModules.Duality`; it is applied to the restriction to the
fixed point set, `BorelCech.circleFixedHom`, which is bijective in large degrees by Theorem VII.1.5.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  Module Pointwise

/-- **Components of full dimension.** Let `(X, A)` be a Poincaré duality pair of formal dimension
`r`, let `g : Y → X` be a map and `B = g⁻¹(A)`, and let `C` be a component of `Y`, open and closed,
such that `(C, B ∩ C)` is a Poincaré duality pair of the same formal dimension. If `g^*` is onto in
degree `r` for the pairs and `X`, `Y` and the pairs `(X, A)`, `(Y, B)` have the same total ranks,
then `Y = C` and the maps `g^*` are isomorphisms (Bredon, *Introduction to Compact Transformation
Groups*, p. 404). -/
theorem TopComb.Cech.IsPoincareDualityPair.connectedSpace_and_bijective {k : Type} [Field k]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    {A : Set X} {r : ℕ} (hP : IsPoincareDualityPair k X A r) {g : Y → X} (hg : Continuous g)
    (hB : IsClosed (g ⁻¹' A)) {y : Y} (hC : IsClopen (connectedComponent y))
    (hr : IsPoincareDualityPair k (connectedComponent y) (Subtype.val ⁻¹' (g ⁻¹' A)) r)
    (htop : Function.Surjective (relMap (k := k) hg (subset_refl (g ⁻¹' A)) r))
    (hf₁ : ∀ i, FiniteDimensional k (PairGroup k Y ∅ i))
    (hf₂ : ∀ i, FiniteDimensional k (PairGroup k Y (g ⁻¹' A) i))
    (hV₁ : ∀ i > r, Subsingleton (PairGroup k Y ∅ i))
    (hV₂ : ∀ i > r, Subsingleton (PairGroup k Y (g ⁻¹' A) i))
    (h₁ : ∑ i ∈ Finset.range (r + 1), finrank k (PairGroup k Y ∅ i) =
      ∑ i ∈ Finset.range (r + 1), finrank k (PairGroup k X ∅ i))
    (h₂ : ∑ i ∈ Finset.range (r + 1), finrank k (PairGroup k Y (g ⁻¹' A) i) =
      ∑ i ∈ Finset.range (r + 1), finrank k (PairGroup k X A i)) :
    ConnectedSpace Y ∧ ∀ i,
      Function.Bijective (relMap (k := k) hg (subset_refl (g ⁻¹' (∅ : Set X))) i) ∧
        Function.Bijective (relMap (k := k) hg (subset_refl (g ⁻¹' A)) i) := by
  -- the restriction to the component is injective
  have hcont : Continuous fun z : connectedComponent y => g z := hg.comp continuous_subtype_val
  have hsurj : Function.Surjective (relMap (k := k) (Y := X) (B := A)
      (A := Subtype.val ⁻¹' (g ⁻¹' A)) hcont (subset_refl _) r) := fun v => by
    obtain ⟨a, ha⟩ := htop (extendZero hB hC r v)
    refine ⟨a, (relMap_comp continuous_subtype_val hg hcont (subset_refl _) (subset_refl _)
      (subset_refl _) a).trans ?_⟩
    rw [ha]
    exact restrict_extendZero hB hC v
  have := hP.finite_top
  have := hr.finite_top
  have hinj := hP.injective_relMap hcont (subset_refl _)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hP.finrank_top.trans hr.finrank_top.symm)).2 hsurj)
  have key : ∀ {D : Set X} (i : ℕ), Function.Injective (relMap (k := k) (Y := X) (B := D)
      (A := Subtype.val ⁻¹' (g ⁻¹' D)) hcont (subset_refl _) i) →
        Function.Injective (relMap (k := k) hg (subset_refl (g ⁻¹' D)) i) := fun i hi a b h =>
    hi ((relMap_comp continuous_subtype_val hg hcont (subset_refl _) (subset_refl _)
      (subset_refl _) a).trans ((congrArg _ h).trans (relMap_comp continuous_subtype_val hg hcont
        (subset_refl _) (subset_refl _) (subset_refl _) b).symm))
  have hr₁ := bijective_of_sum_finrank_eq (fun i => key (D := ∅) i (hinj i).1) h₁ hV₁ hf₁
  have hr₂ := bijective_of_sum_finrank_eq (fun i => key (D := A) i (hinj i).2) h₂ hV₂ hf₂
  refine ⟨?_, fun i => ⟨hr₁ i, hr₂ i⟩⟩
  -- the complement of the component is empty
  have hF := hf₁ 0
  have hfC := hr.finite 0
  have hle : finrank k (PairGroup k X ∅ 0) ≤ finrank k (PairGroup k (connectedComponent y) ∅ 0) :=
    LinearMap.finrank_le_finrank_of_injective (hinj 0).1
  have heq : finrank k (PairGroup k X ∅ 0) = finrank k (PairGroup k Y ∅ 0) :=
    (LinearEquiv.ofBijective _ (hr₁ 0)).finrank_eq
  let e := clopenEquiv (k := k) isClosed_empty hC 0
  have h₃ : FiniteDimensional k (PairGroup k (connectedComponent y) (Subtype.val ⁻¹' ∅) 0) := hfC
  have h₄ : FiniteDimensional k (PairGroup k ↥(connectedComponent y)ᶜ (Subtype.val ⁻¹' ∅) 0) :=
    Module.Finite.of_surjective (LinearMap.snd _ _ _ ∘ₗ e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have h₅ := e.finrank_eq
  rw [finrank_prod] at h₅
  have h₆ : finrank k (PairGroup k ↥(connectedComponent y)ᶜ (Subtype.val ⁻¹' ∅) 0) = 0 := by
    have : finrank k (PairGroup k (connectedComponent y) (Subtype.val ⁻¹' ∅) 0) =
      finrank k (PairGroup k (connectedComponent y) ∅ 0) := rfl
    omega
  have h₇ := finrank_zero_iff.1 h₆
  have h₈ : connectedComponent y = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    have : Nonempty ↥(connectedComponent y)ᶜ := ⟨⟨z, hz⟩⟩
    exact one_ne_zero_of_nonempty (k := k) (Y := ↥(connectedComponent y)ᶜ)
      (@Subsingleton.elim _ h₇ _ _)
  exact connectedSpace_iff_univ.2 (h₈ ▸ isConnected_connectedComponent)

namespace TopComb.BorelCech

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X] {A : SubMulAction Circle X}

/-- **The section of a trivial action**: the projection `EG ×_G X → X` gives multiplicative sections
of the restrictions to the fibre. -/
def circleSection (hX : ∀ (g : Circle) (x : X), g • x = x) (hA : IsClosed (A : Set X)) :
    (circlePairing k hA).Section where
  ιB n := (fromFibre (MilnorJoin Circle) hX (∅ : Set X) _ n).hom
  ιH n := (fromFibre (MilnorJoin Circle) hX (A : Set X) _ n).hom
  πB_ιB n x := fibreMapOver_fromFibre hX _ _ _ n x
  πH_ιH n x := fibreMapOver_fromFibre hX _ _ _ n x
  ι_mul h u x := fromFibre_cup hX _ _ h u x

/-- The fixed point set of an action on a paracompact Hausdorff space is paracompact. -/
instance paracompactSpace_fixedSub : ParacompactSpace (CechBorel.fixedSub Circle X) :=
  (TauCeti.isClosed_fixedPoints_of_continuousConstSMul :
    IsClosed (fixedPoints Circle X)).isClosedEmbedding_subtypeVal.paracompactSpace

omit [T2Space X] [ParacompactSpace X] [ContinuousSMul Circle X] in
theorem isClosed_traceSub (hA : IsClosed (A : Set X)) (K : SubMulAction Circle X) :
    IsClosed (traceSub A K : Set K) :=
  hA.preimage continuous_subtype_val

/-- **The restriction to the fixed point set** as a map of Gysin pairings. -/
def circleFixedHom (k : Type) [Field k] (hA : IsClosed (A : Set X)) :
    (circlePairing k hA).Hom
      (circlePairing k (isClosed_traceSub hA (CechBorel.fixedSub Circle X))) where
  mapB n := (fixedRestriction (G := Circle) (∅ : Set X) _ n).hom
  mapH n := (fixedRestriction (G := Circle) (A : Set X) _ n).hom
  mapHf n := relMap continuous_subtype_val (subset_refl _) n
  map_mul h b z := mapOver_cup _ _ _ (subset_union_right (s := ∅)) (subset_union_right (s := ∅))
    _ _ _ h b z
  map_t _ _ h z := fixedRestriction_act _ h _ z
  π_map _ z := fibreMapOver_naturality _ _ _ _ z

section Socle

variable (hA : IsClosed (A : Set X)) {C : Set X} (hC : IsClopen C) [ConnectedSpace C]

/-- **The evaluation on a connected set** `C`: `u|_C = χ(u) · 1` for `u ∈ Ȟ⁰(X; k)`. -/
def evalConnected (k : Type) [Field k] {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X)
    [ConnectedSpace C] (u : PairGroup k X ∅ 0) : k :=
  (exists_smul_one_eq_of_connectedSpace (k := k) (Y := C)
    (groupMap continuous_subtype_val 0 u)).choose

theorem isSocleClass_extendZero {q : ℕ} {b : PairGroup k C (Subtype.val ⁻¹' (A : Set X)) q}
    (hb : IsSocle b) :
    (circlePairing k hA).IsSocleClass (evalConnected k C) (extendZero hA hC q b) := by
  refine ⟨fun u => ?_, fun i hi m h u => ?_⟩
  · refine (pairCup_extendZero hA hC (zero_add q) u b).trans ?_
    have h := (exists_smul_one_eq_of_connectedSpace (k := k) (Y := C)
      (groupMap continuous_subtype_val 0 u)).choose_spec
    rw [← h, LinearMap.map_smul₂, map_smul]
    exact congrArg _ (congrArg _ (one_pairCup _ b))
  · exact (pairCup_extendZero hA hC h u b).trans (by rw [hb i hi m h, map_zero])

end Socle

section Theorem

variable [Algebra ℚ k] (hB : Finitistic (orbitRel.Quotient Circle X)) {n : ℕ}

include hB

/-- **The sums of the ranks** of `(X, A)` and `(F, A ∩ F)` agree if `(X, A)` is totally
nonhomologous to zero (Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.1.6,
p. 374). -/
theorem sum_finrank_fixed_circle (hA : IsClosed (A : Set X))
    (hf : ∀ i, FiniteDimensional k (PairGroup k X (A : Set X) i))
    (hn : ∀ i > n, Subsingleton (PairGroup k X (A : Set X) i))
    (hfF : ∀ i, FiniteDimensional k (PairGroup k (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) i))
    (hnF : ∀ i > n, Subsingleton (PairGroup k (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) i))
    (hT : TotallyNonhomologous Circle (A : Set X) (Smith.fieldCoeff.{0, 0} k)) :
    ∑ i ∈ Finset.range (n + 1), finrank k (PairGroup k (CechBorel.fixedSub Circle X)
        (Subtype.val ⁻¹' (A : Set X)) i) =
      ∑ i ∈ Finset.range (n + 1), finrank k (PairGroup k X (A : Set X) i) := by
  have key : ∀ E : ℕ → ModuleCat.{0} k, (∀ i, FiniteDimensional k (E i)) →
      (∀ i > n, Subsingleton (E i)) → ∑' i, rankENat k (E i) =
        ((∑ i ∈ Finset.range (n + 1), finrank k (E i) : ℕ) : ℕ∞) := fun E _ h0 => by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun i hi =>
      have := h0 i (by simpa using hi)
      rankENat_eq_zero, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => rankENat_eq_finrank
  have e := key (fun i => Cech.cohomology PUnit.{1} X (A : Set X) (Smith.fieldCoeff.{0, 0} k) i)
    hf hn
  have h := (tsum_rankENat_fixed_circle_eq_iff hB hA (Smith.fieldCoeff.{0, 0} k)
    (e ▸ ENat.natCast_lt_top _)).2 hT
  exact (Nat.cast_inj.1 ((e.symm.trans h).trans (key (fun i => Cech.cohomology PUnit.{1}
    (CechBorel.fixedSub Circle X) (Subtype.val ⁻¹' (A : Set X)) (Smith.fieldCoeff.{0, 0} k) i)
      hfF hnF))).symm

variable (hP : IsPoincareDualityPair k X (A : Set X) n)
  (hT : TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} k))

include hP hT

/-- **Theorem VII.6.1 for the circle** (Bredon, *Introduction to Compact Transformation Groups*, p.
401). Let the circle act on the paracompact Hausdorff space `X` with finitistic orbit space, let `A`
be an invariant subset such that `(X, A)` is a Poincaré duality pair over the field `k` of
characteristic zero of formal dimension `n`, and assume that `X` is totally nonhomologous to zero in
the Borel construction. Let `F₀` be the component of a point `x` of the fixed point set `F`. Then
`F₀` is open in `F` and `(F₀, F₀ ∩ A)` is a Poincaré duality pair over `k` of a formal dimension
`r ≤ n`, and `n − r` is even. If `r = n`, then `F` is connected and the restrictions
`Ȟⁱ(X; k) → Ȟⁱ(F; k)` and `Ȟⁱ(X, A; k) → Ȟⁱ(F, F ∩ A; k)` are isomorphisms. -/
theorem isPoincareDualityPair_fixedPoints_circle (x : CechBorel.fixedSub Circle X) :
    IsClopen (connectedComponent x) ∧ ∃ r ≤ n,
      IsPoincareDualityPair k (connectedComponent x)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' (A : Set X))) r ∧ Even (n - r) ∧
      (r = n → ConnectedSpace (CechBorel.fixedSub Circle X) ∧ ∀ i,
        Function.Bijective (relMap (k := k) (X := CechBorel.fixedSub Circle X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (∅ : Set X))) i) ∧
        Function.Bijective (relMap (k := k) (X := CechBorel.fixedSub Circle X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (A : Set X))) i)) := by
  have hA := hP.isClosed
  have hAF := isClosed_traceSub hA (CechBorel.fixedSub Circle X)
  have hY := CechBorel.fixedSub_smul (G := Circle) (X := X)
  let σ := circleSection (k := k) hY hAF
  let f := circleFixedHom k hA
  have hD := isDuality_circlePairing hP
  have hT' := totallyNonhomologous_circle_pair hP hT
  have hJ : ∀ m > n, Function.Bijective (f.mapH m) := fun m hm =>
    bijective_fixedRestriction_circle hB hA _ hP.subsingleton hm
  have hJ' : ∀ m > n, Function.Bijective (f.mapB m) := fun m hm =>
    bijective_fixedRestriction_circle (A := (⊥ : SubMulAction Circle X)) hB isClosed_empty _
      hP.subsingleton_absolute hm
  have hBc : IsClosed (Subtype.val ⁻¹' (A : Set X) : Set (CechBorel.fixedSub Circle X)) := hAF
  have hfr := hP.finite_relative
  have hfa := hP.finite
  have hfin₁ : ∀ i, FiniteDimensional k (PairGroup k (CechBorel.fixedSub Circle X) ∅ i) :=
    GysinPairing.finiteDimensional_of_surjective (circlePairing k hA).gysinB hT hfa
      (circlePairing k hAF).gysinB (totallyNonhomologous_of_trivial hY _ _)
      fun m hm => ⟨f.mapB m, (hJ' m hm).2⟩
  have hfin₂ : ∀ i, FiniteDimensional k (PairGroup k (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) i) :=
    GysinPairing.finiteDimensional_of_surjective (circlePairing k hA).gysinH hT' hfr
      (circlePairing k hAF).gysinH (totallyNonhomologous_of_trivial hY _ _)
      fun m hm => ⟨f.mapH m, (hJ m hm).2⟩
  have hV : ∀ i > n, Subsingleton (PairGroup k (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) i) :=
    subsingleton_fixed_of_vanishing hB hA _ hP.subsingleton
  have hV₀ : ∀ i > n, Subsingleton (PairGroup k (CechBorel.fixedSub Circle X) ∅ i) :=
    subsingleton_fixed_of_vanishing (A := (⊥ : SubMulAction Circle X)) hB isClosed_empty _
      hP.subsingleton_absolute
  have hC : IsClopen (connectedComponent x) :=
    isClopen_connectedComponent_of_finiteDimensional (k := k) x
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hs := fun i => surjective_groupMap_of_isClopen (R := k) hC ⟨x, mem_connectedComponent⟩ i
  have hsoc := fun {q} {b : PairGroup k (connectedComponent x)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' (A : Set X))) q} (hb : IsSocle b) =>
      isSocleClass_extendZero hAF hC hb
  have hne := fun {q} {b : PairGroup k (connectedComponent x)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' (A : Set X))) q} (hb : b ≠ 0)
    (h : extendZero hBc hC q b = 0) =>
      hb (injective_extendZero hBc hC q (h.trans (map_zero _).symm))
  obtain ⟨r, hrn, hr, o, ho, ho0⟩ := exists_isPoincareDualityPair_of_socle (k := k)
    (Y := connectedComponent x) (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' (A : Set X))) (n := n)
    (hBc.preimage continuous_subtype_val) (fun i => Module.Finite.of_surjective _ (hs i))
    (fun i hi => by
      have := hV i hi
      exact (injective_extendZero (k := k) hBc hC i).subsingleton)
    (fun {q r} hq hr hqr {b o} hb ho ho0 => by
      by_contra hb0
      exact hne hb0 (GysinPairing.socleClass_eq_zero_of_ne σ f hD hT hJ le_rfl hq hr hqr
        (hsoc hb) (hsoc ho) (hne ho0)))
    (fun {r} hr {b o} hb ho ho0 => by
      obtain ⟨γ, hγ⟩ := GysinPairing.socleClass_eq_smul σ f hD hT hJ le_rfl hr (hsoc hb) (hsoc ho)
        (hne ho0)
      exact ⟨γ, injective_extendZero hBc hC r (hγ.trans (map_smul _ _ _).symm)⟩)
    (fun {q u} hu => by
      have hu' : extendZero isClosed_empty hC q u ≠ 0 := fun h =>
        hu (injective_extendZero isClosed_empty hC q (h.trans (map_zero _).symm))
      obtain ⟨i, v, hv⟩ := GysinPairing.exists_mulF_ne_zero σ f hD hT hJ le_rfl hJ' hu'
      refine ⟨i, relRestrict _ i v, fun h => hv (ext_relRestrict hBc hC ?_ ?_)⟩
      · refine (relMap_cup _ _ rfl _ _).trans (Eq.trans ?_ (map_zero _).symm)
        exact (congrArg (fun a => Cech.pairCup rfl a (relRestrict _ i v))
          (restrict_extendZero isClosed_empty hC u)).trans h
      · refine (relMap_cup _ _ rfl _ _).trans (Eq.trans ?_ (map_zero _).symm)
        refine (congrArg (fun a => Cech.pairCup rfl a (relRestrict _ᶜ i v))
          (restrict_compl_extendZero isClosed_empty hC u)).trans ?_
        exact LinearMap.map_zero₂ _ _)
  refine ⟨hC, r, hrn, hr, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := GysinPairing.exists_eq_add_mul σ f hD hT hJ le_rfl hrn (hsoc ho) (hne ho0)
    exact ⟨l, by omega⟩
  rintro rfl
  exact hP.connectedSpace_and_bijective continuous_subtype_val hBc hC hr
    (GysinPairing.surjective_top σ f hD hT hJ le_rfl) hfin₁ hfin₂ hV₀ hV
    (sum_finrank_fixed_circle (A := (⊥ : SubMulAction Circle X)) hB isClosed_empty hfa
      hP.subsingleton_absolute hfin₁ hV₀ hT)
    (sum_finrank_fixed_circle hB hA hfr hP.subsingleton hfin₂ hV hT')

end Theorem

end TopComb.BorelCech
