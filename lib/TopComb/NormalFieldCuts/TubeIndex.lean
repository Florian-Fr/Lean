module

public import TopComb.NormalFieldCuts.TubePieces
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# The index of the tube over a closed submanifold, for all even ranks

Let `Y` be a closed submanifold of a Euclidean space, `ν` the bundle of the images of idempotents
`Q(y)`, and `N` the tube of `ν ⊕ ν` with the involution `(y, u, w) ↦ (y, w, u)`. For even rank of
`ν` and even middle dimension of `Y` the index of the form of a piece on `N` with a lower set is the
index of `Y` with respect to `z ↦ ⟨π^*z ⌣ Ω, [N]⟩`
(`TopComb.NormalFieldCuts.exists_quadIndex_form_tube_eq_cupIndex`). The class `Ω` of `N` is, near
each point of `Y`, a product `Θ_u ⌣ Θ_w` for a class `Θ` of `ν` that is not zero on the fibres
(`TopComb.NormalFieldCuts.IsLocalSquare`). The cases of rank `0`, where `N` is `Y` and `Ω = 1`, and
of a finite set `Y` are included.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function TauCeti
open TopComb.OddFunctionTubes TopComb.InvolutionSignature TopComb.FramedManifolds
open TopComb.OrientationCovers

namespace TopComb.NormalFieldCuts

variable {Y : Type} [TopologicalSpace Y] {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ}

variable (F) in
/-- **Local squares**: a class `Ω` of the tube of `ν ⊕ ν` such that each point of `Y` has an open
neighbourhood `U` with a class `Θ` of `ν|U` that is not zero on the fibres and `Ω = Θ_u ⌣ Θ_w` over
`U`. -/
def IsLocalSquare
    (Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)) : Prop :=
  ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∃ Θ : PairH ℝ (imageBundle (Q.comp (inclMap U))) (imageBundleCompl (Q.comp (inclMap U)))
      (finrank ℝ F), IsNonzeroOnFibres F Θ ∧
        pairPull (tubeMap Q ρ (inclMap U)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ

/-- A class whose pull-back along a map `p` with local sections is `Θ_u ⌣ Θ_w` is a local square. -/
theorem isLocalSquare_of_sections {Y' : Type} [TopologicalSpace Y'] {p : C(Y', Y)}
    (hp : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : C(U, Y'), ∀ x, p (s x) = x)
    {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ)
    {Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)}
    (hΩ : pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) _ Ω = tubeClass ρ Θ) :
    IsLocalSquare F Ω := by
  intro y
  obtain ⟨U, hU, hy, s, hs⟩ := hp y
  refine ⟨U, hU, hy, ?_⟩
  have h1 : inclMap U = p.comp s := ContinuousMap.ext fun x => (hs x).symm
  have key : ∀ g : C(U, Y), g = p.comp s →
      ∃ Θ : PairH ℝ (imageBundle (Q.comp g)) (imageBundleCompl (Q.comp g)) (finrank ℝ F),
        IsNonzeroOnFibres F Θ ∧
          pairPull (tubeMap Q ρ g) (mapsTo_tubeMap g) _ Ω = tubeClass ρ Θ := by
    rintro _ rfl
    refine ⟨pairPull (bundleMap (Q.comp p) s) (mapsTo_bundleMap s) _ Θ, hΘ.bundleMap s, ?_⟩
    refine Eq.trans ?_ (pairPull_tubeClass (Q := Q.comp p) s Θ)
    rw [← hΩ, pairPull_pairPull]
    rfl
  exact key _ h1

/-- Free double covers have local sections. -/
theorem exists_section_of_isFreeDoubleCover {Y' : Type} [TopologicalSpace Y'] {p : C(Y', Y)}
    {τ : C(Y', Y')} (h : IsFreeDoubleCover p τ) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : C(U, Y'), ∀ x, p (s x) = x := by
  obtain ⟨x, rfl⟩ := h.surjective y
  obtain ⟨φ, hx, hφ⟩ := h.isCoveringMap.isLocalHomeomorph x
  refine ⟨φ.target, φ.open_target, hφ ▸ φ.map_source hx,
    ⟨fun z => φ.symm z, φ.continuousOn_symm.domRestrict⟩, fun z => ?_⟩
  change p (φ.symm z) = z
  rw [hφ]
  exact φ.right_inv z.2

/-- **Bundles over discrete spaces** have a class that is not zero on the fibres. -/
theorem exists_isNonzeroOnFibres_of_discrete [CompactSpace Y] [T2Space Y] [DiscreteTopology Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] (hQ : ∀ y, IsIdempotentElem (Q y))
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F) :
    ∃ Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F), IsNonzeroOnFibres F Θ := by
  obtain ⟨Y', _, _, _, p, τ, h, Θ, hΘ, -⟩ := exists_orientationCover (F := F) Q hQ hr
  choose s hs using h.surjective
  let g : C(Y, Y') := ⟨s, continuous_of_discreteTopology⟩
  have key : ∀ Q₂ : C(Y, V →L[ℝ] V), Q₂ = (Q.comp p).comp g →
      ∃ Θ : PairH ℝ (imageBundle Q₂) (imageBundleCompl Q₂) (finrank ℝ F),
        IsNonzeroOnFibres F Θ := by
    rintro _ rfl
    exact ⟨_, hΘ.bundleMap g⟩
  exact key Q (ContinuousMap.ext fun y => (congrArg Q (hs y)).symm)

/-! ### Rank zero -/

/-- The unit class of `H⁰(X; ℝ)`. -/
abbrev absOne (X : Type) [TopologicalSpace X] : AbsH ℝ X 0 :=
  (TopCat.of X).singularCohomologyZeroOne

theorem absPull_absOne {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X', X)) :
    absPull f 0 (absOne X) = absOne X' :=
  TauCeti.singularCohomologyMap_singularCohomologyZeroOne (TopCat.ofHom f)

theorem absOne_ne_zero (X : Type) [TopologicalSpace X] [Nonempty X] : absOne X ≠ 0 := fun h => by
  have h1 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℝ)
    (X := TopCat.of X) (Classical.arbitrary X)
  rw [show (TopCat.of X).singularCohomologyZeroOne = absOne X from rfl, h, map_zero] at h1
  exact zero_ne_one h1

/-- The product with the unit class is an isomorphism `Hᵖ(Y) → Hᵖ(X, ∅)` for a homotopy equivalence
`X → Y`. -/
theorem bijective_cupPull_of_toAbs_eq_one {X : Type} [TopologicalSpace X] {A : Set X} (hA : A = ∅)
    {π : C(X, Y)} {m : ℕ} (hπ : Bijective (absPull (k := ℝ) π m)) {θ : PairH ℝ X A 0}
    (hθ : toAbs A 0 θ = absOne X) (h : m + 0 = m) : Bijective (cupPull A π h θ) := by
  refine (Bijective.of_comp_iff' (bijective_toAbs_of_eq_empty (k := ℝ) hA m) _).1 ?_
  have h1 : ⇑(toAbs (k := ℝ) A m) ∘ cupPull A π h θ = absPull π m := funext fun x => by
    refine (toAbs_cupPull A π h θ x).trans ?_
    rw [hθ]
    exact TopCat.singularCup_singularCohomologyZeroOne_right _ h _
  rwa [h1]

/-- **The unit class** of a bundle of rank `0`. -/
theorem exists_unit_of_rank_zero (h0 : imageBundleCompl Q = ∅) {r : ℕ} (hr : r = 0) :
    ∃ Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r, IsNonzeroOnFibres F Θ ∧
      ∀ {X : Type} [TopologicalSpace X] {A : Set X} {f : C(X, imageBundle Q)}
        (hf : MapsTo f A (imageBundleCompl Q)) {π : C(X, Y)} {m p : ℕ}, A = ∅ →
        Bijective (absPull (k := ℝ) π p) → ∀ h : p + r = m,
          Bijective (cupPull A π h (pairPull f hf r Θ)) := by
  subst hr
  obtain ⟨Θ, hΘ⟩ := (bijective_toAbs_of_eq_empty (k := ℝ) h0 0).2 (absOne _)
  refine ⟨Θ, fun y ι h hι h1 => absOne_ne_zero F ?_, ?_⟩
  · have h2 := toAbs_pairPull (imageBundleFrame y ι h) (mapsTo_imageBundleFrame h hι) 0 Θ
    rwa [h1, map_zero, hΘ, absPull_absOne, eq_comm] at h2
  · intro X _ A f hf π m p hA hπ h
    obtain rfl := h
    refine bijective_cupPull_of_toAbs_eq_one hA hπ ?_ rfl
    rw [toAbs_pairPull, hΘ, absPull_absOne]

/-! ### The index -/

variable [CompactSpace Y]

/-- **The index for a class of the bundle** `ν`, also for rank `0`. -/
theorem quadIndex_form_tube_of_bijective (hρ : 0 < ρ) (he : Even (finrank ℝ F))
    {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)} {n m p : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space (doubleTube Q ρ)]
    [ChartedSpace E (doubleTube Q ρ)] (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1))
    (hn : finrank ℝ E = n + 1) (P : Piece (doubleTube Q ρ)) (hT : P.T = tubeSwap Q ρ)
    (hU : InvolutionSignature.IsLowerSet P.low) (h : p + finrank ℝ F = m) (hm : m + m = n + 1)
    (h₂ : (p + p) + (finrank ℝ F + finrank ℝ F) = n + 1)
    (hΘ : Bijective (cupPull P.low (tubeProj Q ρ) h
      (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst _ Θ))) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
      cupIndex rfl (orientedFunctional o hn hρ (tubeClass ρ Θ) h₂) := by
  refine (P.quadIndex_form_eq_base o hn (tubeProj Q ρ) (by rw [hT]; rfl) _ h hm h₂ he hΘ).trans ?_
  rw [baseFunctional_eq_tubeFunctional o hn hρ P hT hU Θ h₂]
  rfl

/-- Subsets with parametrizations by a space of dimension `0` are discrete. -/
theorem discreteTopology_of_isSubsetParam {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {Y : Set A}
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph B Y, IsSubsetParam Y y P)
    (hB : finrank ℝ B = 0) : DiscreteTopology Y := by
  have : Subsingleton B := finrank_zero_iff.1 hB
  refine discreteTopology_iff_isOpen_singleton.2 fun y => ?_
  obtain ⟨P, hP⟩ := hYs y y.2
  have h1 := P.isOpen_image_of_subset_source P.open_source subset_rfl
  convert h1 using 1
  ext z
  have h0 : P 0 = y := Subtype.ext hP.apply_zero
  constructor
  · rintro rfl
    exact ⟨0, hP.zero_mem, h0⟩
  · rintro ⟨b, -, rfl⟩
    rw [Subsingleton.elim b 0, h0]
    rfl

variable [FiniteDimensional ℝ V] {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

variable (F) in
/-- **The index near the critical points, for each even rank.** Let `Y` be a closed submanifold of
even middle dimension `p`, and `ν` the bundle of the images of the idempotents `Q(y)`, of even rank
`r`, which may be `0`. There is a class `Ω` of the tube `N` of `ν ⊕ ν`, locally of the form
`Θ_u ⌣ Θ_w` with `Θ` not zero on the fibres, such that for each orientation of `N` and each piece on
`N` with the involution `(y, u, w) ↦ (y, w, u)` and a lower set the index of the form is the index
of `Y` with respect to the functional `z ↦ ⟨π^*z ⌣ Ω, [N]⟩`. -/
theorem exists_quadIndex_form_tube_eq_cupIndex {Y : Set A} [CompactSpace Y]
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph B Y, IsSubsetParam Y y P)
    {Q : C(Y, V →L[ℝ] V)} (hQ : ∀ y, IsIdempotentElem (Q y))
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F) (he : Even (finrank ℝ F))
    (hρ : 0 < ρ) {p : ℕ} (hp : Even p) (hB : finrank ℝ B = p + p) :
    ∃ Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F),
      IsLocalSquare F Ω ∧
      ∀ {n m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [ChartedSpace E (doubleTube Q ρ)]
        (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)
        (P : Piece (doubleTube Q ρ)) (_ : P.T = tubeSwap Q ρ)
        (_ : InvolutionSignature.IsLowerSet P.low) (_ : p + finrank ℝ F = m) (hm : m + m = n + 1)
        (h₂ : (p + p) + (finrank ℝ F + finrank ℝ F) = n + 1),
        quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
          cupIndex rfl (orientedFunctional o hn hρ Ω h₂) := by
  have hid (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F))
      (hΘ : IsNonzeroOnFibres F Θ) : IsLocalSquare F (tubeClass ρ Θ) :=
    isLocalSquare_of_sections (p := .id Y) (Θ := Θ)
      (fun y => ⟨univ, isOpen_univ, mem_univ y, inclMap univ, fun _ => rfl⟩) hΘ
      (pairPull_id _ _ _)
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with h0 | h0
  · have h1 : imageBundleCompl Q = ∅ := eq_empty_of_forall_notMem fun z hz => hz (by
      have h2 : (Q z.1.1 : V →ₗ[ℝ] V).range = ⊥ :=
        Submodule.finrank_eq_zero.1 ((hr _).trans h0)
      have h3 : z.1.2 ∈ (Q z.1.1 : V →ₗ[ℝ] V).range := ⟨_, z.2⟩
      rwa [h2, Submodule.mem_bot] at h3)
    obtain ⟨Θ, hΘ, hb⟩ := exists_unit_of_rank_zero (F := F) h1 h0
    refine ⟨tubeClass ρ Θ, hid Θ hΘ, fun o hn P hT hU h hm h₂ =>
      quadIndex_form_tube_of_bijective hρ he o hn P hT hU h hm h₂ (hb _ ?_ ?_ h)⟩
    · exact lowerSet_eq_empty (fun y => (hr y).trans h0) hU
    · exact bijective_absPull_of_homotopyEquiv (tubeEquiv Q hρ) p
  have h2 : 2 ≤ finrank ℝ F := by
    obtain ⟨c, hc⟩ := he
    omega
  cases p with
  | zero =>
    have : FiniteDimensional ℝ F := .of_finrank_pos h0
    have := discreteTopology_of_isSubsetParam hYs hB
    obtain ⟨Θ, hΘ⟩ := exists_isNonzeroOnFibres_of_discrete (F := F) hQ hr
    refine ⟨tubeClass ρ Θ, hid Θ hΘ, fun o hn P hT hU h hm h₂ => ?_⟩
    exact quadIndex_form_doubleTube o hn hρ hQ h2 hr he hΘ P hT hU h hm h₂
  | succ j =>
    obtain ⟨Y', _, _, _, q, τ, h, Θ, Ω, hΘ, -, hΩ, H⟩ :=
      exists_quadIndex_form_doubleTube_eq_cupIndex hYs hQ h2 hr he hρ
    exact ⟨Ω, isLocalSquare_of_sections (exists_section_of_isFreeDoubleCover h) hΘ hΩ,
      fun o hn P hT hU h₁ hm h₂ => H o hn hp P hT hU h₁ hm h₂⟩

end TopComb.NormalFieldCuts
