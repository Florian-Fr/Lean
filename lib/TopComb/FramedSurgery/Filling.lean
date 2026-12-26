module

public import TopComb.FramedSurgery.Index
public import TopComb.FramedSurgery.OpenCoverHomology

@[expose] public section

/-!
# Framed fillings

* `TopComb.FramedSurgery.FramedFilling`: an open manifold with a smooth open collar over a closed
  manifold `S`, with a stable framing, in which a given homology class `u` of `S` vanishes;
* `TopComb.FramedSurgery.FramedFilling.index`: its index;
* `TopComb.FramedSurgery.FramedFilling.index_eq_pairIndex`: the index can be computed with each
  functional with the boundary value `⟨·, u⟩`;
* `TopComb.FramedSurgery.FramedFilling.index_eq_index`: two framed fillings whose framings agree on
  the collars have the same index.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module CategoryTheory
open TopComb.SimplexCochains TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FramedSurgery

/-- **Functionals with a given boundary value.** If the image of `u ∈ Hₙ(S; ℤ)` in `Hₙ(X; ℤ)`
under a map `i : S → A` vanishes, then there is a functional on `Hⁿ⁺¹(X, A; k)` with the boundary
value `⟨·, u⟩`. -/
theorem exists_hasBoundaryValue {k : Type} [CommRing k] {X S : Type} [TopologicalSpace X]
    [TopologicalSpace S] {A : Set X} {n : ℕ} (i : C(S, X)) (hi : ∀ y, i y ∈ A)
    (u : AbsHomology S n) (hu : homMap i n u = 0) :
    ∃ ν : PairH k X A (n + 1) →ₗ[k] k, HasBoundaryValue ν i fun φ ↦ cycleValue φ u := by
  let j : C(S, A) := ⟨fun y ↦ ⟨i y, hi y⟩, i.continuous.subtype_mk _⟩
  have h1 :=
    (TopPair.ofSubset (X := TopCat.of X) A).singularHomology_exact_subspace intObj (n + 1) n
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 h1 (homMap j n u) (by
    exact (homMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) j n u).symm.trans hu)
  exact ⟨pairEval w, hasBoundaryValue_pairEval j hw⟩

/-- **Vanishing in a pair.** If `i_* u = ∂w` for a relative class `w` of `(X, A)` and a map
`i : S → A`, then the image of `u` in `X` vanishes. -/
theorem homMap_eq_zero_of_boundary {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {A : Set X} {n : ℕ} (i : C(S, A)) (u : AbsHomology S n) (w : PairHomology X A (n + 1))
    (hw : (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ intObj (n + 1) n rfl w =
      homMap i n u) :
    homMap ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp i) n u = 0 := by
  rw [homMap_comp, ← hw]
  exact ConcreteCategory.congr_hom
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ_comp intObj (n + 1) n) w

/-- **The slices of a collar are homotopic.** -/
theorem homotopic_param {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (c : OpenCollar X S)
    {f g : C(S, X)} {t t' : ℝ} (ht : 0 < t ∧ t < c.size) (ht' : 0 < t' ∧ t' < c.size)
    (hf : ∀ y, f y = c.param (t, y)) (hg : ∀ y, g y = c.param (t', y)) : f.Homotopic g := by
  have h1 : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) * t + s * t' ∧
      (1 - (s : ℝ)) * t + s * t' < c.size := fun s ↦ by
    have h2 := convex_Ioo 0 c.size ht ht' (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul] at h2
    exact h2
  exact ⟨{ toFun := fun p ↦ c.param ((1 - (p.1 : ℝ)) * t + p.1 * t', p.2)
           continuous_toFun := c.continuousOn_param.comp_continuous (by fun_prop) fun p ↦ h1 p.1
           map_zero_left := fun y ↦ by simp [hf]
           map_one_left := fun y ↦ by simp [hg] }⟩

section Filling

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S]

/-- **A framed filling** of a closed manifold `S` with a homology class `u ∈ H_d(S; ℤ)`, for example
a fundamental class: a smooth manifold `X` of dimension `d + 1` with a smooth open collar over `S`,
that is compact outside of the collar, with a framing `θ : TX ⊕ V ≅ W`, such that the image of `u`
in `H_d(X; ℤ)` vanishes. -/
structure FramedFilling (J : ModelWithCorners ℝ F H) {d : ℕ} (u : AbsHomology S d) (V W : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- the manifold -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) carrier]
  [t2Space : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [isManifold : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ carrier]
  /-- the collar -/
  collar : OpenCollar carrier S
  isSmooth : collar.IsSmooth (E := EuclideanSpace ℝ (Fin (d + 1))) J
  /-- the framing -/
  framing : ∀ x : carrier, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x × V →ₗ[ℝ] W
  isFraming : IsFraming framing
  homMap_slice : homMap collar.slice d u = 0

namespace FramedFilling

attribute [instance] topologicalSpace chartedSpace t2Space secondCountable isManifold

variable {J : ModelWithCorners ℝ F H} {d : ℕ} {u : AbsHomology S d} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- There is a functional on `H^{d+1}(X, {f < ε}; ℝ)` with the boundary value `⟨·, u⟩`. -/
theorem exists_functional (P : FramedFilling J u V W) :
    ∃ ν : PairH ℝ P.carrier P.collar.collarSet (d + 1) →ₗ[ℝ] ℝ,
      HasBoundaryValue ν P.collar.slice fun φ ↦ cycleValue φ u :=
  exists_hasBoundaryValue P.collar.slice P.collar.slice_mem u P.homMap_slice

/-- **The index of a framed filling** of dimension `d + 1 = 2k`: the index of the form
`(a, b) ↦ ν(a ∪ b)` on `Hᵏ(X, {f < ε}; ℝ)` for a functional `ν` with the boundary value `⟨·, u⟩`. It
does not depend on `ν`, see `FramedFilling.index_eq_pairIndex`. -/
def index (P : FramedFilling J u V W) {k : ℕ} (hk : k + k = d + 1) : ℤ :=
  pairIndex P.collar.collarSet hk P.exists_functional.choose

/-- **Framed fillings with the same framed collar**: the framings agree on the collars. -/
def Agree (P Q : FramedFilling J u V W) : Prop :=
  OpenCollar.FramingsAgree J P.collar P.framing Q.collar Q.framing

theorem Agree.refl (P : FramedFilling J u V W) : P.Agree P := OpenCollar.FramingsAgree.refl _ _

theorem Agree.symm {P Q : FramedFilling J u V W} (h : P.Agree Q) : Q.Agree P :=
  OpenCollar.FramingsAgree.symm h

theorem Agree.trans {P Q R : FramedFilling J u V W} (h : P.Agree Q) (h' : Q.Agree R) :
    P.Agree R := OpenCollar.FramingsAgree.trans h h'

variable [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ W]

/-- **The index can be computed with each functional** that has the boundary value `⟨·, u⟩`. -/
theorem index_eq_pairIndex (P : FramedFilling J u V W) {i k : ℕ} (hi : i + 1 = k)
    (hk : k + k = d + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S i))
    (S₂ : Subsingleton (AbsH ℝ S k))
    {ν : PairH ℝ P.carrier P.collar.collarSet (d + 1) →ₗ[ℝ] ℝ}
    (hν : HasBoundaryValue ν P.collar.slice fun φ ↦ cycleValue φ u) :
    P.index hk = pairIndex P.collar.collarSet hk ν :=
  pairIndex_eq_of_framingsAgree P.isSmooth P.isSmooth P.isFraming P.isFraming
    (Agree.refl P) (by simp) hi hk he S₁ S₂ P.exists_functional.choose_spec hν

/-- **The index of a framed filling is determined by the framed collar.** Let `S` be a closed
manifold of dimension `2k - 1`, `k` even, with `Hᵏ⁻¹(S; ℝ) = Hᵏ(S; ℝ) = 0`, for example a homotopy
sphere. Two framed fillings of `S` whose framings agree on the collars have the same index. -/
theorem index_eq_index (P Q : FramedFilling J u V W) (h : P.Agree Q) {i k : ℕ} (hi : i + 1 = k)
    (hk : k + k = d + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S i))
    (S₂ : Subsingleton (AbsH ℝ S k)) : P.index hk = Q.index hk :=
  pairIndex_eq_of_framingsAgree P.isSmooth Q.isSmooth P.isFraming Q.isFraming h (by simp) hi hk he
    S₁ S₂ P.exists_functional.choose_spec Q.exists_functional.choose_spec

omit [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ W] in
/-- A framed filling with a shorter collar. -/
def shrink (P : FramedFilling J u V W) {ε : ℝ} (hε : 0 < ε) (h : ε ≤ P.collar.size) :
    FramedFilling J u V W where
  carrier := P.carrier
  collar := P.collar.shrink hε h
  isSmooth :=
    { dist := P.isSmooth.dist.mono fun _ hx ↦ lt_of_lt_of_le hx h
      proj := P.isSmooth.proj.mono fun _ hx ↦ lt_of_lt_of_le hx h
      param := P.isSmooth.param.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le h⟩ }
  framing := P.framing
  isFraming := P.isFraming
  homMap_slice := by
    have h1 : (P.collar.shrink hε h).slice.Homotopic P.collar.slice :=
      homotopic_param P.collar ⟨half_pos hε, (half_lt_self hε).trans_le h⟩
        ⟨half_pos P.collar.size_pos, half_lt_self P.collar.size_pos⟩ (fun _ ↦ rfl) fun _ ↦ rfl
    rw [homMap_eq_of_homotopic h1, P.homMap_slice]

omit [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ W] in
theorem agree_shrink (P : FramedFilling J u V W) {ε : ℝ} (hε : 0 < ε) (h : ε ≤ P.collar.size) :
    (P.shrink hε h).Agree P :=
  ⟨ε, hε, le_rfl, h, fun _ _ _ _ ↦ rfl⟩

end FramedFilling

end Filling

end TopComb.FramedSurgery
