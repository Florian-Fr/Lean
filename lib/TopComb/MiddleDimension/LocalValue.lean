module

public import TopComb.MiddleDimension.SquareFormula
public import TopComb.CircleBoundaryIndex.CollarCohomology

@[expose] public section

/-!
# Values of classes on local generators

* `TopComb.MiddleDimension.exists_pairEval_eq`: every homomorphism `Hₙ₊₁(X, A; ℤ) → k` is the
  evaluation of a class of `Hⁿ⁺¹(X, A; k)`;
* `TopComb.MiddleDimension.exists_pairEval_ne_zero`: a generator of the local homology of a manifold
  has a nonzero value mod 2;
* `TopComb.MiddleDimension.exists_pairEval_slice_ne`: a class of the complement of an embedded
  sphere in `X × ℝ` that has different values on the slices below and above a point of the sphere.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology TopologicalSpace Metric Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.FramedSurgery

namespace TopComb.MiddleDimension

section Kronecker

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}

theorem surjective_pairKronecker (I : Linear ℤ (ModuleCat.{0} ℤ)) (n : ℕ) :
    Function.Surjective ((TopPair.ofSubset (X := TopCat.of X) A).singularKronecker
      (R := intObj) (M := intCoeff k) ℤ n) := by
  obtain rfl := (linear_int_eq I).trans (linear_int_eq Linear.preadditiveIntLinear).symm
  rw [TopPair.singularKronecker_def]
  exact fun g ↦ ⟨TauCeti.ChainComplex.kroneckerSection ℤ _ _ n g,
    TauCeti.ChainComplex.kronecker_kroneckerSection (k := ℤ) n g⟩

/-- **Every homomorphism `Hₙ₊₁(X, A; ℤ) → k` is the evaluation of a class of
`Hⁿ⁺¹(X, A; k)`.** -/
theorem exists_pairEval_eq (l : PairHomology X A (n + 1) →+ k) :
    ∃ a : PairH k X A (n + 1), ∀ w, pairEval w a = l w := by
  let g : PairHomology X A (n + 1) ⟶ intCoeff k :=
    ModuleCat.ofHom { l with map_smul' := map_intCast_smul l ℤ ℤ }
  obtain ⟨α, hα⟩ := surjective_pairKronecker inferInstance (X := X) (A := A) (k := k) (n + 1) g
  obtain ⟨φ, hφ⟩ := exists_relRepresentsInt α
  obtain ⟨a, ha⟩ := hφ.isCocycle.exists_relRepresents (k := k) (M := ModuleCat.of k k)
    hφ.vanishesOn
  exact ⟨a, fun w ↦ (pairEval_eq_kronecker ha hφ w).trans
    (congrArg (fun F : PairHomology X A (n + 1) ⟶ intCoeff k ↦ F w) hα)⟩

/-- **A generator of the local homology has value one** on a class mod 2. -/
theorem exists_pairEval_ne_zero {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [T1Space X] [ChartedSpace G X] (hG : finrank ℝ G = n + 1) {x : X}
    {w : PairHomology X {x}ᶜ (n + 1)} (hw : IsLocalOrientation x (n + 1) w) :
    ∃ a : PairH (ZMod 2) X {x}ᶜ (n + 1), pairEval w a ≠ 0 := by
  let e : PairHomology X {x}ᶜ (n + 1) ≅ intObj :=
    eqToIso (by rw [← hG]) ≪≫ singularHomologyComplSingletonFinrankIso intObj
      (chartAt G x) (mem_chart_source G x)
  let l : PairHomology X {x}ᶜ (n + 1) →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp
    ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap.comp e.hom.hom).toAddMonoidHom
  obtain ⟨a, ha⟩ := exists_pairEval_eq l
  refine ⟨a, fun h0 ↦ ?_⟩
  obtain ⟨c, hc⟩ := (isLocalOrientation_iff x (n + 1) w).1 hw (e.inv ⟨1⟩)
  have h1 : l (e.inv ⟨1⟩) = 1 := by
    change ((e.hom (e.inv ⟨1⟩)).down : ZMod 2) = 1
    rw [Iso.inv_hom_id_apply]
    exact Int.cast_one
  rw [← hc, map_zsmul, ← ha, h0, smul_zero] at h1
  exact zero_ne_one h1

/-- The relative cohomology of `(X, X)` vanishes. -/
theorem pairH_univ_eq_zero (a : PairH k X univ (n + 1)) : a = 0 := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  have h0 : φ = 0 := by
    funext σ
    obtain ⟨τ, rfl⟩ : ∃ τ, push (inclusionOf (X := TopCat.of X) univ) τ = σ :=
      ⟨push (TopCat.ofHom ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩) σ, by
        rw [push_push']
        rfl⟩
    exact hφ.vanishesOn τ
  refine hφ.eq_zero_iff.2 ⟨0, fun _ ↦ rfl, ?_⟩
  rw [h0]
  funext σ
  simp [coboundary]

end Kronecker

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
  [ChartedSpace E (X × ℝ)] {n : ℕ}
  {φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ}
  (h : IsSphereTube (E := E) φ) {A : Set X}

/-- **A class with different values on the two slices.** Let `(x₀, t₀)` be a point of the core,
`x₀ ∉ A` and `t < t₀ < s`. If a class `c ∈ Hʲ(X, X ∖ x₀; k)` has a nonzero value on
`w ∈ Hⱼ(X, A; ℤ)`, there is a class of the complement of the core whose values on the two slices of
`w` are different. -/
theorem exists_pairEval_slice_ne {k : Type} [CommRing k] {j : ℕ} {z : X × ℝ} (hz : z ∉ h.compl)
    (hzA : z.1 ∉ A) {s t : ℝ} (hs : ∀ p, (φ p).2 ≠ s)
    (ht : ∀ p, (φ p).2 ≠ t) (hzs : z.2 < s) (hzt : t < z.2) (w : PairHomology X A (j + 1))
    (hx : MapsTo (ContinuousMap.id X) A {z.1}ᶜ) (c : PairH k X {z.1}ᶜ (j + 1))
    (hc : pairEval (pairPush (ContinuousMap.id X) hx (j + 1) w) c ≠ 0) :
    ∃ e : PairH k h.compl (over h A) (j + 1),
      pairEval w (pairPull (slice h s hs) (mapsTo_slice h hs) (j + 1) e) ≠
        pairEval w (pairPull (slice h t ht) (mapsTo_slice h ht) (j + 1) e) := by
  let V : Set h.compl := {u | u.1.1 ≠ z.1 ∨ u.1.2 < z.2}
  let V' : Set h.compl := {u | u.1.1 ≠ z.1 ∨ z.2 < u.1.2}
  have hV : IsOpen V := (isOpen_ne_fun (proj h).continuous continuous_const).union
    (isOpen_lt (continuous_snd.comp h.val.continuous) continuous_const)
  have hV' : IsOpen V' := (isOpen_ne_fun (proj h).continuous continuous_const).union
    (isOpen_lt continuous_const (continuous_snd.comp h.val.continuous))
  let i : C(V', h.compl) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : C(V', X) := (proj h).comp i
  have hq : MapsTo q {v | i v ∈ V} {z.1}ᶜ := by
    rintro ⟨v, hv'⟩ hv h0
    rcases hv with hv | hv
    · exact hv h0
    · exact hv'.elim (fun h1 ↦ h1 h0) fun h1 ↦ (hv.trans h1).false
  obtain ⟨ê, hê⟩ := (bijective_pairPull_of_union (k := k) (e := i) hV'.isOpenEmbedding_subtypeVal
    hV (fun u ↦ by
      by_contra! h0
      have h1 : u ∉ V' := fun h2 ↦ h0.1 ⟨⟨u, h2⟩, rfl⟩
      have h2 : u.1.1 = z.1 := by_contra fun h3 ↦ h1 (.inl h3)
      have h3 : u.1.2 = z.2 := le_antisymm (not_lt.1 fun h4 ↦ h1 (.inr h4))
        (not_lt.1 fun h4 ↦ h0.2 (.inr h4))
      exact hz (Prod.ext h2 h3 ▸ u.2)) (A := {v | i v ∈ V}) (fun _ ↦ Iff.rfl) (j + 1)).2
        (pairPull q hq (j + 1) c)
  have hAV : MapsTo (ContinuousMap.id h.compl) (over h A) V :=
    fun u hu ↦ .inl fun h0 ↦ hzA (h0 ▸ hu)
  refine ⟨pairPull (ContinuousMap.id _) hAV (j + 1) ê, ?_⟩
  have h1 : pairPull (slice h s hs) (mapsTo_slice h hs) (j + 1)
      (pairPull (ContinuousMap.id _) hAV (j + 1) ê) =
        pairPull (ContinuousMap.id X) hx (j + 1) c := by
    let l : C(X, V') := ⟨fun x ↦ ⟨slice h s hs x, .inr hzs⟩, by fun_prop⟩
    have hl : MapsTo l A {v | i v ∈ V} := fun x hx ↦ hAV hx
    have h2 := (pairPull_pairPull l hl i (C := V) (fun _ hv ↦ hv) (j + 1) ê).symm.trans
      ((congrArg (pairPull l hl (j + 1)) hê).trans (pairPull_pairPull l hl q hq (j + 1) c))
    exact (pairPull_pairPull _ _ _ hAV (j + 1) ê).trans h2
  have h2 : pairPull (slice h t ht) (mapsTo_slice h ht) (j + 1)
      (pairPull (ContinuousMap.id _) hAV (j + 1) ê) = 0 := by
    have h3 : MapsTo (slice h t ht) univ V := fun x _ ↦ .inr hzt
    have h4 := pairH_univ_eq_zero (pairPull (slice h t ht) h3 (j + 1) ê)
    have h5 := pairPull_pairPull (ContinuousMap.id X) (mapsTo_univ _ A) _ h3 (j + 1) ê
    rw [h4, map_zero] at h5
    exact (pairPull_pairPull _ _ _ hAV (j + 1) ê).trans h5.symm
  rw [h1, h2, map_zero, pairEval_pairPull]
  exact hc

end TopComb.MiddleDimension
