module

public import TopComb.InvolutionInvariant.TubeSigns
public import TopComb.NormalFieldCuts.TubeIndex
public import TopComb.InvolutionInvariant.SectionGerms

@[expose] public section

/-!
# The functional of a tube is not zero at the points of the base

Let `Y` be the base of a tube of the bundle `ν ⊕ ν`, with a class `Ω` that is locally of the form
`Θ_u ⌣ Θ_w`. The functional `α ↦ ⟨π^*α ⌣ Ω, [N]⟩` is injective on `Hᵈ(Y, Y ∖ y; ℝ)` for each point
`y` of `Y`. The ranks of the bundles and the dimension of `Y` may be zero.
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Units

/-- The product with the unit class. -/
theorem cupPull_absOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    (g : C(X, Y)) {q : ℕ} (h : 0 + q = q) (b : PairH ℝ X A q) :
    cupPull A g h b (absOne Y) = b := by
  rw [absOne, TopCat.singularCohomologyZeroOne_def]
  exact TopPair.pullbackCup_one (TopPair.ofSubset (X := TopCat.of X) A) (TopCat.ofHom g) h b

variable {G₁ G₂ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂] {p q n : ℕ}

omit [FiniteDimensional ℝ G₁] in
/-- The classes of a point. -/
theorem exists_toAbs_eq_smul_absOne (h₀ : ({0}ᶜ : Set G₁) = ∅) {a : PairH ℝ G₁ {0}ᶜ 0}
    (ha : a ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ toAbs _ 0 a = c • absOne G₁ := by
  refine ⟨_, fun hc ↦ ha ?_, eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
    (X := TopCat.of G₁) (0 : G₁) (toAbs _ 0 a)⟩
  refine (bijective_toAbs_of_eq_empty (k := ℝ) h₀ 0).1 ?_
  refine (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
    (X := TopCat.of G₁) (0 : G₁) (toAbs _ 0 a)).trans ?_
  rw [hc, zero_smul, map_zero]

/-- **Products of nonzero classes** of `(G₁, G₁ ∖ 0)` and `(G₂, G₂ ∖ 0)`, for dimensions different
from `1`. -/
theorem timesClass_ne_zero_of_ne_one (h₁ : finrank ℝ G₁ = p) (h₂ : finrank ℝ G₂ = q) (hp : p ≠ 1)
    (hq : q ≠ 1) (h : p + q = n) {a : PairH ℝ G₁ {0}ᶜ p} (ha : a ≠ 0) {b : PairH ℝ G₂ {0}ᶜ q}
    (hb : b ≠ 0) : timesClass h a b ≠ 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp₀
  · have : Subsingleton G₁ := finrank_zero_iff.1 h₁
    obtain rfl : q = n := by omega
    obtain ⟨c, hc, hac⟩ := exists_toAbs_eq_smul_absOne
      (compl_empty_iff.2 (Subsingleton.eq_univ_of_nonempty ⟨0, rfl⟩)) ha
    let j : C(G₂, G₁ × G₂) := (ContinuousMap.const G₂ 0).prodMk (ContinuousMap.id G₂)
    have hj : MapsTo j {0}ᶜ {0}ᶜ := fun v hv h ↦ hv (congrArg Prod.snd h)
    intro h₀
    have h₃ := (pairPull_relCup _ _ _ h a j hj b).symm.trans
      ((congrArg (pairPull j hj q) h₀).trans (map_zero _))
    have h₄ := (relCup_eq_cupPull (f₁ := ContinuousMap.const G₂ (0 : G₁)) isOpen_compl_singleton h a
      isOpen_compl_singleton b).symm.trans h₃
    rw [hac, map_smul, cupPull_absOne] at h₄
    exact smul_ne_zero hc hb h₄
  rcases Nat.eq_zero_or_pos q with rfl | hq₀
  · have : Subsingleton G₂ := finrank_zero_iff.1 h₂
    obtain rfl : p = n := by omega
    have h₀₀ : ({0}ᶜ : Set G₂) = ∅ :=
      compl_empty_iff.2 (Subsingleton.eq_univ_of_nonempty ⟨0, rfl⟩)
    obtain ⟨c, hc, hac⟩ := exists_toAbs_eq_smul_absOne h₀₀ hb
    let j : C(G₁, G₁ × G₂) := (ContinuousMap.id G₁).prodMk (ContinuousMap.const G₁ 0)
    let B : Set G₁ := ∅
    have hj : MapsTo j ({0}ᶜ ∪ B) {0}ᶜ := fun v hv h ↦
      hv.elim (fun hv ↦ hv (congrArg Prod.fst h)) fun hv ↦ hv
    have hB : MapsTo (ContinuousMap.const G₁ (0 : G₂)) B {0}ᶜ := fun _ hx ↦ hx.elim
    intro h₀
    have h₃ := (pairPull_relCup _ _ _ h a j hj b).symm.trans
      ((congrArg (pairPull j hj p) h₀).trans (map_zero _))
    have h₄ := (relCup_eq_unionCup (f₁ := ContinuousMap.id G₁) isOpen_compl_singleton
      isOpen_compl_singleton isOpen_compl_singleton isOpen_empty (mapsTo_id _) hB h _ a
        b).symm.trans h₃
    have h₅ := res_unionCup isOpen_empty (isOpen_compl_singleton (x := (0 : G₁))) (zero_add p)
      (pairPull (ContinuousMap.const G₁ (0 : G₂)) hB 0 b)
      (pairPull (ContinuousMap.id G₁) (mapsTo_id _) p a)
    rw [unionCup_comm isOpen_compl_singleton isOpen_empty h (zero_add p), h₄, map_zero, smul_zero,
      map_zero, toAbs_pairPull, hac, map_smul, absPull_absOne, map_smul, cupPull_absOne] at h₅
    exact smul_ne_zero hc ha ((congrArg _ (pairPull_id _ p a).symm).trans h₅.symm)
  exact timesClass_ne_zero h₁ h₂ (by omega) (by omega) h ha hb

end Units

section Values

variable {V G₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G₁]
  [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁] {ρ : ℝ} {q d n : ℕ}

/-- **The product on a tube over a vector space is not zero.** -/
theorem relCup_tubeCoords_ne_zero {Y : Type} [TopologicalSpace Y] [T2Space Y] {y : Y}
    (hG : finrank ℝ G₁ = d) (hd : d ≠ 1) (hq : q + q ≠ 1)
    {P : C(G₁, V →L[ℝ] V)} (hP : ∀ x v, P x (P x v) = P x v) {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V} (hκj : ∀ v, κ (j v) = P 0 v) (hκ : Injective κ)
    (hPκ : ∀ x, P 0 (κ x) = κ x) (hρ : 0 < ρ) {f : C(G₁, Y)} (hf : IsOpenEmbedding f)
    (hf₀ : f 0 = y) {Λ : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ (q + q)}
    (hΛ : Λ ≠ 0) (h : d + (q + q) = n) {α : PairH ℝ Y {y}ᶜ d} (hα : α ≠ 0)
    {Z : Set (doubleTube P ρ)}
    (hZ₀ : ∀ z : doubleTube P ρ, z.1 ≠ (0, 0, 0) → z ∈ Z)
    (hZ : ∀ z ∈ Z, (f.comp (tubeProj P ρ)) z ∈ ({y}ᶜ : Set Y) ∨
      tubeCoords P ρ j z ∈ ({0}ᶜ : Set _)) :
    relCup (f.comp (tubeProj P ρ)) (tubeCoords P ρ j) isOpen_compl_singleton isOpen_compl_singleton
      hZ h α Λ ≠ 0 := by
  subst hf₀
  let R := EuclideanSpace ℝ (Fin q)
  have hjκ (x) : j (κ x) = x := hκ ((hκj _).trans (hPκ x))
  -- the coordinates of the tube
  let N : Set (G₁ × (R × R)) := {z | ‖P z.1 (κ z.2.1)‖ ^ 2 + ‖P z.1 (κ z.2.2)‖ ^ 2 < ρ ^ 2}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have h₀N : ({0}ᶜ : Set (G₁ × (R × R)))ᶜ ⊆ N := by
    rw [compl_compl, singleton_subset_iff]
    simpa [N] using pow_pos hρ 2
  let s : C(N, doubleTube P ρ) := ⟨fun z ↦ ⟨(z.1.1, P z.1.1 (κ z.1.2.1), P z.1.1 (κ z.1.2.2)),
    hP _ _, hP _ _, z.2⟩, by fun_prop⟩
  have hs : MapsTo s (trace N {0}ᶜ) Z := fun z hz ↦ hZ₀ _ fun h₁ ↦ hz (by
    have h₂ : z.1.1 = 0 := congrArg Prod.fst h₁
    have h₃ : P z.1.1 (κ z.1.2.1) = 0 := congrArg (fun w ↦ w.2.1) h₁
    have h₄ : P z.1.1 (κ z.1.2.2) = 0 := congrArg (fun w ↦ w.2.2) h₁
    rw [h₂, hPκ] at h₃ h₄
    exact Prod.ext h₂ (Prod.ext (hκ (h₃.trans (map_zero κ).symm))
      (hκ (h₄.trans (map_zero κ).symm))))
  have hfm : MapsTo f {0}ᶜ {f 0}ᶜ := mapsTo_compl_singleton hf.injective 0
  have ht : pairPull f hfm d α ≠ 0 := fun h₁ ↦ hα ((bijective_pairPull_of_isOpenEmbedding hf
    isClosed_singleton (singleton_subset_iff.2 ⟨0, rfl⟩) hfm
    (fun z hz h₁ ↦ hz (congrArg f h₁)) d).1 (h₁.trans (map_zero _).symm))
  have hR : finrank ℝ (R × R) = q + q := by rw [finrank_prod, finrank_euclideanSpace_fin]
  have hT := timesClass_ne_zero_of_ne_one hG hR hd hq h ht hΛ
  intro h₀
  refine hT ((bijective_toOpen hN isOpen_compl_singleton h₀N n).1 (Eq.trans ?_ (map_zero _).symm))
  -- the homotopy from the coordinates to the identity
  let H₁ : (f.comp (ContinuousMap.fst.comp (inclMap N))).Homotopy
      ((f.comp (tubeProj P ρ)).comp s) := .refl _
  let H₂ : (ContinuousMap.snd.comp (inclMap N) : C(N, R × R)).Homotopy
      ((tubeCoords P ρ j).comp s) :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2.1.2 +
        (p.1 : ℝ) • (j (P p.2.1.1 (κ p.2.1.2.1)), j (P p.2.1.1 (κ p.2.1.2.2)))
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp [tubeCoords, s] }
  have h₁ (t) (z : N) (hz : z ∈ trace N {0}ᶜ) :
      H₁ (t, z) ∈ ({f 0}ᶜ : Set Y) ∨ H₂ (t, z) ∈ ({0}ᶜ : Set (R × R)) := by
    by_contra! h₂
    have h₃ : z.1.1 = 0 := hf.injective (not_not.1 h₂.1)
    have h₄ : (1 - (t : ℝ)) • z.1.2 +
      (t : ℝ) • (j (P z.1.1 (κ z.1.2.1)), j (P z.1.1 (κ z.1.2.2))) = 0 := not_not.1 h₂.2
    rw [h₃, hPκ, hPκ, hjκ, hjκ, ← add_smul, sub_add_cancel, one_smul] at h₄
    exact hz (Prod.ext h₃ h₄)
  refine (pairPull_relCup _ _ _ h _ (inclMap N) (mapsTo_inclMap _ _) Λ).trans ?_
  refine (relCup_pairPull_left isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
    f hfm _ h α Λ).trans ?_
  refine (relCup_eq_of_homotopy _ _ _ h α H₁ H₂ h₁ (fun z hz ↦ hZ _ (hs hz)) Λ).trans ?_
  exact (pairPull_relCup _ _ hZ h α s hs Λ).symm.trans ((congrArg _ h₀).trans (map_zero _))

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [FiniteDimensional ℝ V] {Y : Set X}
  {Z : Set V} [CompactSpace Z] [ChartedSpace G₁ Z] {P : C(Z, V →L[ℝ] V)}
  [ChartedSpace E (doubleTube P ρ)] {ι : C(doubleTube P ρ, X)} {r : ℕ}

variable (G₁) in
include G₁ in
/-- **The functional of a tube is not zero on the classes of a point** `y` of the base. -/
theorem orientedFunctional_toAbs_ne_zero (hG : finrank ℝ G₁ = d) (hd : d ≠ 1) (hq : q ≠ 1)
    (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι) (hρ : 0 < ρ)
    (hι₀ : ∀ (z : Z) (hz : (z, 0, 0) ∈ doubleTube P ρ), ι ⟨_, hz⟩ = e₀ z)
    (hP : ∀ z v, P z (P z v) = P z v) (hPq : ∀ z, finrank ℝ (P z : V →ₗ[ℝ] V).range = q)
    (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1)
    (hr : finrank ℝ (EuclideanSpace ℝ (Fin q)) = r)
    {Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) (r + r)}
    (hΩ : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∃ Θ : PairH ℝ (imageBundle (P.comp (inclMap U))) (imageBundleCompl (P.comp (inclMap U))) r,
        IsNonzeroOnFibres (EuclideanSpace ℝ (Fin q)) Θ ∧
          pairPull (tubeMap P ρ (inclMap U)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ)
    (h : d + (r + r) = n + 1) (y : Y) {α : PairH ℝ Y {y}ᶜ d} (hα : α ≠ 0) :
    orientedFunctional (o.comap hι) hn hρ Ω h (absPull (e₀ : C(Z, Y)) d (toAbs _ d α)) ≠ 0 := by
  obtain rfl : q = r := finrank_euclideanSpace_fin.symm.trans hr
  obtain ⟨j, κ, U, hκj, hκ, hPκ, hU, hzU, hUj⟩ :=
    exists_fibre_coordinates P (e₀.symm y) (hP _) (hPq _)
  obtain ⟨U₁, hU₁, hyU₁, Θ, hΘ, hΩΘ⟩ := hΩ (e₀.symm y)
  obtain ⟨i, Θ₀, hm, hi, hi₀, -, hΘ₀, hΩ'⟩ :=
    exists_pairPull_tubeMap_eq G₁ hP hκj hκ hPκ hU hzU hUj Ω hU₁ hyU₁ hΘ hΩΘ
  have hz₀ : (e₀.symm y, 0, 0) ∈ doubleTube P ρ :=
    ⟨map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩
  obtain ⟨β, hι', hZ, hβ, hval⟩ := exists_pointFunctional_eq e₀ hι hρ y hz₀
    ((hι₀ _ _).trans (congrArg _ (e₀.apply_symm_apply y))) o hn Ω h α
  rw [hval]
  refine (isOrientationFamily_pointFunctional o hn).ne_zero _ _ fun hβ₀ ↦ ?_
  let A' : Set (doubleTube (P.comp i) ρ) := {z | z.1 ≠ (0, 0, 0)}
  have hA : MapsTo (tubeMap P ρ i) A' {⟨_, hz₀⟩}ᶜ := fun z hz h₁ ↦ hz (by
    have h₂ : (i z.1.1, z.1.2.1, z.1.2.2) = (e₀.symm y, 0, 0) := congrArg Subtype.val h₁
    have h₃ : (z.1.2.1, z.1.2.2) = ((0, 0) : V × V) := congrArg (fun w ↦ w.2) h₂
    exact Prod.ext (hi.injective ((congrArg Prod.fst h₂).trans hi₀.symm)) h₃)
  have hZ' (z) (hz : z ∈ A') : e₀ (i z.1.1) ∈ ({y}ᶜ : Set Y) ∨ z ∈ tubeCompl (P.comp i) ρ :=
    hZ _ (hA hz)
  have h₁ := pairPull_tubeMap_relCup (f := (e₀ : C(Z, Y))) hm hΩ' hA hZ hZ' h α
  rw [← hβ, hβ₀, map_zero, map_zero] at h₁
  have hPi (v) : (P.comp i) 0 v = P (e₀.symm y) v := by rw [← hi₀]; rfl
  refine relCup_tubeCoords_ne_zero (P := P.comp i) (f := (e₀ : C(Z, Y)).comp i) hG hd (by omega)
    (fun x v ↦ hP _ v) (fun v ↦ (hκj v).trans (hPi v).symm) hκ
    (fun x ↦ (hPi _).trans (hPκ x)) hρ (e₀.isOpenEmbedding.comp hi)
    ((congrArg e₀ hi₀).trans (e₀.apply_symm_apply y))
    (timesClass_ne_zero_of_ne_one finrank_euclideanSpace_fin finrank_euclideanSpace_fin hq hq rfl
      hΘ₀ hΘ₀) h hα (fun z hz ↦ hz) (fun z hz ↦ (hZ' z hz).imp_right fun h ↦ hm h) h₁.symm

/-- Nonvanishing on the classes of the points is kept by homeomorphisms. -/
theorem absPull_toAbs_ne_zero {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T1Space B]
    (e : A ≃ₜ B) {φ : AbsH ℝ A d →ₗ[ℝ] ℝ}
    (hφ : ∀ (y : A) (α : PairH ℝ A {y}ᶜ d), α ≠ 0 → φ (toAbs _ d α) ≠ 0) (y : B)
    {α : PairH ℝ B {y}ᶜ d} (hα : α ≠ 0) : φ (absPull (e : C(A, B)) d (toAbs _ d α)) ≠ 0 := by
  obtain ⟨y, rfl⟩ := e.surjective y
  have hm : MapsTo (e : C(A, B)) {y}ᶜ {e y}ᶜ := fun x hx h ↦ hx (e.injective h)
  rw [← toAbs_pairPull (e : C(A, B)) hm]
  refine hφ y _ fun h ↦ hα ((bijective_pairPull_of_isOpenEmbedding e.isOpenEmbedding
    isClosed_singleton (singleton_subset_iff.2 ⟨y, rfl⟩) hm (fun x hx h ↦ hx (congrArg e h)) d).1
      (h.trans (map_zero _).symm))

end Values

end TopComb.InvolutionInvariant
