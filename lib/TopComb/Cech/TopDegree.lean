module

public import TopComb.Cech.TopDegreeBalls
public import TopComb.Cech.ManifoldFinitistic
public import TopComb.TransformationGroups.OnePointAction
public import TopComb.Cech.EuclideanSpheres

@[expose] public section

/-!
# Top-degree Čech cohomology of open subsets of `ℝⁿ`

Bredon, *Introduction to Compact Transformation Groups*, Section III.9, pp. 154–158, uses the
top-degree Čech cohomology of the one-point compactification `W⁺` of a manifold relative to the
point at infinity. This file treats a connected open set `W` of `ℝⁿ`, with `X = W⁺`, `A = {∞}`
and any coefficient module `M`.

* `Cech.iSup_ballImage_eq_top`: in a proper metric space `Z`, if `Ȟⁿ⁺¹(W⁺, C; M) = 0` for all
  `C`, then `Ȟⁿ(W⁺, ∞; M)` is the sum of the images of the groups `Ȟⁿ(W⁺, W⁺ − B(c, r); M)` of
  the balls with `B̄(c, r) ⊆ W`: by tautness a class comes from `Ȟⁿ(W⁺, N)` for a closed
  neighbourhood `N` of `∞`, the compact set `W⁺ − N` lies in finitely many balls, and the relative
  Mayer–Vietoris sequence is onto in degree `n` (`Cech.range_restrictMap_inter_le`).
* `Cech.coveringDimLE_onePoint_euclidean`, `Cech.subsingleton_cohomology_onePoint_euclidean`:
  for `W ⊆ ℝⁿ` open, `W⁺` has covering dimension at most `n`, so `Ȟⁱ(W⁺, C; M) = 0` for `i > n`
  and every `C ⊆ W⁺`.
-/

noncomputable section

open Set CategoryTheory Limits Metric Topology
open scoped OnePoint

namespace TopComb.Cech

universe u v

open GCovering

section Surjective

variable {Z : Type u} [MetricSpace Z] [ProperSpace Z] {W : Set Z} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [MetricSpace Z] [ProperSpace Z] in
/-- `∞` lies outside the trace of every set on `W⁺`. -/
theorem singleton_infty_subset_compl_onePointTrace (W S : Set Z) :
    ({∞} : Set (OnePoint W)) ⊆ (onePointTrace W S)ᶜ := by
  rintro _ rfl
  exact infty_notMem_onePointTrace

variable (W) in
/-- **The image of a ball**: the image of the restriction
`Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(W⁺, ∞; M)`. -/
abbrev ballImage (c : Z) (r : ℝ) : Submodule R (cohomology PUnit.{1} (OnePoint W) {∞} M n) :=
  LinearMap.range (restrictMap M n (singleton_infty_subset_compl_onePointTrace W (ball c r))).hom

/-- **Images of finite unions of balls**: if `Ȟⁿ⁺¹(W⁺, C; M) = 0` for all `C`, the image of
`Ȟⁿ(W⁺, W⁺ − ⋃ᵢ B(cᵢ, rᵢ); M) → Ȟⁿ(W⁺, ∞; M)` lies in the sum of the images of the balls. -/
theorem range_restrictMap_biUnion_le (hW : IsOpen W)
    (hvan : ∀ C : Set (OnePoint W), Subsingleton (cohomology PUnit.{1} (OnePoint W) C M (n + 1)))
    (t : Finset (Z × ℝ)) :
    ∀ h : ({∞} : Set (OnePoint W)) ⊆ (⋃ b ∈ t, onePointTrace W (ball b.1 b.2))ᶜ,
      LinearMap.range (restrictMap M n h).hom ≤ ⨆ b ∈ t, ballImage W M n b.1 b.2 := by
  classical
  have := hW.locallyCompactSpace
  induction t using Finset.induction_on with
  | empty =>
    intro h
    have : Subsingleton (cohomology PUnit.{1} (OnePoint W)
        (⋃ b ∈ (∅ : Finset (Z × ℝ)), onePointTrace W (ball b.1 b.2))ᶜ M n) :=
      subsingleton_cohomology_of_eq_univ (by simp) .rel M n
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact zero_mem _
  | insert a t ha ih =>
    have e : (⋃ b ∈ insert a t, onePointTrace W (ball b.1 b.2))ᶜ =
        (onePointTrace W (ball a.1 a.2))ᶜ ∩ (⋃ b ∈ t, onePointTrace W (ball b.1 b.2))ᶜ := by
      rw [Finset.set_biUnion_insert, compl_union]
    rw [e]
    intro h
    have h₂ : ({∞} : Set (OnePoint W)) ⊆ (⋃ b ∈ t, onePointTrace W (ball b.1 b.2))ᶜ :=
      h.trans inter_subset_right
    have hF₂ : IsClosed (⋃ b ∈ t, onePointTrace W (ball b.1 b.2))ᶜ :=
      (isOpen_biUnion fun b _ => isOpen_onePointTrace isOpen_ball).isClosed_compl
    refine (range_restrictMap_inter_le M (isOpen_onePointTrace isOpen_ball).isClosed_compl hF₂
      (singleton_infty_subset_compl_onePointTrace W (ball a.1 a.2)) h₂ n (hvan _)).trans
      (sup_le ?_ ((ih h₂).trans ?_))
    · rw [Finset.iSup_insert]
      exact le_sup_left
    · rw [Finset.iSup_insert]
      exact le_sup_right

/-- **Every class of `Ȟⁿ(W⁺, ∞)` comes from balls** (Bredon, p. 156, for open subsets of a
proper metric space): if `Ȟⁿ⁺¹(W⁺, C; M) = 0` for every `C ⊆ W⁺`, then `Ȟⁿ(W⁺, ∞; M)` is the sum
of the images of the restrictions `Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(W⁺, ∞; M)` over the balls with
`r > 0` and `B̄(c, r) ⊆ W`. -/
theorem iSup_ballImage_eq_top (hW : IsOpen W)
    (hvan : ∀ C : Set (OnePoint W), Subsingleton (cohomology PUnit.{1} (OnePoint W) C M (n + 1))) :
    ⨆ (b : Z × ℝ) (_ : 0 < b.2 ∧ closedBall b.1 b.2 ⊆ W), ballImage W M n b.1 b.2 = ⊤ := by
  classical
  have := hW.locallyCompactSpace
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨N, ⟨-, hN⟩, y, rfl⟩ :=
    (tautSystem_id ({∞} : Set (OnePoint W))).exists_restrictMap_eq M n x
  obtain ⟨U, hUN, hUo, hUi⟩ := mem_nhds_iff.1 (mem_nhdsSet_iff_forall.1 hN OnePoint.infty rfl)
  obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hUi).1 hUo
  set K : Set Z := (↑) '' ((↑) ⁻¹' U : Set W)ᶜ with hKdef
  have hKc : IsCompact K := hK.image continuous_subtype_val
  have hKW : K ⊆ W := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hrad : ∀ z ∈ K, ∃ r, 0 < r ∧ closedBall z r ⊆ W := fun z hz => by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z (hKW hz)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεW⟩
  choose! ρ hρ using hrad
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover (fun z => ball z (ρ z))
    (fun z hz => ball_mem_nhds z (hρ z hz).1)
  set t' : Finset (Z × ℝ) := t.image fun z => (z, ρ z)
  set F : Set (OnePoint W) := (⋃ b ∈ t', onePointTrace W (ball b.1 b.2))ᶜ
  have hFN : F ⊆ N := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact hUN hUi
    | coe w =>
      refine hUN (by_contra fun hwU => hz ?_)
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hcov ⟨w, hwU, rfl⟩)
      exact mem_iUnion₂.2 ⟨(z, ρ z), Finset.mem_image_of_mem _ hz, mem_onePointTrace.2 hwz⟩
  have hiF : ({∞} : Set (OnePoint W)) ⊆ F := by
    rintro _ rfl
    simp only [F, mem_compl_iff, mem_iUnion, not_exists]
    exact fun _ _ => infty_notMem_onePointTrace
  have hx : (restrictMap M n (subset_of_mem_nhdsSet hN)).hom y ∈
      LinearMap.range (restrictMap M n hiF).hom :=
    ⟨(restrictMap M n hFN).hom y, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp M n hiF hFN (subset_of_mem_nhdsSet hN))) y⟩
  refine (range_restrictMap_biUnion_le M n hW hvan t' hiF).trans (iSup₂_le fun b hb => ?_) hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
  exact le_iSup₂_of_le (f := fun (b : Z × ℝ) (_ : 0 < b.2 ∧ closedBall b.1 b.2 ⊆ W) =>
    ballImage W M n b.1 b.2) (z, ρ z) (hρ z (htK z hz)) le_rfl

end Surjective

section Balls

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {W : Set V}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

omit [NormedSpace ℝ V] [ProperSpace V] in
/-- `Cech.onePointRestrict W` is a map of pairs `(V⁺, V⁺ − B(c, r)) → (W⁺, W⁺ − B(c, r))`. -/
theorem onePointBallCompl_subset_preimage_onePointRestrict (W : Set V) (c : V) (r : ℝ) :
    onePointBallCompl c r ⊆ onePointRestrict W ⁻¹' (onePointTrace W (ball c r))ᶜ :=
  compl_image_subset_preimage_onePointRestrict W (ball c r)

omit [NormedSpace ℝ V] in
/-- **Balls in `W⁺` and in `V⁺`**: for a closed ball `B̄(c, r) ⊆ W`, the map
`Ȟⁱ(W⁺, W⁺ − B(c, r); M) → Ȟⁱ(V⁺, V⁺ − B(c, r); M)` of the collapse `V⁺ → W⁺` is bijective
(`Cech.bijective_cohomologyMap_onePointRestrict`). -/
theorem bijective_cohomologyMap_onePointRestrict_ballCompl (hW : IsOpen W) {c : V} {r : ℝ}
    (hB : closedBall c r ⊆ W) :
    Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hW)
      (punit_equivariant _) (onePointBallCompl_subset_preimage_onePointRestrict W c r)).hom :=
  bijective_cohomologyMap_onePointRestrict M i hW hB

omit [NormedSpace ℝ V] [ProperSpace V] in
/-- **The square of the collapse `V⁺ → W⁺`**: the map of `Cech.onePointRestrict W` commutes with
the restrictions from the complements of a ball to `∞`. -/
theorem cohomologyMap_onePointRestrict_restrictMap (hW : IsOpen W) (c : V) (r : ℝ)
    (x : cohomology PUnit.{1} (OnePoint W) (onePointTrace W (ball c r))ᶜ M i) :
    (cohomologyMap .rel M i (continuous_onePointRestrict hW) (punit_equivariant _)
        (singleton_infty_subset_preimage_onePointRestrict W)).hom
        ((restrictMap M i (singleton_infty_subset_compl_onePointTrace W (ball c r))).hom x) =
      (restrictMap M i (singleton_infty_subset_onePointBallCompl c r)).hom
        ((cohomologyMap .rel M i (continuous_onePointRestrict hW) (punit_equivariant _)
          (onePointBallCompl_subset_preimage_onePointRestrict W c r)).hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyMapOfSubset
    (G := PUnit.{1}) (k := .rel) (M := M) (n := i) (continuous_onePointRestrict hW)
    (punit_equivariant _) (hBA := singleton_infty_subset_onePointBallCompl c r)
    (hBA' := singleton_infty_subset_compl_onePointTrace W (ball c r))
    (onePointBallCompl_subset_preimage_onePointRestrict W c r)
    (singleton_infty_subset_preimage_onePointRestrict W))) x).symm

/-- **Balls in `W⁺`, injectivity** (Bredon, p. 156, proof of Theorem III.9.4): for an open set
`W` of a finite-dimensional real normed space `V` and a closed ball `B̄(c, r) ⊆ W`, `r > 0`, the
restriction `Ȟⁱ(W⁺, W⁺ − B(c, r); M) → Ȟⁱ(W⁺, ∞; M)` is injective in every degree: followed by the
map to `Ȟⁱ(V⁺, ∞; M)` of the collapse `V⁺ → W⁺` it is bijective. -/
theorem injective_restrictMap_onePointTrace (hW : IsOpen W) {c : V} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ W) :
    Function.Injective
      (restrictMap M i (singleton_infty_subset_compl_onePointTrace W (ball c r))).hom := by
  have h := (bijective_restrictMap_onePointBallCompl M c hr i).comp
    (bijective_cohomologyMap_onePointRestrict_ballCompl M i hW hB)
  have e : ⇑(restrictMap M i (singleton_infty_subset_onePointBallCompl c r)).hom ∘
      ⇑(cohomologyMap .rel M i (continuous_onePointRestrict hW) (punit_equivariant _)
        (onePointBallCompl_subset_preimage_onePointRestrict W c r)).hom =
      ⇑(cohomologyMap .rel M i (continuous_onePointRestrict hW) (punit_equivariant _)
        (singleton_infty_subset_preimage_onePointRestrict W)).hom ∘
      ⇑(restrictMap M i (singleton_infty_subset_compl_onePointTrace W (ball c r))).hom :=
    funext fun x => (cohomologyMap_onePointRestrict_restrictMap M i hW c r x).symm
  rw [e] at h
  exact h.1.of_comp

/-- **Nested balls in `W⁺`**: for closed balls `B̄(c', r') ⊆ W`, `B̄(c, r) ⊆ W` with
`B(c', r') ⊆ B(c, r)` and `r, r' > 0`, the restriction
`Ȟⁱ(W⁺, W⁺ − B(c', r'); M) → Ȟⁱ(W⁺, W⁺ − B(c, r); M)` is bijective. -/
theorem bijective_restrictMap_onePointTrace_of_subset (hW : IsOpen W) {c c' : V} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hB : closedBall c r ⊆ W) (hB' : closedBall c' r' ⊆ W)
    (h : ball c' r' ⊆ ball c r) :
    Function.Bijective (restrictMap M i (compl_subset_compl.2 (image_mono (preimage_mono h)) :
      (onePointTrace W (ball c r))ᶜ ⊆ (onePointTrace W (ball c' r'))ᶜ)).hom := by
  have e := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := i) (continuous_onePointRestrict hW) (punit_equivariant _)
    (hBA := onePointBallCompl_mono h)
    (hBA' := (compl_subset_compl.2 (image_mono (preimage_mono h)) :
      (onePointTrace W (ball c r))ᶜ ⊆ (onePointTrace W (ball c' r'))ᶜ))
    (onePointBallCompl_subset_preimage_onePointRestrict W c' r')
    (onePointBallCompl_subset_preimage_onePointRestrict W c r)
  have hb := (bijective_restrictMap_onePointBallCompl_of_subset M hr' hr h i).comp
    (bijective_cohomologyMap_onePointRestrict_ballCompl M i hW hB')
  refine (Function.Bijective.of_comp_iff'
    (bijective_cohomologyMap_onePointRestrict_ballCompl M i hW hB) _).1 ?_
  convert hb using 1
  funext x
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x).symm

end Balls

section Connected

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {W : Set V}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **Nested balls have the same image** in `Ȟⁱ(W⁺, ∞; M)`. -/
theorem ballImage_eq_of_subset (hW : IsOpen W) {c c' : V} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hB : closedBall c r ⊆ W) (hB' : closedBall c' r' ⊆ W)
    (h : ball c' r' ⊆ ball c r) : ballImage W M i c' r' = ballImage W M i c r := by
  have hc := restrictMap_comp M i (singleton_infty_subset_compl_onePointTrace W (ball c r))
    (compl_subset_compl.2 (image_mono (preimage_mono h)) :
      (onePointTrace W (ball c r))ᶜ ⊆ (onePointTrace W (ball c' r'))ᶜ)
    (singleton_infty_subset_compl_onePointTrace W (ball c' r'))
  rw [ballImage, ballImage, ← hc, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2
    (bijective_restrictMap_onePointTrace_of_subset M i hW hr hr' hB hB' h).2

/-- **Overlapping balls have the same image** in `Ȟⁱ(W⁺, ∞; M)`: if the centre of `B̄(c', r')`
lies in `B(c, r)`, both images are that of a small ball around `c'` in `B(c, r) ∩ B(c', r')`. -/
theorem ballImage_eq_of_mem (hW : IsOpen W) {c c' : V} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hB : closedBall c r ⊆ W) (hB' : closedBall c' r' ⊆ W) (hc' : c' ∈ ball c r) :
    ballImage W M i c' r' = ballImage W M i c r := by
  have hd : dist c' c < r := hc'
  have hm : 0 < min r' (r - dist c' c) := lt_min hr' (sub_pos.2 hd)
  set s := min r' (r - dist c' c) / 2 with hs
  have hs0 : 0 < s := half_pos hm
  have hs₁ : s ≤ r' := (half_lt_self hm).le.trans (min_le_left _ _)
  have hs₂ : s + dist c' c ≤ r := by
    have := (half_lt_self hm).le.trans (min_le_right r' (r - dist c' c))
    linarith
  have hBs : closedBall c' s ⊆ W := (closedBall_subset_closedBall hs₁).trans hB'
  rw [← ballImage_eq_of_subset M i hW hr' hs0 hB' hBs (ball_subset_ball hs₁),
    ballImage_eq_of_subset M i hW hr hs0 hB hBs (ball_subset_ball' hs₂)]

/-- **All balls of a connected open set have the same image** (Bredon, p. 156, proof of Theorem
III.9.4): for a preconnected open set `W` and closed balls `B̄(c, r)`, `B̄(c', r')` in `W` with
`r, r' > 0`, the images of `Ȟⁱ(W⁺, W⁺ − B(c, r); M)` and `Ȟⁱ(W⁺, W⁺ − B(c', r'); M)` in
`Ȟⁱ(W⁺, ∞; M)` coincide: the image of the balls centred at a point of `W` is locally constant. -/
theorem ballImage_eq (hW : IsOpen W) (hWc : _root_.IsPreconnected W) {c c' : V} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hB : closedBall c r ⊆ W) (hB' : closedBall c' r' ⊆ W) :
    ballImage W M i c r = ballImage W M i c' r' := by
  have hρ : ∀ w : W, ∃ s, 0 < s ∧ closedBall (w : V) s ⊆ W := fun w => by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW w w.2
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεW⟩
  choose ρ hρ0 hρW using hρ
  let f : W → Submodule R (cohomology PUnit.{1} (OnePoint W) {∞} M i) := fun w =>
    ballImage W M i w (ρ w)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun w => ?_
    have hev : ∀ᶠ w' : W in 𝓝 w, (w' : V) ∈ ball (w : V) (ρ w) :=
      continuous_subtype_val.continuousAt.eventually (ball_mem_nhds _ (hρ0 w))
    filter_upwards [hev] with w' hw'
    exact ballImage_eq_of_mem M i hW (hρ0 w) (hρ0 w') (hρW w) (hρW w') hw'
  have := isPreconnected_iff_preconnectedSpace.1 hWc
  have hcW : c ∈ W := hB (mem_closedBall_self hr.le)
  have hc'W : c' ∈ W := hB' (mem_closedBall_self hr'.le)
  calc ballImage W M i c r = f ⟨c, hcW⟩ :=
        (ballImage_eq_of_mem M i hW hr (hρ0 _) hB (hρW _) (mem_ball_self hr)).symm
    _ = f ⟨c', hc'W⟩ := hf.apply_eq_of_preconnectedSpace _ _
    _ = ballImage W M i c' r' :=
        ballImage_eq_of_mem M i hW hr' (hρ0 _) hB' (hρW _) (mem_ball_self hr')

end Connected

section Euclidean

variable {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {R : Type v} [CommRing R]

/-- **The one-point compactification of an open subset of `ℝⁿ` has covering dimension at most
`n`.** -/
theorem coveringDimLE_onePoint_euclidean (hW : IsOpen W) : CoveringDimLE (OnePoint W) n := by
  have := hW.locallyCompactSpace
  have hd : coveringDim W ≤ n :=
    (coveringDim_subtype_le W).trans (coveringDim_euclideanSpace n).le
  exact coveringDimLE_iff_hasCoveringDimLE.2 (hasCoveringDimLE_onePoint (coveringDim_le_iff.1 hd))

/-- **Vanishing above the dimension** (Bredon, p. 155, for `W⁺`): for an open set `W ⊆ ℝⁿ`,
`Ȟⁱ(W⁺, C; M) = 0` for `i > n`, every `C ⊆ W⁺` and every coefficient module `M`. -/
theorem subsingleton_cohomology_onePoint_euclidean (hW : IsOpen W) (C : Set (OnePoint W))
    (M : ModuleCat.{v} R) {i : ℕ} (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} (OnePoint W) C M i) :=
  have := hW.locallyCompactSpace
  subsingleton_cohomology_of_coveringDimLE (coveringDimLE_onePoint_euclidean hW) C M hi

end Euclidean

section Top

variable {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {R : Type v} [CommRing R]
  (M : ModuleCat.{v} R)

/-- **Every ball of a connected open set `W ⊆ ℝⁿ` carries `Ȟⁿ(W⁺, ∞)`**: the image of
`Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(W⁺, ∞; M)` is everything, for `B̄(c, r) ⊆ W`, `r > 0`. -/
theorem ballImage_eq_top (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : closedBall c r ⊆ W) :
    ballImage W M n c r = ⊤ := by
  rw [← iSup_ballImage_eq_top M n hW
    fun C => subsingleton_cohomology_onePoint_euclidean hW C M (Nat.lt_succ_self n)]
  exact le_antisymm (le_iSup₂_of_le (f := fun (b : EuclideanSpace ℝ (Fin n) × ℝ)
      (_ : 0 < b.2 ∧ closedBall b.1 b.2 ⊆ W) => ballImage W M n b.1 b.2) (c, r) ⟨hr, hB⟩ le_rfl)
    (iSup₂_le fun b hb => (ballImage_eq M n hW hWc hb.1 hr hb.2 hB).le)

/-- **The top degree of `W⁺` is carried by any ball** (Bredon, p. 156, proof of Theorem III.9.4):
for a connected open set `W ⊆ ℝⁿ` and a closed ball `B̄(c, r) ⊆ W`, `r > 0`, the restriction
`Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(W⁺, ∞; M)` is bijective, for every coefficient module `M`. -/
theorem bijective_restrictMap_onePointTrace (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : closedBall c r ⊆ W) :
    Function.Bijective
      (restrictMap M n (singleton_infty_subset_compl_onePointTrace W (ball c r))).hom :=
  ⟨injective_restrictMap_onePointTrace M n hW hr hB,
    LinearMap.range_eq_top.1 (ballImage_eq_top M hW hWc hr hB)⟩

/-- **`Ȟⁿ(W⁺, ∞)` is `Ȟⁿ(Sⁿ, ∞)`**: for a nonempty connected open set `W ⊆ ℝⁿ`, the collapse
`(ℝⁿ)⁺ → W⁺` (`Cech.onePointRestrict W`) induces a bijection
`Ȟⁿ(W⁺, ∞; M) → Ȟⁿ((ℝⁿ)⁺, ∞; M)`, for every coefficient module `M`. -/
theorem bijective_cohomologyMap_onePointRestrict_infty (hW : IsOpen W)
    (hWc : _root_.IsPreconnected W) (hne : W.Nonempty) :
    Function.Bijective (cohomologyMap .rel M n (continuous_onePointRestrict hW)
      (punit_equivariant _) (singleton_infty_subset_preimage_onePointRestrict W)).hom := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW c hc
  have hB : closedBall c (ε / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hr : 0 < ε / 2 := half_pos hε
  have h := (bijective_restrictMap_onePointBallCompl M c hr n).comp
    (bijective_cohomologyMap_onePointRestrict_ballCompl M n hW hB)
  have e : ⇑(restrictMap M n (singleton_infty_subset_onePointBallCompl c (ε / 2))).hom ∘
      ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW) (punit_equivariant _)
        (onePointBallCompl_subset_preimage_onePointRestrict W c (ε / 2))).hom =
      ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW) (punit_equivariant _)
        (singleton_infty_subset_preimage_onePointRestrict W)).hom ∘
      ⇑(restrictMap M n (singleton_infty_subset_compl_onePointTrace W (ball c (ε / 2)))).hom :=
    funext fun x => (cohomologyMap_onePointRestrict_restrictMap M n hW c (ε / 2) x).symm
  rw [e] at h
  exact (Function.Bijective.of_comp_iff _ (bijective_restrictMap_onePointTrace M hW hWc hr hB)).1
    h

/-- **A point of `W` off a closed set lies in a ball off it**: for a closed set `C ⊆ W⁺` and a
point `w ∈ W` outside `C`, there is a closed ball `B̄(w, r) ⊆ W`, `r > 0`, whose trace on `W⁺`
misses `C`. -/
theorem exists_ball_subset_compl {C : Set (OnePoint W)} (hW : IsOpen W) (hC : IsClosed C)
    {w : W} (hw : (w : OnePoint W) ∉ C) :
    ∃ r, 0 < r ∧ closedBall (w : EuclideanSpace ℝ (Fin n)) r ⊆ W ∧
      onePointTrace W (ball (w : EuclideanSpace ℝ (Fin n)) r) ⊆ Cᶜ := by
  have hU : IsOpen (((↑) : W → EuclideanSpace ℝ (Fin n)) '' ((↑) ⁻¹' Cᶜ)) :=
    hW.isOpenMap_subtype_val _ (hC.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w ⟨w, hw, rfl⟩
  have hεW : ball (w : EuclideanSpace ℝ (Fin n)) ε ⊆ W := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := hεU hx
    exact v.2
  refine ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεW, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨v', hv', hvv'⟩ := hεU (ball_subset_ball (half_lt_self hε).le hv)
  rwa [Subtype.ext hvv'] at hv'

/-- **Restriction to proper closed subsets vanishes** (Bredon, p. 156, the diagram in the proof of
Theorem III.9.4): for a connected open set `W ⊆ ℝⁿ` and a closed set `C ⊆ W⁺` missing a point of
`W`, the restriction `Ȟⁿ(W⁺, ∞; M) → Ȟⁿ(C, C ∩ {∞}; M)` is zero: every class comes from
`Ȟⁿ(W⁺, W⁺ − B; M)` for a ball `B` missing `C`, and `C ⊆ W⁺ − B`. -/
theorem cohomologyMap_subtype_eq_zero (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {C : Set (OnePoint W)} (hC : IsClosed C) {w : W} (hw : (w : OnePoint W) ∉ C) :
    cohomologyMap .rel M n continuous_subtype_val (punit_equivariant _)
      (fun _ h => h : Subtype.val ⁻¹' {∞} ⊆ (Subtype.val : C → OnePoint W) ⁻¹' {∞}) = 0 := by
  obtain ⟨r, hr, hB, hBC⟩ := exists_ball_subset_compl hW hC hw
  have hsurj := (bijective_restrictMap_onePointTrace M hW hWc hr hB).2
  have hsub : (Subtype.val ⁻¹' (onePointTrace W (ball (w : EuclideanSpace ℝ (Fin n)) r))ᶜ :
      Set C) = univ := eq_univ_of_forall fun x hx => hBC hx x.2
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) hsub .rel M n
  set F := (onePointTrace W (ball (w : EuclideanSpace ℝ (Fin n)) r))ᶜ
  have hF : ({∞} : Set (OnePoint W)) ⊆ F :=
    singleton_infty_subset_compl_onePointTrace W (ball (w : EuclideanSpace ℝ (Fin n)) r)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := hsurj x
  have e₁ : (restrictMap M n hF).hom y =
      (cohomologyMap .rel M n continuous_id (punit_equivariant id) hF).hom y := by
    rw [cohomologyMap_id_eq_cohomologyMapOfSubset M n hF hF]
  have hAC : (Subtype.val ⁻¹' {∞} : Set C) ⊆ Subtype.val ⁻¹' F := fun _ h => hF h
  rw [e₁, cohomologyMap_cohomologyMap_apply M n continuous_subtype_val continuous_id
      continuous_subtype_val (fun _ => rfl) (fun _ h => h) hF hAC,
    ← cohomologyMap_cohomologyMap_apply M n continuous_id continuous_subtype_val
      continuous_subtype_val (fun _ => rfl) hAC (fun _ h => h) hAC,
    Subsingleton.elim ((cohomologyMap .rel M n continuous_subtype_val
      (punit_equivariant (Subtype.val : C → OnePoint W)) (fun _ h => h :
        (Subtype.val ⁻¹' F : Set C) ⊆ Subtype.val ⁻¹' F)).hom y) 0, map_zero]
  rfl

/-- **`Ȟⁿ(W⁺, ∞; M) ≅ M`** for a nonempty connected open set `W ⊆ ℝⁿ` and every coefficient module
`M`: the collapse `(ℝⁿ)⁺ → W⁺` induces `Ȟⁿ(W⁺, ∞; M) ≅ Ȟⁿ((ℝⁿ)⁺, ∞; M)`
(`Cech.bijective_cohomologyMap_onePointRestrict_infty`), followed by
`Cech.euclideanSphereEquiv`. -/
def onePointTopEquiv (hW : IsOpen W) (hWc : _root_.IsPreconnected W) (hne : W.Nonempty) :
    cohomology PUnit.{1} (OnePoint W) {∞} M n ≃ₗ[R] M :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyMap_onePointRestrict_infty M hW hWc hne)).trans
    (euclideanSphereEquiv M n)

/-- **Points of `W` off a proper closed set**: for `n > 0`, a nonempty open set `W ⊆ ℝⁿ` and a
closed set `C ⊊ W⁺`, some point of `W` lies outside `C`, since `W` is not compact and so is dense
in `W⁺`. -/
theorem exists_coe_notMem_of_ne_univ (hn : 0 < n) (hW : IsOpen W) (hne : W.Nonempty)
    {C : Set (OnePoint W)} (hC : IsClosed C) (hCu : C ≠ univ) :
    ∃ w : W, (w : OnePoint W) ∉ C := by
  by_contra h
  push Not at h
  have : NoncompactSpace W := by
    rw [← not_compactSpace_iff]
    intro hc
    have hWu : W = univ := IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.2 hc).isClosed, hW⟩ hne
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact noncompact_univ (EuclideanSpace ℝ (Fin n)) (hWu ▸ isCompact_iff_compactSpace.2 hc)
  refine hCu (eq_univ_of_univ_subset ?_)
  rw [← (OnePoint.denseRange_coe (X := W)).closure_range]
  exact closure_minimal (range_subset_iff.2 h) hC

/-- **Restriction to proper closed subsets vanishes**, for `n > 0` (Bredon, p. 156, the diagram
in the proof of Theorem III.9.4): for a nonempty connected open set `W ⊆ ℝⁿ` and a closed set
`C ⊊ W⁺`, the restriction `Ȟⁿ(W⁺, ∞; M) → Ȟⁿ(C, C ∩ {∞}; M)` is zero. -/
theorem cohomologyMap_subtype_eq_zero_of_ne_univ (hn : 0 < n) (hW : IsOpen W)
    (hWc : _root_.IsPreconnected W) (hne : W.Nonempty) {C : Set (OnePoint W)} (hC : IsClosed C)
    (hCu : C ≠ univ) :
    cohomologyMap .rel M n continuous_subtype_val (punit_equivariant _)
      (fun _ h => h : Subtype.val ⁻¹' {∞} ⊆ (Subtype.val : C → OnePoint W) ⁻¹' {∞}) = 0 :=
  let ⟨_, hw⟩ := exists_coe_notMem_of_ne_univ hn hW hne hC hCu
  cohomologyMap_subtype_eq_zero M hW hWc hC hw

end Top

end TopComb.Cech
