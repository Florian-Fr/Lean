import SphericalRips.RipsJoinDecPlus

/-!
# Theorem `thm:join`: `VR(S^n; r) ≃ S^n ∗ Z_r`

Manuscript, Theorem `thm:join`: *Let `n ≥ 1` and `ζ_n < r ≤ π`. There is a homotopy equivalence
`VR(S^n; r) ≃ S^n ∗ Z_r`, natural up to homotopy with respect to the inclusions for increasing
`r`.*

Here `Z_r = zSlice D r` is the zero slice of `|VR(D; r)|` for a dense set `D ⊂ S^n` in general
position (`IsGenPos D`, which exists by `exists_isGenPos`), with the subspace topology of the weak
realization, and `VR(S^n; r)` is the weak realization of the strict Vietoris–Rips complex.

* `joinEquiv hD hr h0 : |VR(S^n; r)| ≃ S^n ∗ Z_r` (`thm_join`), for every `r > ζ_n` (the bound
  `r ≤ π` of the manuscript is not needed). It is the composite of the inverse of the homotopy
  equivalence `|VR(D; r)| → |VR(S^n; r)|` (`exists_vrDenseEquiv`) with the map
  `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]` to the join (`exists_homotopyEquiv_joinMap`).
* `joinEquiv_natural`: for `ζ_n < r ≤ r'`, the square with the inclusions
  `VR(S^n; r) → VR(S^n; r')` and `S^n ∗ Z_r → S^n ∗ Z_{r'}` commutes up to homotopy.

The theorem's last clause, *`Z_r` is a path-connected CW complex*, is formalized only in the
weaker form that `Z_r` has the homotopy type of a CW complex (`cwType_zSlice`, module
`RipsJoinDecCW`); path-connectedness of `Z_r` is not formalized.

No hypothesis of the form `MWCriterion` is used.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.QuotientJoin
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.JoinDec

variable {n : ℕ} {D : Set (GeoSphere n)}

/-- A base point of the sphere (a junk value of the join map, never seen). -/
def sph₀ (n : ℕ) : SphM (n + 1) :=
  ⟨Eg (Classical.arbitrary (GeoSphere n)), by simp [norm_Eg]⟩

theorem pi_div_two_lt_zeta (n : ℕ) : π / 2 < zeta n := by
  rw [zeta]
  exact pi_div_two_lt_arccos.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-! ## A naturality lemma -/

/-- If `j, j'` are homotopy equivalences and the squares `j' ∘ iA = iB ∘ j`, `J' ∘ iA = iC ∘ J`
commute, then `J' ∘ j'⁻¹ ∘ iB ≃ iC ∘ J ∘ j⁻¹`. -/
theorem homotopic_natural {A A' B B' C C' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
    (j : A ≃ₕ B) (j' : A' ≃ₕ B') (J : C(A, C)) (J' : C(A', C')) (iA : C(A, A')) (iB : C(B, B'))
    (iC : C(C, C')) (h1 : j'.toFun.comp iA = iB.comp j.toFun) (h2 : J'.comp iA = iC.comp J) :
    ((J'.comp j'.invFun).comp iB).Homotopic (iC.comp (J.comp j.invFun)) := by
  have e1 : ((J'.comp j'.invFun).comp iB).Homotopic
      (((J'.comp j'.invFun).comp iB).comp (j.toFun.comp j.invFun)) := by
    have := (ContinuousMap.Homotopic.refl ((J'.comp j'.invFun).comp iB)).comp j.right_inv.symm
    rwa [ContinuousMap.comp_id] at this
  have e2 : ((J'.comp j'.invFun).comp iB).comp (j.toFun.comp j.invFun) =
      (J'.comp (j'.invFun.comp j'.toFun)).comp (iA.comp j.invFun) := by
    ext x
    have := DFunLike.congr_fun h1 (j.invFun x)
    simp only [ContinuousMap.comp_apply] at this ⊢
    rw [this]
  have e3 : ((J'.comp (j'.invFun.comp j'.toFun)).comp (iA.comp j.invFun)).Homotopic
      ((J'.comp (ContinuousMap.id A')).comp (iA.comp j.invFun)) :=
    ((ContinuousMap.Homotopic.refl J').comp j'.left_inv).comp (.refl _)
  have e4 : (J'.comp (ContinuousMap.id A')).comp (iA.comp j.invFun) =
      iC.comp (J.comp j.invFun) := by
    ext x
    have := DFunLike.congr_fun h2 (j.invFun x)
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at this ⊢
    exact this
  rw [e2] at e1
  rw [e4] at e3
  exact e1.trans e3

/-! ## The join equivalence -/

/-- The junk point of the zero slice. -/
def zSl₀ (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) : zSlice D r h0 :=
  Classical.choice (nonempty_zSlice hD h0 hr)

/-- The map `J_r : |VR(D; r)| → S^n ∗ Z_r`, `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]`. -/
def joinMapD (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) :
    C(Realization (vrD D r h0), QuotientJoin (SphM (n + 1)) (zSlice D r h0)) :=
  joinMap (ED D) (genFaces_vrD hD r h0) (sph₀ n) (zSl₀ hD h0 hr)

theorem exists_homotopyEquiv_joinMapD (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r)
    (hr : zeta n < r) :
    ∃ e : Realization (vrD D r h0) ≃ₕ QuotientJoin (SphM (n + 1)) (zSlice D r h0),
      e.toFun = joinMapD hD h0 hr :=
  exists_homotopyEquiv_joinMap (genFaces_vrD hD r h0) _ _
    (exists_homotopyEquiv_hSMap ((pi_div_two_lt_zeta n).trans hr) hD.dense)

/-- The homotopy equivalence `|VR(D; r)| ≃ |VR(S^n; r)|`. -/
def jEquiv (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) :
    Realization (vrD D r h0) ≃ₕ Realization (vietorisRipsComplex (GeoSphere n) r h0) :=
  (exists_vrDenseEquiv (hr := h0) hD.dense).choose

theorem jEquiv_toFun (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) :
    (jEquiv hD h0).toFun = vrIncl D r h0 :=
  (exists_vrDenseEquiv (hr := h0) hD.dense).choose_spec

/-- The homotopy equivalence `J_r : |VR(D; r)| ≃ S^n ∗ Z_r`. -/
def bigJEquiv (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) :
    Realization (vrD D r h0) ≃ₕ QuotientJoin (SphM (n + 1)) (zSlice D r h0) :=
  (exists_homotopyEquiv_joinMapD hD h0 hr).choose

theorem bigJEquiv_toFun (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) :
    (bigJEquiv hD h0 hr).toFun = joinMapD hD h0 hr :=
  (exists_homotopyEquiv_joinMapD hD h0 hr).choose_spec

/-- **The join equivalence** `VR(S^n; r) ≃ S^n ∗ Z_r` of Theorem `thm:join`. -/
def joinEquiv (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) :
    Realization (vietorisRipsComplex (GeoSphere n) r h0) ≃ₕ
      QuotientJoin (SphM (n + 1)) (zSlice D r h0) :=
  (jEquiv hD h0).symm.trans (bigJEquiv hD h0 hr)

/-- **Theorem `thm:join`.** For a dense set `D ⊂ S^n` in general position and every
`r > ζ_n`, the weak realization of the strict Vietoris–Rips complex `VR(S^n; r)` is homotopy
equivalent to the join of `S^n` with the zero slice `Z_r` of `|VR(D; r)|`. (The clause that `Z_r`
is a CW complex is `cwType_zSlice`, in the form of CW homotopy type; path-connectedness of `Z_r`
is not formalized.) -/
theorem thm_join (hD : IsGenPos D) {r : ℝ} (hr : zeta n < r) (h0 : 0 < r) :
    Nonempty (Realization (vietorisRipsComplex (GeoSphere n) r h0) ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere n) (zSlice D r h0)) :=
  ⟨joinEquiv hD h0 hr⟩

/-- On the points of `|VR(D; r)|`, the join equivalence is the explicit map `J_r` up to
homotopy. -/
theorem joinEquiv_comp_vrIncl (hD : IsGenPos D) {r : ℝ} (h0 : 0 < r) (hr : zeta n < r) :
    ((joinEquiv hD h0 hr).toFun.comp (vrIncl D r h0)).Homotopic (joinMapD hD h0 hr) := by
  have h := (ContinuousMap.Homotopic.refl (bigJEquiv hD h0 hr).toFun).comp
    (jEquiv hD h0).left_inv
  rw [ContinuousMap.comp_id, bigJEquiv_toFun] at h
  rw [← jEquiv_toFun hD h0]
  refine ContinuousMap.Homotopic.trans ?_ h
  rw [← bigJEquiv_toFun hD h0 hr]
  exact .refl _

/-- **Naturality in `r`** (Theorem `thm:join`): for `ζ_n < r ≤ r'`, the join equivalences
commute up to homotopy with the inclusions `VR(S^n; r) → VR(S^n; r')` and
`S^n ∗ Z_r → S^n ∗ Z_{r'}`. -/
theorem joinEquiv_natural (hD : IsGenPos D) {r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r')
    (hr : zeta n < r) (hr' : zeta n < r') (hrr : r ≤ r') :
    ((joinEquiv hD h0' hr').toFun.comp ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
        continuous_realizationMap _⟩).Homotopic
      ((QuotientJoin.map (ContinuousMap.id _)
        (zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr))).comp
        (joinEquiv hD h0 hr).toFun) := by
  have hKK := vietorisRipsComplex_mono D h0 h0' hrr
  have hLL := vietorisRipsComplex_mono (GeoSphere n) h0 h0' hrr
  have h1 : (jEquiv hD h0').toFun.comp ⟨realizationMap hKK, continuous_realizationMap _⟩ =
      (⟨realizationMap hLL, continuous_realizationMap _⟩ :
        C(Realization (vietorisRipsComplex (GeoSphere n) r h0),
          Realization (vietorisRipsComplex (GeoSphere n) r' h0'))).comp (jEquiv hD h0).toFun := by
    rw [jEquiv_toFun, jEquiv_toFun]
    ext μ : 1
    apply Subtype.ext
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, vrIncl_val, realizationMap_val]
  have h2 : (bigJEquiv hD h0' hr').toFun.comp ⟨realizationMap hKK, continuous_realizationMap _⟩ =
      (QuotientJoin.map (ContinuousMap.id _) (zMap (ED D) hKK)).comp
        (bigJEquiv hD h0 hr).toFun := by
    rw [bigJEquiv_toFun, bigJEquiv_toFun]
    ext μ : 1
    exact joinFun_natural hKK (genFaces_vrD hD r' h0') (sph₀ n) (zSl₀ hD h0 hr)
      (zSl₀ hD h0' hr') μ
  exact homotopic_natural (jEquiv hD h0) (jEquiv hD h0') (bigJEquiv hD h0 hr).toFun
    (bigJEquiv hD h0' hr').toFun _ _ _ h1 h2

end SphericalRips.JoinDec
