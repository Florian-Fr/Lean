module

public import TopComb.Homotopy.Freudenthal.Reflection

@[expose] public section

/-!
# `π_{n+1}(Sⁿ)` is cyclic of order at most two (`n ≥ 3`)

Milestone M2 of the MWPos note `BLUEPRINT-L2-FREUDENTHAL` (unpublished) (§4). Let `η ∈ π₃(S²)` be the class of the
Hopf map, moved to the north pole by a rotation (`TopComb.Freudenthal.hopfClass`), and
`Eᵈη ∈ π_{d+3}(S^{d+2})` its iterated suspension (`TopComb.Freudenthal.etaClass`).

* `Eᵈη` generates `π_{d+3}(S^{d+2})` (`TopComb.Freudenthal.zpowers_etaClass`): `η` generates `π₃(S²)`
  (PaperLib, `zpowers_euclideanHopfClass`), and `Eᵈ` is onto by Freudenthal, the first step
  `π₃(S²) → π₄(S³)` at the edge of the range.
* `2·Eᵈη = 0` for `d ≥ 1` (`TopComb.Freudenthal.etaClass_sq`). In real coordinates the Hopf map is
  `h(z₀, z₁) = (|z₀|² − |z₁|², 2 Re(z̄₀z₁), 2 Im(z̄₀z₁))`, and the rotation `(z₀, z₁) ↦ (z̄₀, −z̄₁)`
  of `S³`, which is `R₁ ∘ R₂` and homotopic to the identity, satisfies `h ∘ R₁R₂ = R₁ ∘ h`. So the
  reflection `R₁` of `S²` fixes `η`, hence `R₁` of `S³` fixes `Eη`; but a reflection acts as `−1` on
  suspensions (`TopComb.Homotopy.Freudenthal.Reflection`). So `Eη = −Eη`.
* Consequently `π_{n+1}(Sⁿ)` is cyclic of order at most two for `n ≥ 3`
  (`TopComb.Freudenthal.exists_zpowers_eq_top_sq_eq_one`).

**Completion by M3.** Everything is stated so that the single further fact `Eη ≠ 0`
(`etaClass 1 ≠ 1`, milestone M3) gives `π_{d+3}(S^{d+2}) ≅ ℤ/2` for all `d ≥ 1`
(`TopComb.Freudenthal.orderOf_etaClass_of_ne_one`, `…card_homotopyGroup_of_ne_one`,
`…nonempty_addEquiv_zmod_two`) without restating anything: `E` is injective from `π₄(S³)` on
(`TopComb.Freudenthal.etaClass_eq_one_iff`).

## References

* H. Toda, *Composition Methods in Homotopy Groups of Spheres*, Prop. 5.3.
* A. Hatcher, *Algebraic Topology*, §4.2 and Example 4.51 (`π_{n+1}(Sⁿ) = ℤ/2`).
-/

open Metric TauCeti
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace TopComb.Freudenthal

/-- The Euclidean Hopf map in real coordinates: with `z₀ = x₀ + i x₁`, `z₁ = x₂ + i x₃`, it is
`(|z₀|² − |z₁|², 2 Re(z̄₀ z₁), 2 Im(z̄₀ z₁))`. -/
theorem euclideanHopfMap_apply_coords (x : Sph 3) :
    (euclideanHopfMap x : EuclideanSpace ℝ (Fin 3)) =
      !₂[(x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 -
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2,
        2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 2 +
          (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 3),
        2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 3 -
          (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 2)] := by
  rw [euclideanHopfMap_apply, classicalHopfMap_def]
  simp [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, euclideanFin4EquivComplexFin2_def,
    Complex.sq_norm, Complex.normSq_apply]
  exact ⟨by ring, by ring⟩


/-- The rotation `(y₀, y₁, y₂) ↦ (y₂, y₁, -y₀)` of `ℝ³`, as a linear isometry equivalence. -/
def rhoVec : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y 2, y 1, -y 0]
  invFun y := !₂[-y 2, y 1, y 0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp; ring



/-- The rotation `ρ : S² → S²`, `(y₀, y₁, y₂) ↦ (y₂, y₁, -y₀)`. It moves the image of the north
pole under the Hopf map to the north pole. -/
def rho : C(Sph 2, Sph 2) := sphIso rhoVec

/-- The Hopf map sends the north pole `e₃` of `S³` to `(−1, 0, 0)`. -/
theorem coe_euclideanHopfMap_northPole :
    (euclideanHopfMap (sphereNorthPole 3) : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0] := by
  rw [euclideanHopfMap_apply_coords]
  ext i; fin_cases i <;> simp [coe_sphereNorthPole]

/-- `ρ` moves the image of the north pole to the north pole. -/
theorem rho_euclideanHopfMap_northPole :
    rho (euclideanHopfMap (sphereNorthPole 3)) = sphereNorthPole 2 := by
  apply Subtype.ext
  rw [rho, coe_sphIso_apply, coe_euclideanHopfMap_northPole]
  ext i; fin_cases i <;> simp [rhoVec, coe_sphereNorthPole]

/-- `ρ⁻¹` moves the north pole back. -/
theorem rhoInv_northPole :
    sphIso rhoVec.symm (sphereNorthPole 2) = euclideanHopfMap (sphereNorthPole 3) := by
  apply Subtype.ext
  rw [← rho_euclideanHopfMap_northPole, rho, coe_sphIso_apply, coe_sphIso_apply,
    LinearIsometryEquiv.symm_apply_apply]


/-- **The Hopf class `η ∈ π₃(S²)`**, based at the north pole: the class of the Euclidean Hopf
map `S³ → S²` followed by the rotation `ρ`. -/
def hopfClass : π_ 3 (Sph 2) (sphereNorthPole 2) :=
  HomotopyGroup.map rho rho_euclideanHopfMap_northPole euclideanHopfClass

/-- `ρ` induces a surjection on `π₃`. -/
theorem surjective_map_rho :
    Function.Surjective (HomotopyGroup.map (N := Fin 3) rho rho_euclideanHopfMap_northPole) :=
  fun b ↦ ⟨HomotopyGroup.map (sphIso rhoVec.symm) rhoInv_northPole b, by
    rw [HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_congr (sphIso_comp_symm rhoVec) _ rfl b).trans
      (HomotopyGroup.map_id_apply b)⟩

/-- **`η` generates `π₃(S²)`** (from PaperLib's `zpowers_euclideanHopfClass`). -/
theorem zpowers_hopfClass : Subgroup.zpowers hopfClass = ⊤ := by
  have h := congrArg (Subgroup.map (HomotopyGroup.mapHom (N := Fin 3) rho
    rho_euclideanHopfMap_northPole)) zpowers_euclideanHopfClass
  rw [MonoidHom.map_zpowers, Subgroup.map_top_of_surjective _ surjective_map_rho] at h
  exact h


/-- PaperLib's Hopf class is the image of `ι₃` under the Hopf map. -/
theorem euclideanHopfClass_eq_map :
    euclideanHopfClass = HomotopyGroup.map euclideanHopfMap rfl (sphereGenLoopClass 3) := by
  rw [euclideanHopfClass_def, sphereGenLoopClass_def, HomotopyGroup.map_mk]
  exact congrArg _ <| GenLoop.ext _ _ fun y ↦ by
    rw [GenLoop.sphereEquiv_symm_apply_apply, GenLoop.map_apply, sphereGenLoop_apply]

/-- `h ∘ (R₁ ∘ R₂) = R₁ ∘ h` for the Euclidean Hopf map `h : S³ → S²`: the rotation by `π` in
the `(x₁, x₂)`-plane is `(z₀, z₁) ↦ (z̄₀, -z̄₁)`, which conjugates `z̄₀ z₁`'s real part away. -/
theorem euclideanHopfMap_comp_sphFlip :
    euclideanHopfMap.comp ((sphFlip (1 : Fin 4)).comp (sphFlip 2)) =
      (sphFlip (1 : Fin 3)).comp euclideanHopfMap := by
  ext x : 1
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply]
  rw [euclideanHopfMap_apply_coords]
  ext i
  conv_rhs => rw [coe_sphFlip_apply, euclideanHopfMap_apply_coords]
  fin_cases i <;> simp [coe_sphFlip_apply]
  ring

/-- `R₁` fixes `h(e₃) = (−1, 0, 0)`. -/
theorem sphFlip_one_euclideanHopfMap_northPole :
    sphFlip (1 : Fin 3) (euclideanHopfMap (sphereNorthPole 3)) =
      euclideanHopfMap (sphereNorthPole 3) := by
  apply Subtype.ext
  ext i
  rw [coe_sphFlip_apply, coe_euclideanHopfMap_northPole]
  fin_cases i <;> simp

/-- `R₁ ∘ h ≃ h` on `π₃`: `R₁ ∘ h = h ∘ (R₁ ∘ R₂)` and `R₁ ∘ R₂ ≃ R₁ ∘ R₁ = id`. -/
theorem map_sphFlip_euclideanHopfClass :
    HomotopyGroup.map (sphFlip (1 : Fin 3)) sphFlip_one_euclideanHopfMap_northPole
      euclideanHopfClass = euclideanHopfClass := by
  have hf1 : sphFlip (1 : Fin 4) (sphereNorthPole 3) = sphereNorthPole 3 :=
    sphFlip_northPole (by decide)
  have hf2 : sphFlip (2 : Fin 4) (sphereNorthPole 3) = sphereNorthPole 3 :=
    sphFlip_northPole (by decide)
  have h11 : HomotopyGroup.map (sphFlip (1 : Fin 4)) hf1
      (HomotopyGroup.map (sphFlip (2 : Fin 4)) hf2 (sphereGenLoopClass 3)) =
        sphereGenLoopClass 3 := by
    rw [map_sphFlip_eq (i := (2 : Fin 4)) (j := 1) (by decide) (by decide) (by decide),
      HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_congr (sphFlip_comp_self _) _ rfl _).trans
      (HomotopyGroup.map_id_apply _)
  have hb : (euclideanHopfMap.comp ((sphFlip (1 : Fin 4)).comp (sphFlip 2))) (sphereNorthPole 3) =
      euclideanHopfMap (sphereNorthPole 3) := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hf2, hf1]
  have h3 : HomotopyGroup.map (euclideanHopfMap.comp ((sphFlip (1 : Fin 4)).comp (sphFlip 2))) hb
      (sphereGenLoopClass 3) = HomotopyGroup.map euclideanHopfMap rfl
        (HomotopyGroup.map (sphFlip (1 : Fin 4)) hf1
          (HomotopyGroup.map (sphFlip (2 : Fin 4)) hf2 (sphereGenLoopClass 3))) := by
    rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr (ContinuousMap.comp_assoc _ _ _).symm _ _ _
  rw [euclideanHopfClass_eq_map, HomotopyGroup.map_comp_apply,
    ← HomotopyGroup.map_congr euclideanHopfMap_comp_sphFlip hb, h3, h11]

/-- `ρ` commutes with `R₁`. -/
theorem sphFlip_comp_rho : (sphFlip (1 : Fin 3)).comp rho = rho.comp (sphFlip 1) := by
  ext v : 1
  apply Subtype.ext
  ext i
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, coe_sphFlip_apply, rho,
    coe_sphIso_apply, coe_sphIso_apply]
  fin_cases i <;> simp [rhoVec, coe_sphFlip_apply]

/-- **`R₁ ∘ η = η`**: the reflection of `S²` in its coordinate `1` fixes the Hopf class. -/
theorem map_sphFlip_hopfClass :
    HomotopyGroup.map (sphFlip ((1 : Fin 2).castSucc)) (sphFlip_northPole (Fin.castSucc_ne_last _))
      hopfClass = hopfClass := by
  have hb : ((sphFlip (1 : Fin 3)).comp rho) (euclideanHopfMap (sphereNorthPole 3)) =
      sphereNorthPole 2 := by
    rw [ContinuousMap.comp_apply, rho_euclideanHopfMap_northPole]
    exact sphFlip_northPole (by decide)
  have hb' : (rho.comp (sphFlip 1)) (euclideanHopfMap (sphereNorthPole 3)) = sphereNorthPole 2 := by
    rw [← sphFlip_comp_rho]; exact hb
  show HomotopyGroup.map (sphFlip (1 : Fin 3)) (sphFlip_northPole (by decide)) hopfClass = hopfClass
  rw [hopfClass, HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr sphFlip_comp_rho _ hb',
    ← HomotopyGroup.map_comp_apply (hf := sphFlip_one_euclideanHopfMap_northPole),
    map_sphFlip_euclideanHopfClass]


/-- **`2·Eη = 0`**: the suspension `Eη ∈ π₄(S³)` of the Hopf class has order at most two. -/
theorem sphereSuspensionHom_hopfClass_sq : sphereSuspensionHom 2 2 hopfClass ^ 2 = 1 := by
  have h1 := map_sphFlip_sphereSuspensionHom (n := 2) (1 : Fin 2) 2 hopfClass
  rw [map_sphFlip_hopfClass] at h1
  rw [map_sphFlip_eq (i := ((1 : Fin 2).castSucc.castSucc)) (j := (Fin.last 2).castSucc)
    (by decide) (by decide) (by decide), map_sphFlip_last_sphereSuspensionHom] at h1
  rw [pow_two]
  nth_rewrite 2 [← h1]
  exact mul_inv_cancel _

/-- The class `Eᵈη ∈ π_{d+3}(S^{d+2})`, the `d`-fold suspension of the Hopf class. -/
def etaClass (d : ℕ) : π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d)) :=
  sphereSuspensionIter 2 2 d hopfClass

/-- `E⁰η = η`. -/
theorem etaClass_zero : etaClass 0 = hopfClass := rfl

/-- `Eᵈ⁺¹η = E(Eᵈη)`. -/
theorem etaClass_succ (d : ℕ) :
    etaClass (d + 1) = sphereSuspensionHom (2 + d) (2 + d) (etaClass d) := rfl

/-- **`Eᵈη` generates `π_{d+3}(S^{d+2})`**, by Freudenthal (`E : π₃(S²) → π₄(S³)` onto, at the edge
of the range) and `π₃(S²) = ⟨η⟩`. -/
theorem zpowers_etaClass (d : ℕ) : Subgroup.zpowers (etaClass d) = ⊤ := by
  have h := congrArg (Subgroup.map (sphereSuspensionIter 2 2 d)) zpowers_hopfClass
  rw [MonoidHom.map_zpowers, Subgroup.map_top_of_surjective _
    (sphereSuspensionIter_surjective le_rfl (by norm_num) d)] at h
  exact h

/-- **`2·Eᵈη = 0` for `d ≥ 1`.** -/
theorem etaClass_sq {d : ℕ} (hd : 1 ≤ d) : etaClass d ^ 2 = 1 := by
  induction d, hd using Nat.le_induction with
  | base => exact sphereSuspensionHom_hopfClass_sq
  | succ d _ ih => rw [etaClass_succ, ← map_pow, ih, map_one]

/-- For `d ≥ 1`, `Eᵈη` vanishes exactly when `Eη` does: `E` is injective on `π_{d+3}(S^{d+2})`
from `d = 1` on (Freudenthal). -/
theorem etaClass_eq_one_iff {d : ℕ} (hd : 1 ≤ d) : etaClass d = 1 ↔ etaClass 1 = 1 := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    rw [etaClass_succ, ← ih]
    exact (injective_iff_map_eq_one' _).1 (sphereSuspensionHom_injective (by omega) (by omega)) _

/-- **`π_{n+1}(Sⁿ)` is cyclic of order at most two for `n ≥ 3`**, generated by `E^{n−2}η`. -/
theorem exists_zpowers_eq_top_sq_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ∃ g : π_ (n + 1) (Sph n) (sphereNorthPole n), Subgroup.zpowers g = ⊤ ∧ g ^ 2 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  exact ⟨etaClass d, zpowers_etaClass d, etaClass_sq (by omega)⟩

/-- **Completion by `Eη ≠ 0` (milestone M3).** If `Eη ≠ 0` in `π₄(S³)`, then `π_{d+3}(S^{d+2})`
has exactly two elements for every `d ≥ 1`, and `Eᵈη` has order two. -/
theorem orderOf_etaClass_of_ne_one {d : ℕ} (hd : 1 ≤ d) (h : etaClass 1 ≠ 1) :
    orderOf (etaClass d) = 2 :=
  orderOf_eq_prime (etaClass_sq hd) fun h' ↦ h ((etaClass_eq_one_iff hd).1 h')

/-- Given `Eη ≠ 0`, `π_{d+3}(S^{d+2})` has exactly two elements for `d ≥ 1`. -/
theorem card_homotopyGroup_of_ne_one {d : ℕ} (hd : 1 ≤ d) (h : etaClass 1 ≠ 1) :
    Nat.card (π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d))) = 2 := by
  rw [← Subgroup.card_top (G := π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d))),
    ← zpowers_etaClass d, Nat.card_zpowers, orderOf_etaClass_of_ne_one hd h]

/-- **`π_{d+3}(S^{d+2}) ≅ ℤ/2` for `d ≥ 1`, given `Eη ≠ 0`.** -/
theorem nonempty_addEquiv_zmod_two {d : ℕ} (hd : 1 ≤ d) (h : etaClass 1 ≠ 1) :
    Nonempty (ZMod 2 ≃+ Additive (π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d)))) := by
  have hc : IsCyclic (π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d))) :=
    ⟨⟨etaClass d, fun x ↦ Subgroup.mem_zpowers_iff.1 (zpowers_etaClass d ▸ Subgroup.mem_top x)⟩⟩
  have e := zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.2 hc)
  have hcard : Nat.card (Additive (π_ (2 + d + 1) (Sph (2 + d)) (sphereNorthPole (2 + d)))) = 2 :=
    card_homotopyGroup_of_ne_one hd h
  rw [hcard] at e
  exact ⟨e⟩

end TopComb.Freudenthal
