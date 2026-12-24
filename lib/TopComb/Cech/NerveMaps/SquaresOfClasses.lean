module

public import TopComb.Cech.NerveMaps.HopfInvariant

@[expose] public section

/-!
# Squares of classes in Čech cohomology and maps between spheres

Let `F` be a space, `q ≥ 2` even and `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`. We show `x² = 0` for every
`x ∈ Ȟ^q(F; ℤ/2)` under two conditions on maps between spheres.

* `NerveMaps.IsConeSquareZero q`: every map `b : S^{2q-1} → S^q` is null-homotopic in a space
  `C ⊇ S^q` to which the classes of degree `q` extend, and in which their squares are zero. This is
  the statement that no map `S^{2q-1} → S^q` has odd Hopf invariant.
* `NerveMaps.SphereModel q`: a simply connected space `Y` with finite `2`-groups `πᵢ(Y)` for
  `q ≤ i ≤ 2q - 2` and a map `c : Y → Y'` such that the composite of `c` with every map
  `S^{2q-1} → Y` factors, up to homotopy, through a fixed map `S^q → Y'`, with a class of degree `q`
  of `Y'` that is detected by a map of `S^q` into `Y`.

The main result is `NerveMaps.ringCup_self_eq_zero`.
-/

noncomputable section

open CategoryTheory Convexity Finset Metric
open TopComb.AlexanderSpanier TopComb.TopObstruction TopComb.Cech

namespace TopComb.NerveMaps

universe u

/-- The sphere `Sᵐ⁻¹` in `ℝᵐ`. -/
abbrev Sph (m : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-- **No map `S^{2q-1} → S^q` has odd Hopf invariant**: every map `b : S^{2q-1} → S^q` is
null-homotopic in a space `C ⊇ S^q` such that the classes of `H^q(S^q; ℤ/2)` extend to `C` and all
classes of `H^q(C; ℤ/2)` have square zero. -/
def IsConeSquareZero (q : ℕ) : Prop :=
  ∀ b : C(Sph (q + q), Sph (q + 1)), ∃ (C : Type) (_ : TopologicalSpace C) (i : C(Sph (q + 1), C)),
    Function.Injective i ∧ (i.comp b).Nullhomotopic ∧
      Function.Surjective (cohomologyMap (K := ZMod 2) (TopCat.ofHom i) q) ∧
        ∀ x : TopComb.CohomologyGroup (ZMod 2) (TopCat.of C) q,
          cohomologyCup (rfl : q + q = q + q) x x = 0

/-- **Models of the `q`-sphere with finite homotopy groups below the degree `2q - 1`.** -/
structure SphereModel (q : ℕ) where
  /-- The space in which the maps are constructed. -/
  Y : Type
  /-- The space of the invariant. -/
  Y' : Type
  [topY : TopologicalSpace Y]
  [topY' : TopologicalSpace Y']
  [simplyConnected : SimplyConnectedSpace Y]
  /-- The base point. -/
  y : Y
  card_homotopyGroup : ∀ i, q ≤ i → i + 2 ≤ q + q →
    ∃ k, Nat.card (HomotopyGroup (Fin i) Y y) = 2 ^ k
  /-- The map between the spaces. -/
  c : C(Y, Y')
  /-- The sphere in the second space. -/
  j : C(Sph (q + 1), Y')
  factor : ∀ g : C(Sph (q + q), Y), ∃ b : C(Sph (q + q), Sph (q + 1)),
    (c.comp g).Homotopic (j.comp b)
  subsingleton : Subsingleton (TopComb.CohomologyGroup (ZMod 2) (TopCat.of Y') (q + q))
  /-- The class of degree `q`. -/
  w : TopComb.CohomologyGroup (ZMod 2) (TopCat.of Y') q
  /-- The map that detects the class. -/
  g : C(Sph (q + 1), Y)
  map_ne_zero : cohomologyMap (TopCat.ofHom (c.comp g)) q w ≠ 0

attribute [instance] SphereModel.topY SphereModel.topY' SphereModel.simplyConnected

/-- In even degrees a class is represented by a cocycle that vanishes on a given constant
simplex. -/
theorem exists_sRepresents_const_eq_zero {X : Type} [TopologicalSpace X] {n : ℕ} (hn : Even n)
    (w : TopComb.CohomologyGroup (ZMod 2) (TopCat.of X) (n + 2)) (x : X) :
    ∃ φ : C(ObSimplex (n + 3), X) → ZMod 2, SRepresents φ w ∧ φ (.const _ x) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_sRepresents w
  let b : C(ObSimplex (n + 2), X) → ZMod 2 := fun _ => φ (.const _ x)
  have hb (σ) : scob b σ = φ (.const _ x) := by
    have h : ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℤ) ^ j), neg_one_geom_sum]
      exact ite_eq_right (Nat.not_even_iff_odd.2 (hn.add_odd (by decide)))
    rw [scob, ← sum_smul, h, one_smul]
  have h1 : scob (φ - scob b) = 0 := by rw [scob_sub, hφ.scob_eq_zero, scob_scob, sub_zero]
  obtain ⟨w', hw'⟩ := exists_class_of_scob h1
  have h2 : w = w' := (hφ.eq_iff hw').2 ⟨b, (sub_sub_cancel _ _).symm⟩
  exact ⟨_, h2 ▸ hw', by rw [Pi.sub_apply, hb, sub_self]⟩

/-- **A map that is constant on the boundary and detects a cocycle.** -/
theorem exists_value_ne_zero {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y) {n : ℕ}
    {φ : C(ObSimplex (n + 3), Y) → ZMod 2} (hy : φ (.const _ y) = 0)
    {w : TopComb.CohomologyGroup (ZMod 2) (TopCat.of Y) (n + 2)} (hφ : SRepresents φ w)
    (g : C(Sph (n + 3), Y)) (hg : cohomologyMap (TopCat.ofHom g) (n + 2) w ≠ 0) :
    ∃ v : C(ObSimplex (n + 3), Y),
      (∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v p = y) ∧ φ v ≠ 0 := by
  obtain ⟨e⟩ := nonempty_rim_homeomorph n
  let e' : C(Rim (n + 3), Sph (n + 3)) := ⟨e, e.continuous⟩
  obtain ⟨f, hf, hfy⟩ := homotopic_agree_horn (n + 2) (g.comp e') (.const _ y)
  have h1 : cohomologyMap (TopCat.ofHom f) (n + 2) w ≠ 0 := by
    rw [cohomologyMap_eq_of_homotopic hf, cohomologyMap_comp_apply]
    exact fun h => hg ((bijective_singularCohomologyMap_homeomorph (ZMod 2) e (n + 2)).1
      (h.trans (map_zero (cohomologyMap (TopCat.ofHom e') (n + 2))).symm))
  have h2 := rimSum_ne_zero (hφ.map f) h1
  have h3 (j : Fin (n + 3)) : f.comp (Layer.facet j.succ) = .const _ y :=
    ContinuousMap.ext fun p => hfy _ ⟨j.succ, Fin.succ_ne_zero j, weights_map_succAbove_self p _⟩
  refine ⟨f.comp (Layer.facet 0), fun p hp => ?_, fun h => h2 ?_⟩
  · obtain ⟨i, hi⟩ := (mem_rim_iff p).1 hp
    exact hfy _ ⟨i.succ, Fin.succ_ne_zero i, (weights_facet_zero_succ (k := n + 1) p i).trans hi⟩
  · rw [rimSum, Fin.sum_univ_succ, sum_eq_zero fun j _ => ?_, add_zero]
    · exact (congrArg _ h).trans (smul_zero _)
    · exact (congrArg _ ((congrArg φ (h3 j)).trans hy)).trans (smul_zero _)

/-- **Squares of classes of even degree.** Let `q = n + 2` be even. If no map `S^{2q-1} → S^q` has
odd Hopf invariant, if the `q`-sphere has a model with finite homotopy groups, and if
`Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`, then `x² = 0` for every `x ∈ Ȟ^q(F; ℤ/2)`. -/
theorem ringCup_self_eq_zero {n : ℕ} (hn : Even n) (hcone : IsConeSquareZero (n + 2))
    (S : SphereModel (n + 2)) {F : Type u} [TopologicalSpace F]
    (hF : ∀ i, n + 2 < i → i < n + 2 + (n + 2) → Subsingleton (Cech.CohomologyGroup (ZMod 2) F i))
    (x : Cech.CohomologyGroup (ZMod 2) F (n + 2)) : ringCup rfl x x = 0 := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_sRepresents_const_eq_zero hn S.w (S.c S.y)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C(ObSimplex (n + 2 + (n + 2)), S.Y') → ZMod 2,
      scob ψ = scup rfl φ φ := by
    have h := S.subsingleton
    exact (hφ.cup rfl hφ).eq_zero_iff.1 (Subsingleton.elim (α := TopComb.CohomologyGroup _ _ _) _ _)
  refine ringCup_self_eq_zero_of_values S.y rfl S.card_homotopyGroup (φ := spull S.c φ) ?_ hφ0
    (exists_value_ne_zero S.y hφ0 (hφ.map S.c) S.g ?_) (spull S.c ψ) (fun g => ?_) hF x
  · rw [scob_spull, hφ.scob_eq_zero]
    rfl
  · rw [← cohomologyMap_comp_apply]
    exact S.map_ne_zero
  · obtain ⟨m, hm⟩ : ∃ m, n + 2 + (n + 2) = m + 3 := ⟨2 * n + 1, by omega⟩
    obtain ⟨e⟩ : Nonempty (Rim (n + 2 + (n + 2)) ≃ₜ Sph (n + 2 + (n + 2))) := by
      rw [hm]
      exact nonempty_rim_homeomorph m
    let e' : C(Rim (n + 2 + (n + 2)), Sph (n + 2 + (n + 2))) := ⟨e, e.continuous⟩
    obtain ⟨b, hb⟩ := S.factor (g.comp ⟨e.symm, e.symm.continuous⟩)
    have h1 : (S.c.comp g).Homotopic (S.j.comp (b.comp e')) := by
      have h := hb.comp (.refl e')
      have h2 : (S.c.comp (g.comp ⟨e.symm, e.symm.continuous⟩)).comp e' = S.c.comp g :=
        ContinuousMap.ext fun p => congrArg (fun p => S.c (g p)) (e.symm_apply_apply p)
      rwa [h2] at h
    obtain ⟨C, _, i, hi, hib, hsurj, hsq⟩ := hcone b
    have hR : Subsingleton (TopComb.CohomologyGroup (ZMod 2)
        (TopCat.of (Rim (n + 2 + (n + 2)))) (n + 2)) := by
      rw [hm]
      exact subsingleton_rim (n := m) (i := n + 1) (by omega)
    have hS : Subsingleton (TopComb.CohomologyGroup (ZMod 2) (TopCat.of (Sph (n + 2 + 1)))
        (n + 2 + (n + 2) - 1)) :=
      subsingleton_sphere (n := n + 2) (i := n + 2 + n) (by omega)
    have h2 : hopf rfl (by omega) φ ψ (S.c.comp g) = 0 := by
      rw [hopf_eq_of_homotopic rfl (by omega) hφ.scob_eq_zero hψ h1, hopf_comp]
      refine hopf_eq_zero_of_cone rfl (by omega) (b.comp e') i hi (hib.comp_left e') hsurj hsq ?_ ?_
      · rw [scob_spull, hφ.scob_eq_zero]
        rfl
      · rw [scob_spull, hψ, scup_spull]
    exact sub_eq_zero.1 h2

end TopComb.NerveMaps
