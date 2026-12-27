module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TopComb.MomentAngleRing.OpenCover

/-!
# The cohomology ring of a product with a sphere

Let `Y` be a space, `R` a commutative ring and `θ ∈ H^{e+1}(S^{e+1}; R)` the class with the value
`1` on the fundamental class. Every class of `S^{e+1} × Y` can be written in exactly one way as
`pr₂^* a + pr₁^* θ ⌣ pr₂^* b`. TauCeti proves this in every degree that is at least `e + 1`; this
module combines the degrees to a statement on the cohomology ring. The module also contains a form
of the Mayer–Vietoris sequence for cohomology rings: classes on two open sets that agree on the
intersection come from a class on the union.

## Main results

* `sphereClass R e`: the class `θ` as an element of the cohomology ring.
* `exists_eq_add_sphereClass_mul`, `eq_zero_of_add_sphereClass_mul_eq_zero`: the decomposition.
* `exists_ringPull_eq`: gluing of classes on two open sets.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory MonoidalCategory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable (R : Type) [CommRing R]

/-! ### Products with a homogeneous class -/

section Homogeneous

variable {R} {X : TopCat.{0}}

/-- The components of the product with a homogeneous class from the left. -/
theorem cohomologyOf_mul_apply {p m n : ℕ} (h : p + m = n) (a : CohomologyGroup R X p)
    (y : CohomologyRing R X) : (cohomologyOf p a * y) n = cohomologyCup h a (y m) := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of q b =>
    change (cohomologyOf p a * cohomologyOf q b) n = _
    rw [cohomologyOf_mul rfl]
    by_cases hq : q = m
    · subst hq
      subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq), map_zero]
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

end Homogeneous

/-! ### The class of the sphere -/

/-- The sphere `S^{e+1}`, as a type. -/
def Sph (e : ℕ) : Type := TopCat.sphere.{0} (e + 1)

instance (e : ℕ) : TopologicalSpace (Sph e) :=
  inferInstanceAs (TopologicalSpace (TopCat.sphere.{0} (e + 1)))

/-- The class in `H^{e+1}(S^{e+1}; R)` with the value `1` on the fundamental class. -/
def sphereGenerator (e : ℕ) : CohomologyGroup R (TopCat.of (Sph e)) (e + 1) :=
  singularCohomologyTopCatSphereGenerator R e

/-- The class in `H^{e+1}(S^{e+1}; R)` with the value `1` on the fundamental class, as an element of
the cohomology ring. -/
def sphereClass (e : ℕ) : CohomologyRing R (TopCat.of (Sph e)) :=
  cohomologyOf (e + 1) (sphereGenerator R e)

variable {R} {Y : Type} [TopologicalSpace Y] {e : ℕ}

instance pathConnectedSpace_sph : PathConnectedSpace (Sph e) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (e + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < e + 1 + 1)
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h 0 zero_le_one)
  exact Homeomorph.ulift.symm.surjective.pathConnectedSpace Homeomorph.ulift.symm.continuous

/-- In the degrees below the dimension of the sphere every class of `S^{e+1} × Y` is pulled back
from `Y`. -/
theorem exists_degPull_snd_eq {n : ℕ} (hn : n < e + 1)
    (x : CohomologyGroup R (TopCat.of (Sph e × Y)) n) :
    ∃ a, degPull R (ContinuousMap.snd : C(Sph e × Y, Y)) n a = x := by
  have : PathConnectedSpace (TopCat.sphere.{0} (e + 1)) := pathConnectedSpace_sph
  refine (TopCat.mem_range_singularCohomologyMap_snd_iff (k := R) (M := ModuleCat.of R R)
    (TopCat.sphere.{0} (e + 1)) (TopCat.of Y) x).2 fun p q h y hp => ?_
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
      (𝟙_ (ModuleCat.{0} R)) (n := e + 1) (q := p) (by omega))
  rw [Subsingleton.elim y 0, map_zero]
  rfl

/-- The decomposition of the cohomology of `S^{e+1} × Y` in the degrees that are at least
`e + 1`. -/
def sphProdEquiv (x₀ : Sph e) (m : ℕ) :
    CohomologyGroup R (TopCat.of (Sph e × Y)) (m + (e + 1)) ≃ₗ[R]
      CohomologyGroup R (TopCat.of Y) (m + (e + 1)) × CohomologyGroup R (TopCat.of Y) m :=
  TopCat.singularCohomologySphereProdSlantEquiv (ModuleCat.of R R) (TopCat.of Y) (d := e) x₀ m

theorem sphProdEquiv_symm_apply (x₀ : Sph e) (m : ℕ)
    (a : CohomologyGroup R (TopCat.of Y) (m + (e + 1))) (b : CohomologyGroup R (TopCat.of Y) m) :
    (sphProdEquiv x₀ m).symm (a, b) = degPull R (ContinuousMap.snd : C(Sph e × Y, Y)) _ a +
      cohomologyCup (add_comm _ _)
        (degPull R (ContinuousMap.fst : C(Sph e × Y, Sph e)) _ (sphereGenerator R e))
        (degPull R (ContinuousMap.snd : C(Sph e × Y, Y)) _ b) :=
  TopCat.singularCohomologySphereProdSlantEquiv_symm_apply (ModuleCat.of R R) (TopCat.of Y)
    (d := e) x₀ m (a, b)

/-- **The cohomology of `S^{e+1} × Y`**: every class is a sum `pr₂^* a + pr₁^* θ ⌣ pr₂^* b`. -/
theorem exists_eq_add_sphereClass_mul (x : CohomologyRing R (TopCat.of (Sph e × Y))) :
    ∃ a b : CohomologyRing R (TopCat.of Y), x = ringPull R ContinuousMap.snd a +
      ringPull R ContinuousMap.fst (sphereClass R e) * ringPull R ContinuousMap.snd b := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of n x =>
    change ∃ a b, cohomologyOf n x = _
    rcases lt_or_ge n (e + 1) with hn | hn
    · obtain ⟨a, rfl⟩ := exists_degPull_snd_eq hn x
      exact ⟨cohomologyOf n a, 0, by rw [map_zero, mul_zero, add_zero, ringPull_cohomologyOf]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      let E := sphProdEquiv (R := R) (Y := Y) (Classical.arbitrary (Sph e)) m
      refine ⟨cohomologyOf _ (E x).1, cohomologyOf _ (E x).2, ?_⟩
      rw [sphereClass, ringPull_cohomologyOf, ringPull_cohomologyOf, ringPull_cohomologyOf,
        cohomologyOf_mul (add_comm _ _), ← map_add, ← sphProdEquiv_symm_apply]
      exact congrArg _ (E.symm_apply_apply x).symm
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by simp only [map_add, mul_add]; abel⟩

/-- **The cohomology of `S^{e+1} × Y`**: the classes `a` and `b` are determined by
`pr₂^* a + pr₁^* θ ⌣ pr₂^* b`. -/
theorem eq_zero_of_add_sphereClass_mul_eq_zero {a b : CohomologyRing R (TopCat.of Y)}
    (h : ringPull R (ContinuousMap.snd : C(Sph e × Y, Y)) a +
      ringPull R (ContinuousMap.fst : C(Sph e × Y, Sph e)) (sphereClass R e) *
        ringPull R ContinuousMap.snd b = 0) :
    a = 0 ∧ b = 0 := by
  let x₀ := Classical.arbitrary (Sph e)
  have ha : a = 0 := by
    let j : C(Y, Sph e × Y) := (ContinuousMap.const Y x₀).prodMk (.id Y)
    have h' := congrArg (ringPull R j) h
    rw [map_add, map_mul, ← ringPull_comp, map_zero] at h'
    have h₁ : (ContinuousMap.snd : C(Sph e × Y, Y)).comp j = .id Y := rfl
    have h₂ : ringPull R j (ringPull R ContinuousMap.fst (sphereClass R e)) = 0 := by
      refine (ringPull_comp R _ _ _).symm.trans ?_
      exact ringPull_const R x₀ e.succ_ne_zero _
    rwa [h₁, ringPull_id, h₂, zero_mul, add_zero] at h'
  refine ⟨ha, DFinsupp.ext fun m => ?_⟩
  rw [ha, map_zero, zero_add, sphereClass, ringPull_cohomologyOf] at h
  have h₁ := congrArg (fun z : CohomologyRing R (TopCat.of (Sph e × Y)) => z (m + (e + 1))) h
  simp only at h₁
  rw [cohomologyOf_mul_apply (add_comm (e + 1) m), ringPull_apply_degree] at h₁
  have h₂ : (sphProdEquiv x₀ m).symm ((0 : CohomologyGroup R (TopCat.of Y) (m + (e + 1))), b m) =
      0 := by
    rw [sphProdEquiv_symm_apply, map_zero, zero_add]
    exact h₁
  exact congrArg Prod.snd ((sphProdEquiv x₀ m).symm.map_eq_zero_iff.1 h₂)

/-! ### Gluing -/

variable {Z : Type} [TopologicalSpace Z] {U V W I : Set Z}

/-- **Gluing of cohomology classes.** Let `W` be the union of two open sets `U` and `V` with the
intersection `I`. Two classes on `U` and on `V` with the same restriction to `I` come from a class
on `W`. This is a part of the Mayer–Vietoris sequence. -/
theorem exists_ringPull_eq (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hW : W ⊆ U ∪ V) (hIU : I ⊆ U) (hIV : I ⊆ V) (hI : U ∩ V ⊆ I)
    (u : CohomologyRing R (TopCat.of U)) (v : CohomologyRing R (TopCat.of V))
    (h : ringPull R (ContinuousMap.inclusion hIU) u = ringPull R (ContinuousMap.inclusion hIV) v) :
    ∃ w, ringPull R (ContinuousMap.inclusion hUW) w = u ∧
      ringPull R (ContinuousMap.inclusion hVW) w = v := by
  classical
  let U' : Set W := {x | x.1 ∈ U}
  let V' : Set W := {x | x.1 ∈ V}
  let eU := subsetHomeomorph hUW U' fun _ => Iff.rfl
  let eV := subsetHomeomorph hVW V' fun _ => Iff.rfl
  let eI := interHomeomorph hUW hIU hIV hI
  have key (n : ℕ) : ∃ w : CohomologyGroup R (TopCat.of W) n,
      degPull R (ContinuousMap.inclusion hUW) n w = u n ∧
        degPull R (ContinuousMap.inclusion hVW) n w = v n := by
    have hn : degPull R (ContinuousMap.inclusion hIU) n (u n) =
        degPull R (ContinuousMap.inclusion hIV) n (v n) := by
      rw [← ringPull_apply_degree, h, ringPull_apply_degree]
    have hz : baseFromProd (Y := TopCat.of W) (M := ModuleCat.of R R) U' V' n
        (degPull R (eU : C(U', U)) n (u n), degPull R (eV : C(V', V)) n (v n)) = 0 := by
      refine (LinearMap.coprod_apply _ _ _).trans ?_
      have e₁ : degPull R (ContinuousMap.inclusion inter_subset_left) n
          (degPull R (eU : C(U', U)) n (u n)) =
          degPull R (eI : C(↥(U' ∩ V'), I)) n (degPull R (ContinuousMap.inclusion hIU) n (u n)) :=
        (degPull_comp R (eU : C(U', U)) (ContinuousMap.inclusion inter_subset_left) n _).symm.trans
          (degPull_comp R (ContinuousMap.inclusion hIU) (eI : C(↥(U' ∩ V'), I)) n _)
      have e₂ : degPull R (ContinuousMap.inclusion inter_subset_right) n
          (degPull R (eV : C(V', V)) n (v n)) =
          degPull R (eI : C(↥(U' ∩ V'), I)) n (degPull R (ContinuousMap.inclusion hIV) n (v n)) :=
        (degPull_comp R (eV : C(V', V)) (ContinuousMap.inclusion inter_subset_right) n _).symm.trans
          (degPull_comp R (ContinuousMap.inclusion hIV) (eI : C(↥(U' ∩ V'), I)) n _)
      rw [LinearMap.neg_apply]
      exact add_neg_eq_zero.2 (e₁.trans ((congrArg _ hn).trans e₂.symm))
    obtain ⟨w, hw⟩ := (exact_baseToProd_baseFromProd (Y := TopCat.of W) (M := ModuleCat.of R R)
      (U := U') (V := V') (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => hW x.2) n _).1 hz
    refine ⟨w, (degPullEquiv R eU.toHomotopyEquiv n).injective ?_,
      (degPullEquiv R eV.toHomotopyEquiv n).injective ?_⟩
    · exact (degPull_comp R _ _ n w).symm.trans (congrArg Prod.fst hw)
    · exact (degPull_comp R _ _ n w).symm.trans (congrArg Prod.snd hw)
  choose w hw₁ hw₂ using key
  let s : Finset ℕ := u.support ∪ v.support
  have hf {A : Set Z} (hA : A ⊆ W) (y : CohomologyRing R (TopCat.of A)) (hy : y.support ⊆ s)
      (hw : ∀ n, degPull R (ContinuousMap.inclusion hA) n (w n) = y n) :
      ringPull R (ContinuousMap.inclusion hA) (∑ n ∈ s, cohomologyOf n (w n)) = y := by
    rw [map_sum]
    simp_rw [ringPull_cohomologyOf, hw]
    refine Eq.trans ?_ (DirectSum.sum_support_of y)
    refine (Finset.sum_subset hy fun n _ hn => ?_).symm
    rw [DFinsupp.notMem_support_iff.1 hn, map_zero]
  exact ⟨_, hf hUW u Finset.subset_union_left hw₁, hf hVW v Finset.subset_union_right hw₂⟩

end TopComb.ConfigurationCohomology
