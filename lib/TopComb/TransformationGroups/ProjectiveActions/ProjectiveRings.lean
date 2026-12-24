module

public import TauCeti.Geometry.Manifold.Instances.QuaternionicProjectiveSpace
public import TopComb.BorelCech.CircleGysin
public import TopComb.BorelCech.GysinFree
public import TopComb.Cech.ProjectiveRingGysin
public import TopComb.CechBorel.DualityFibre
public import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology
public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.TransformationGroups.ProjectiveActions.CoordinateSubspaces

/-!
# The cohomology rings of the complex and quaternionic projective spaces

Let the group `G` have a Thom class of degree `d ≥ 2` with coefficients in a commutative ring `R`
(the circle, `d = 2`; the unit quaternions, `d = 4`). If `G` acts freely on a compact connected
space `P` whose cohomology is that of a sphere of dimension `d (h + 1) - 1`, then the powers
`1, e, …, eʰ` of the Euler class are a basis of `Ȟ^*(P/G; R)`, by the Gysin sequence.

* `TopComb.Cech.isCohomologyProjectiveSpace_of_free`: `Ȟ^*(P/G; R) = R[e]/(eʰ⁺¹)`;
* `TopComb.Cech.isCohomologyProjectiveSpace_complexProjectiveSpace`: `ℂPʰ ∼ Pʰ(2)` over every
  commutative ring `R`;
* `TopComb.Cech.isCohomologyProjectiveSpace_quaternionicProjectiveSpace`: `ℚPʰ ∼ Pʰ(4)` over every
  commutative ring `R`.

These are the examples of the spaces `X ∼_R Pʰ(n)` of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Section VII.3 (p. 378).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction Metric TauCeti
open TopComb.Cech.EvenThom TopComb.BorelCech
open scoped Quaternion RightActions

namespace TopComb.Cech

section Basis

variable {R : Type*} [CommRing R] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

/-- Homogeneous classes `β₀, …, β_h` of the degrees `0, d, …, d h` that are bases of the groups of
these degrees are a basis of `⨁ᵢ Vᵢ`, if the other groups vanish. -/
theorem bijective_sum_of_bijective_smul {h d : ℕ} (hd : 1 ≤ d) (β : ∀ k, V (d * k))
    (h1 : ∀ k ≤ h, Function.Bijective fun r : R => r • β k)
    (h2 : ∀ i, (∀ k ≤ h, i ≠ d * k) → Subsingleton (V i)) :
    Function.Bijective fun c : Fin (h + 1) → R => ∑ j, c j • DirectSum.of V (d * j) (β j) := by
  classical
  have e : ∀ (c : Fin (h + 1) → R) (j : Fin (h + 1)),
      (∑ i : Fin (h + 1), c i • DirectSum.of V (d * i) (β i)) (d * j) = c j • β j := fun c j => by
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
    · exact (DFinsupp.smul_apply _ _ _).trans (congrArg _ (DirectSum.of_eq_same _ (β j)))
    · intro i _ hij
      exact (DFinsupp.smul_apply _ _ _).trans ((congrArg _ (DirectSum.of_eq_of_ne (d * i) (d * j)
        (β i) fun h => hij (Fin.ext (Nat.eq_of_mul_eq_mul_left hd h.symm)))).trans (smul_zero _))
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨fun c c' h' => funext fun j => ?_, fun x => ?_⟩
  · have h3 := congrArg (fun x : DirectSum ℕ V => x (d * j)) h'
    dsimp only at h3
    rw [e, e] at h3
    exact (h1 j (by omega)).1 h3
  · choose c hc using fun j : Fin (h + 1) => (h1 j (by omega)).2 (x (d * j))
    refine ⟨c, DFinsupp.ext fun i => ?_⟩
    by_cases hi : ∃ k ≤ h, i = d * k
    · obtain ⟨k, hk, rfl⟩ := hi
      exact (e c ⟨k, by omega⟩).trans (hc ⟨k, by omega⟩)
    · push Not at hi
      have := h2 i hi
      exact Subsingleton.elim _ _

end Basis

section Free

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type} [CommRing R] {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{0, 0} R) d}
  {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] [T2Space P]
  [CompactSpace P] [ConnectedSpace P]

/-- **The cohomology ring of the orbit space of a free action on a sphere.** Let `G` have a Thom
class of degree `d ≥ 2` over `R` and act freely on a compact connected space `P` such that
`Ȟⁱ(P; R) = 0` for `i ≠ 0, d (h + 1) - 1`, and let `Ȟⁱ(P/G; R) = 0` for `i > d h`. Then
`Ȟ^*(P/G; R) = R[e]/(eʰ⁺¹)`, where `e` is of degree `d`. -/
theorem isCohomologyProjectiveSpace_of_free (hT : IsThomGroup G V) (hd : 2 ≤ d)
    (hfree : ∀ (g : G) (x : P), g • x = x → g = 1) {h : ℕ}
    (hP : ∀ i, i ≠ 0 → i + 1 ≠ d * (h + 1) → Subsingleton (CohomologyGroup R P i))
    (hbig : ∀ i, d * h < i → Subsingleton (CohomologyGroup R (orbitRel.Quotient G P) i)) :
    IsCohomologyProjectiveSpace R (orbitRel.Quotient G P) h d := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ConnectedSpace (orbitRel.Quotient G P) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have hB : Finitistic (orbitRel.Quotient G P) := finitistic_of_compactSpace
  let N := Smith.fieldCoeff.{0, 0} R
  have hK : IsClosed (∅ : Set (orbitRel.Quotient G P)) := isClosed_empty
  have hu := isThom_freeThomClass hT hfree hB hK
  let e : CohomologyGroup R (orbitRel.Quotient G P) d :=
    FreeGysin.euler (freeThomClass hT hfree hB)
  have hP' : ∀ i, i ≠ 0 → i + 1 ≠ d * (h + 1) →
      Subsingleton (cohomology PUnit.{1} P (orbitMk G P ⁻¹' ∅) N i) := hP
  -- the product with the Euler class
  have hinj : ∀ {i n : ℕ} (hi : d + i = n), i ≠ d * h → Function.Injective
      (FreeGysin.eulerCup N e ∅ hi) := fun {i n} hi hih => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hP' m (by omega) (by rw [Nat.mul_succ]; omega)
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨y, rfl⟩ := (FreeGysin.exact_boundary_eulerCup N hK hu hi a).1 ha
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : ∀ {i n : ℕ} (hi : d + i = n), n + 1 ≠ d * (h + 1) → Function.Surjective
      (FreeGysin.eulerCup N e ∅ hi) := fun {i n} hi hih b => by
    have := hP' n (by omega) hih
    exact (FreeGysin.exact_eulerCup_pullback N hK hu hi b).1 (Subsingleton.elim _ _)
  -- the powers of the Euler class
  let β : ∀ k, CohomologyGroup R (orbitRel.Quotient G P) (d * k) := fun k =>
    Nat.rec (one PUnit.{1} _ R) (fun k b => ringCup (by rw [Nat.mul_succ, Nat.add_comm]) e b) k
  have hβ : ∀ k, β (k + 1) = FreeGysin.eulerCup N e ∅ (by rw [Nat.mul_succ, Nat.add_comm]) (β k) :=
    fun k => rfl
  have h1 : ∀ k ≤ h, Function.Bijective fun r : R => r • β k := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨φ⟩ := nonempty_cohomology_zero_equiv (X := orbitRel.Quotient G P) N
      exact bijective_smul_one (φ.trans ULift.moduleEquiv)
    | succ k ih =>
      intro hk
      have hlt : d * k < d * h := Nat.mul_lt_mul_of_pos_left hk (by omega)
      have hne : d * (k + 1) + 1 ≠ d * (h + 1) := fun h0 => by
        have h3 : d ∣ d * (k + 1) + 1 := h0 ▸ dvd_mul_right _ _
        have h4 := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_mul_right d (k + 1))).1 h3)
        omega
      have h2 := (show Function.Bijective (FreeGysin.eulerCup N e ∅
        (by rw [Nat.mul_succ, Nat.add_comm] : d + d * k = d * (k + 1))) from
          ⟨hinj _ hlt.ne, hsurj _ hne⟩).comp (ih (by omega))
      refine (congrArg Function.Bijective (funext fun r => ?_)).mp h2
      exact (map_smul (FreeGysin.eulerCup N e ∅ _) r (β k)).trans (congrArg _ (hβ k).symm)
  have h2 : ∀ i, (∀ k ≤ h, i ≠ d * k) →
      Subsingleton (CohomologyGroup R (orbitRel.Quotient G P) i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases lt_or_ge (d * h) i with hlt | hle
      · exact hbig i hlt
      have h0 : i ≠ 0 := fun h0 => hi 0 (Nat.zero_le _) (by rw [h0, Nat.mul_zero])
      have hne : i + 1 ≠ d * (h + 1) := by rw [Nat.mul_succ]; omega
      rcases lt_or_ge i d with hid | hid
      · have := hP' i h0 hne
        exact (FreeGysin.injective_orbitPullback N hK hu hid).subsingleton
      · have := ih (i - d) (by omega) fun k hk hik => by
          have h3 : i = d * (k + 1) := by rw [Nat.mul_succ]; omega
          rcases Nat.lt_or_ge h (k + 1) with h4 | h4
          · have := Nat.mul_lt_mul_of_pos_left h4 (show 0 < d by omega)
            omega
          · exact hi (k + 1) h4 h3
        exact (hsurj (show d + (i - d) = i by omega) hne).subsingleton
  -- the powers in the cohomology ring
  have hpow : ∀ k, DirectSum.of (CohomologyGroup R (orbitRel.Quotient G P)) d e ^ k =
      DirectSum.of _ (d * k) (β k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', ih, of_mul_of_eq (n := d * (k + 1)) (by rw [Nat.mul_succ, Nat.add_comm])]
  refine (isTruncatedPolynomial_iff (by omega)).2 ⟨e, ?_⟩
  simp only [hpow]
  exact bijective_sum_of_bijective_smul (by omega) β h1 h2

end Free

section Spaces

variable (R : Type) [CommRing R] (h : ℕ)

/-- **The cohomology ring of `ℂPʰ`**: `Ȟ^*(ℂPʰ; R) = R[a]/(aʰ⁺¹)`, `deg a = 2`, for every
commutative ring `R` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.3,
p. 378). -/
theorem isCohomologyProjectiveSpace_complexProjectiveSpace :
    IsCohomologyProjectiveSpace R (ComplexProjectiveSpace h) h 2 := by
  have : ConnectedSpace (HopfSphere h) := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < 2 * (h + 1))) (0 : EuclideanSpace ℂ (Fin (h + 1))) zero_le_one)
  refine IsCohomologyProjectiveSpace.of_homeomorph (isCohomologyProjectiveSpace_of_free
    (isThomGroup_circle R) le_rfl (hopfSphere_free h) (fun i hi hin =>
      subsingleton_cohomology_hopfSphere h _ hi (by omega)) fun i hi => ?_)
    (hopfOrbitHomeomorph h).symm
  have := subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
    (isLocallyEuclidean_complexProjectiveSpace h) (Smith.fieldCoeff.{0, 0} R) hi
  exact (orbitCohomologyEquiv h (Smith.fieldCoeff.{0, 0} R) i).toEquiv.subsingleton

/-- The unit sphere `S⁴ʰ⁺³` of `ℍʰ⁺¹`, with the action `g • x = x g⁻¹` of the unit quaternions. -/
def QuaternionHopfSphere : Type := sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1

instance : TopologicalSpace (QuaternionHopfSphere h) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1))

instance : CompactSpace (QuaternionHopfSphere h) :=
  inferInstanceAs (CompactSpace (sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1))

instance : T2Space (QuaternionHopfSphere h) :=
  inferInstanceAs (T2Space (sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1))

/-- A unit quaternion as a point of the unit sphere of `ℍ`. -/
def unitarySphere (g : unitary ℍ[ℝ]) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨g.1, mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary g.2)⟩

theorem surjective_unitarySphere : Function.Surjective unitarySphere := fun q => by
  have h1 : q.1 * star q.1 = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 q.2, mul_one]
    rfl
  have h2 : star q.1 * q.1 = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 q.2, mul_one]
    rfl
  exact ⟨⟨q.1, Unitary.mem_iff.2 ⟨h2, h1⟩⟩, rfl⟩

/-- The product `x q` of a point `x` of the unit sphere of `ℍʰ⁺¹` and a unit quaternion `q`. -/
def hopfRightMul (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1)
    (q : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 :=
  x <• q

instance : MulAction (unitary ℍ[ℝ]) (QuaternionHopfSphere h) where
  smul g x := hopfRightMul h x (unitarySphere g⁻¹)
  one_smul x := Subtype.ext (PiLp.ext fun i => by
    change x.1 i * ((1 : unitary ℍ[ℝ])⁻¹ : unitary ℍ[ℝ]).1 = x.1 i
    rw [inv_one, OneMemClass.coe_one, mul_one])
  mul_smul g g' x := Subtype.ext (PiLp.ext fun i => by
    change x.1 i * ((g * g')⁻¹ : unitary ℍ[ℝ]).1 =
      x.1 i * (g'⁻¹ : unitary ℍ[ℝ]).1 * (g⁻¹ : unitary ℍ[ℝ]).1
    rw [mul_inv_rev, mul_assoc]
    rfl)

theorem quaternionHopf_smul_apply (g : unitary ℍ[ℝ]) (x : QuaternionHopfSphere h)
    (i : Fin (h + 1)) : (g • x).1 i = x.1 i * (g⁻¹ : unitary ℍ[ℝ]).1 :=
  rfl

instance : ContinuousSMul (unitary ℍ[ℝ]) (QuaternionHopfSphere h) where
  continuous_smul := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h1 : Continuous fun x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 => x.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (h1.comp continuous_snd).mul
      ((continuous_subtype_val : Continuous fun g : unitary ℍ[ℝ] => g.1).comp
        (continuous_inv.comp continuous_fst))

/-- The unit quaternions act freely on the sphere. -/
theorem quaternionHopfSphere_free (g : unitary ℍ[ℝ]) (x : QuaternionHopfSphere h)
    (hg : g • x = x) : g = 1 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero (A := ℍ[ℝ]) x
  have h1 : x.1 i * (g⁻¹ : unitary ℍ[ℝ]).1 = x.1 i :=
    congrArg (fun y : QuaternionHopfSphere h => y.1 i) hg
  exact inv_eq_one.1 (Subtype.ext ((mul_eq_left₀ hi).1 h1))

theorem continuous_quotientMk_hopf :
    Continuous (Quotient.mk (orbitRel (unitary ℍ[ℝ]) (QuaternionHopfSphere h))) :=
  continuous_quotient_mk'

/-- The orbit space `S⁴ʰ⁺³/S³` is the quaternionic projective space `ℚPʰ`. -/
def quaternionHopfOrbitHomeomorph :
    orbitRel.Quotient (unitary ℍ[ℝ]) (QuaternionHopfSphere h) ≃ₜ QuaternionicProjectiveSpace h where
  toFun := Quotient.lift (fun x => QuaternionicProjectiveSpace.mk h x) fun x y ⟨g, hg⟩ =>
    (QuaternionicProjectiveSpace.mk_eq_mk_iff h x y).2 ⟨unitarySphere g⁻¹, hg⟩
  invFun := QuaternionicProjectiveSpace.lift h
    (fun x => Quotient.mk (orbitRel (unitary ℍ[ℝ]) (QuaternionHopfSphere h)) x) fun q x => by
      obtain ⟨g, hg⟩ := surjective_unitarySphere q
      exact Quotient.sound ⟨g⁻¹, by
        change hopfRightMul h x (unitarySphere g⁻¹⁻¹) = hopfRightMul h x q
        rw [inv_inv, hg]⟩
  left_inv x := Quotient.inductionOn x fun y => QuaternionicProjectiveSpace.lift_mk h _ _ y
  right_inv x := by
    induction x using QuaternionicProjectiveSpace.inductionOn with
    | h y => exact congrArg _ (QuaternionicProjectiveSpace.lift_mk h _ _ y)
  continuous_toFun := (QuaternionicProjectiveSpace.continuous_mk h).quotient_lift _
  continuous_invFun := (QuaternionicProjectiveSpace.isOpenQuotientMap_mk h).isQuotientMap
    |>.continuous_iff.2 ((continuous_quotientMk_hopf h).congr fun x =>
      (QuaternionicProjectiveSpace.lift_mk h _ _ x).symm)

theorem isLocallyEuclidean_quaternionicProjectiveSpace :
    IsLocallyEuclidean (4 * h) (QuaternionicProjectiveSpace h) :=
  isLocallyEuclidean_iff.2 fun x => by
    have h1 := isLocallyEuclideanAt_of_chartedSpace (E := Fin h → ℍ[ℝ]) x
    rwa [show Module.finrank ℝ (Fin h → ℍ[ℝ]) = 4 * h by
      rw [Module.finrank_pi_fintype]; simp [Quaternion.finrank_eq_four, mul_comm]] at h1

theorem finrank_quaternionHopf :
    Module.finrank ℝ (PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) = 4 * h + 3 + 1 := by
  rw [finrank_piLp_quaternion, Fintype.card_fin]
  ring

/-- **The cohomology ring of `ℚPʰ`**: `Ȟ^*(ℚPʰ; R) = R[a]/(aʰ⁺¹)`, `deg a = 4`, for every
commutative ring `R` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.3,
p. 378). -/
theorem isCohomologyProjectiveSpace_quaternionicProjectiveSpace :
    IsCohomologyProjectiveSpace R (QuaternionicProjectiveSpace h) h 4 := by
  have : ConnectedSpace (QuaternionHopfSphere h) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_quaternionHopf]
      exact_mod_cast (by omega : 1 < 4 * h + 3 + 1)) (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ])
        zero_le_one)
  have : T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) (QuaternionHopfSphere h)) :=
    t2Space_orbitRel_quotient
  refine IsCohomologyProjectiveSpace.of_homeomorph (isCohomologyProjectiveSpace_of_free
    (isThomGroup_unitQuaternion R) (by norm_num) (quaternionHopfSphere_free h) (fun i hi hin =>
      subsingleton_cohomology_sphere (E := PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) _
        (finrank_quaternionHopf h) hi (by omega)) fun i hi => ?_)
    (quaternionHopfOrbitHomeomorph h).symm
  exact subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
    ((isLocallyEuclidean_quaternionicProjectiveSpace h).homeomorph
      (quaternionHopfOrbitHomeomorph h).symm) (Smith.fieldCoeff.{0, 0} R) hi

end Spaces

end TopComb.Cech
