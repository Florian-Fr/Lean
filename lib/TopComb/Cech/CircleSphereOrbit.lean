module

public import TopComb.Cech.SmithGysinGeneral

/-!
# Orbit spaces of circle actions without fixed points on rational cohomology spheres

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.12 (p. 165):
"the Smith–Gysin sequence shows that `Ȟⁱ(Σ/S; ℚ) ≈ ℚ` for `i = 0, 2, …, n − 1` and `0`
otherwise".

Let the circle `T` act continuously, with finitely many orbit types (finitely many isotropy groups)
and without fixed points, on a paracompact Hausdorff space `Y` with finitistic orbit space `Y*`,
and let `Y` be a rational Čech cohomology `r`-sphere: `rk Ȟⁱ(Y; ℚ)` is `1` for `i = 0` and
`i = r` (`2` in degree `0` if `r = 0`) and `0` otherwise. Then `r` is odd and
`rk Ȟⁱ(Y*; ℚ) = 1` for `i = 0, 2, …, r − 1` and `0` otherwise
(`TopComb.Cech.odd_and_rankENat_orbit_of_sphere`). With `Y^T = ∅` the rational Smith–Gysin
sequence (10.5) reads `0 → Ȟ⁰(Y*) → Ȟ⁰(Y) → 0` and
`⋯ → Ȟⁱ⁺¹(Y*) → Ȟⁱ⁺¹(Y) → Ȟⁱ(Y*) → Ȟⁱ⁺²(Y*) → Ȟⁱ⁺²(Y) → ⋯`, and Proposition III.10.7 gives
`Ȟⁱ(Y*; ℚ) = 0` for `i ≥ r`.
-/

@[expose] public section

noncomputable section

open Set MulAction
open scoped Pointwise

universe u v w

namespace TopComb.Cech

section Algebra

variable {R : Type v} [Ring R] {A B C D : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- **A map between two zeros of an exact sequence is bijective**: in an exact sequence
`A → B → C → D` with `A = 0` and `D = 0`, the map `B → C` is bijective. -/
theorem bijective_of_exact_of_subsingleton {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) [Subsingleton A] [Subsingleton D] :
    Function.Bijective g := by
  refine ⟨(injective_iff_map_eq_zero g).2 fun x hx => ?_, fun y =>
    (hgh y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨a, rfl⟩ := (hfg x).1 hx
  rw [Subsingleton.elim a 0, map_zero]

end Algebra

/-- **The counting step of the Gysin sequence of a fixed point free circle action**: ranks
`f i = rk Ȟⁱ(Y*)` with `f 0 = rk Ȟ⁰(Y)`, `f 1 = 0` if `r ≥ 2`, `f (i + 2) = f i` for `i + 2 < r`,
`f i = 0` for `i ≥ r` and `f (r − 1) = rk Ȟʳ(Y) = 1` force `r` odd and
`f i = 1` for even `i < r`, `0` otherwise. -/
theorem odd_and_eq_of_gysin_ranks {r : ℕ} {f : ℕ → ℕ∞}
    (h0 : f 0 = (((1 : ℕ) + (if 0 = r then 1 else 0) : ℕ) : ℕ∞)) (h1 : 2 ≤ r → f 1 = 0)
    (hstep : ∀ i, i + 2 < r → f (i + 2) = f i) (hvan : ∀ i, r ≤ i → f i = 0)
    (htop : 1 ≤ r → f (r - 1) = 1) :
    Odd r ∧ ∀ i, f i = ((if Even i ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have hr : r ≠ 0 := by
    rintro rfl
    have := (hvan 0 le_rfl).symm.trans h0
    norm_num at this
  have hlt : ∀ i, i < r → f i = ((if Even i then 1 else 0 : ℕ) : ℕ∞) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i, ih, hi with
      | 0, _, _ => rw [h0, ite_eq_right (Ne.symm hr)]; norm_num
      | 1, _, hi => rw [h1 hi, ite_eq_right Nat.not_even_one]; rfl
      | i + 2, ih, hi =>
        rw [hstep i hi, ih i (by omega) (by omega)]
        simp only [Nat.even_add, even_two, iff_true]
  have hodd : Odd r := by
    have h := (hlt (r - 1) (by omega)).symm.trans (htop (by omega))
    by_cases he : Even (r - 1)
    · obtain ⟨m, hm⟩ := he
      exact ⟨m, by omega⟩
    · rw [ite_eq_right he] at h
      norm_num at h
  refine ⟨hodd, fun i => ?_⟩
  by_cases hi : i < r
  · rw [hlt i hi]
    simp only [hi, and_true]
  · rw [hvan i (not_lt.1 hi), ite_eq_right fun h => hi h.2]
    rfl

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]

/-- **The orbit space of a fixed point free circle action on a rational cohomology sphere**
(Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.12, p. 165):
let the circle act continuously with finitely many isotropy groups and no fixed points on a
paracompact Hausdorff space `Y` with finitistic orbit space `Y*`. If `Y` is a rational Čech
cohomology `r`-sphere, then `r` is odd and `rk Ȟⁱ(Y*; ℚ)` is `1` for `i = 0, 2, …, r − 1` and `0`
otherwise. -/
theorem odd_and_rankENat_orbit_of_sphere (hfin : (range fun y : Y => stabilizer Circle y).Finite)
    (hB : Finitistic (orbitRel.Quotient Circle Y)) (hfix : fixedPoints Circle Y = ∅) {r : ℕ}
    (hY : ∀ i, rankENat ℚ (cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} ℚ) i) =
      (((if i = 0 then 1 else 0) + (if i = r then 1 else 0) : ℕ) : ℕ∞)) :
    Odd r ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle Y) ∅
      (Smith.fieldCoeff.{0, u} ℚ) i) = ((if Even i ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := Y)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := Y)
  set M := Smith.fieldCoeff.{0, u} ℚ
  have hS : (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) = ∅ := by
    rw [hfix, image_empty, union_self]
  have : IsEmpty (fixedPoints Circle Y) := by
    rw [hfix]
    infer_instance
  have hF : ∀ i, Subsingleton (cohomology PUnit.{1} (fixedPoints Circle Y)
      (Subtype.val ⁻¹' (∅ : Set Y)) M i) := fun i =>
    subsingleton_cohomology_of_isEmpty _ .rel M i
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have hA : ∀ g : Circle, g • (∅ : Set Y) ⊆ ∅ := smul_empty_subset
  have hS₀ := subsingleton_cohomology_orbitCylAug_rational M N hH hB (k := 0) (by norm_num)
  have hS₁ := subsingleton_cohomology_orbitCylAug_rational M N hH hB (k := 1) (by norm_num)
  have hX : ∀ i, r < i → Subsingleton (cohomology PUnit.{1} Y ∅ M i) := fun i hi =>
    Smith.subsingleton_of_rankENat_eq_zero (by
      rw [hY i, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl)
  have hvan := (subsingleton_fixed_orbit_of_vanishing_rational hA isClosed_empty hB hfin M
    hX).2
  set ψ := rationalThomIso M N hH hB
  -- the ranks of the orbit space, relative to the empty image of the fixed set
  set f : ℕ → ℕ∞ := fun i => rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle Y)
    (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) M i) with hf
  have hrk0 : f 0 = (((1 : ℕ) + (if 0 = r then 1 else 0) : ℕ) : ℕ∞) := by
    have hinj := injective_smithGysinPullback_zero M hA isClosed_empty hS₀
    have hex := exact_smithGysinPullback_restrict_zero M hA isClosed_empty hS₁
    have hsurj : Function.Surjective (smithGysinPullback M (A := (∅ : Set Y)) 0) := fun y =>
      (hex y).1 (Subsingleton.elim _ _)
    simp only [hf]
    rw [rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩), hY 0, ite_eq_left rfl]
  have hrk1 : 2 ≤ r → f 1 = 0 := by
    intro hr
    have hex := exact_smithGysinFixedConnecting_pullback_zero M hA isClosed_empty hS₁
    have hinj : Function.Injective (smithGysinPullback M (A := (∅ : Set Y)) 1) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := (hex x).1 hx
      rw [Subsingleton.elim a 0, map_zero]
    have : Subsingleton (cohomology PUnit.{1} Y ∅ M 1) :=
      Smith.subsingleton_of_rankENat_eq_zero (by
        rw [hY 1, ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl)
    have := hinj.subsingleton
    exact rankENat_eq_zero
  have hstep : ∀ i, i + 2 < r → f (i + 2) = f i := by
    intro i hi
    have h1 : Subsingleton (cohomology PUnit.{1} Y ∅ M (i + 1)) :=
      Smith.subsingleton_of_rankENat_eq_zero (by
        rw [hY (i + 1), ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl)
    have h2 : Subsingleton (cohomology PUnit.{1} Y ∅ M (i + 2)) :=
      Smith.subsingleton_of_rankENat_eq_zero (by
        rw [hY (i + 2), ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl)
    have hbij := bijective_of_exact_of_subsingleton
      (exact_smithGysin₂ M hA isClosed_empty ψ i) (exact_smithGysin₃ M hA isClosed_empty ψ i)
    have := rankENat_congr (LinearEquiv.ofBijective _ hbij)
    rw [rankENat_prod, rankENat_eq_zero (A := cohomology PUnit.{1} (fixedPoints Circle Y)
      (Subtype.val ⁻¹' (∅ : Set Y)) M (i + 1)), add_zero] at this
    exact this.symm
  have hvan' : ∀ i, r ≤ i → f i = 0 := fun i hi => by
    have := hvan i hi
    exact rankENat_eq_zero
  have htop : 1 ≤ r → f (r - 1) = 1 := by
    intro hr
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    have h1 := hvan (i + 1) le_rfl
    have h2 := hvan (i + 2) (by omega)
    have hbij := bijective_of_exact_of_subsingleton
      (exact_smithGysin₁ M hA isClosed_empty ψ i) (exact_smithGysin₂ M hA isClosed_empty ψ i)
    have := rankENat_congr (LinearEquiv.ofBijective _ hbij)
    rw [rankENat_prod, rankENat_eq_zero (A := cohomology PUnit.{1} (fixedPoints Circle Y)
      (Subtype.val ⁻¹' (∅ : Set Y)) M (i + 1)), add_zero, hY (i + 1), ite_eq_right (by omega),
      ite_eq_left rfl] at this
    rw [Nat.add_sub_cancel]
    exact this.symm
  have key := odd_and_eq_of_gysin_ranks hrk0 hrk1 hstep hvan' htop
  simp only [hf] at key
  rw [hS] at key
  exact key

omit [T2Space Y] [ParacompactSpace Y] [ContinuousSMul Circle Y] in
/-- **The orbit space of the empty circle space** (the case `r = −1` of Bredon, proof of Theorem
III.10.12, p. 165): if `Y` is empty, then `Ȟⁱ(Y*; M) = 0` for all `i`. -/
theorem subsingleton_cohomology_orbit_of_isEmpty [IsEmpty Y] {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (i : ℕ) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle Y) ∅ M i) := by
  have : IsEmpty (orbitRel.Quotient Circle Y) :=
    ⟨fun q => Quotient.inductionOn q fun y => isEmptyElim y⟩
  exact subsingleton_cohomology_of_isEmpty _ .rel M i

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **The orbit space of a fixed point free circle subgroup acting on a rational cohomology
sphere** (Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.12,
p. 165, for the circle subgroup `S` of `Tᵏ`): let `G` act continuously with finitely many isotropy
groups on a paracompact Hausdorff space `Y`, let `S` be the image of a continuous homomorphism
`φ : Circle → G`, and let `S` act without fixed points and with finitistic orbit space `Y/S`. If
`Y` is a rational Čech cohomology `r`-sphere, then `r` is odd and `rk Ȟⁱ(Y/S; ℚ)` is `1` for
`i = 0, 2, …, r − 1` and `0` otherwise. -/
theorem odd_and_rankENat_orbit_of_sphere_range (φ : Circle →* G) (hφ : Continuous φ)
    (hfin : (range fun y : Y => stabilizer G y).Finite)
    (hB : Finitistic (orbitRel.Quotient φ.range Y)) (hfix : fixedPoints φ.range Y = ∅) {r : ℕ}
    (hY : ∀ i, rankENat ℚ (cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} ℚ) i) =
      (((if i = 0 then 1 else 0) + (if i = r then 1 else 0) : ℕ) : ℕ∞)) :
    Odd r ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient φ.range Y) ∅
      (Smith.fieldCoeff.{0, u} ℚ) i) = ((if Even i ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  let : MulAction Circle Y := MulAction.compHom Y φ
  have : ContinuousSMul Circle Y :=
    ⟨(continuous_smul : Continuous fun p : G × Y => p.1 • p.2).comp
      ((hφ.comp continuous_fst).prodMk continuous_snd)⟩
  have hfin' : (range fun y : Y => stabilizer Circle y).Finite := by
    refine (hfin.image (Subgroup.comap φ)).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨stabilizer G y, ⟨y, rfl⟩, Subgroup.ext fun w => Iff.rfl⟩
  have hto : ∀ x y : Y, orbitRel Circle Y x y → orbitMk φ.range Y x = orbitMk φ.range Y y :=
    fun x y h => by
      obtain ⟨w, hw⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
      rw [← hw]
      exact orbitMk_smul (⟨φ w, MonoidHom.mem_range.2 ⟨w, rfl⟩⟩ : φ.range) y
  have hinv : ∀ x y : Y, orbitRel φ.range Y x y → orbitMk Circle Y x = orbitMk Circle Y y :=
    fun x y h => by
      obtain ⟨s, hs⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
      obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 s.2
      have : w • y = x := by
        change φ w • y = x
        rw [hw]
        exact hs
      rw [← this]
      exact orbitMk_smul w y
  let e : orbitRel.Quotient Circle Y ≃ₜ orbitRel.Quotient φ.range Y :=
    { toFun := Quotient.lift (orbitMk φ.range Y) hto
      invFun := Quotient.lift (orbitMk Circle Y) hinv
      left_inv := fun ξ => Quotient.inductionOn ξ fun _ => rfl
      right_inv := fun ξ => Quotient.inductionOn ξ fun _ => rfl
      continuous_toFun := (orbitMk φ.range Y).continuous.quotient_lift _
      continuous_invFun := (orbitMk Circle Y).continuous.quotient_lift _ }
  have hfix' : fixedPoints Circle Y = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have : y ∈ fixedPoints φ.range Y := fun s => by
      obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 s.2
      change (s : G) • y = y
      rw [← hw]
      exact hy w
    rw [hfix] at this
    exact this
  obtain ⟨hodd, hrk⟩ := odd_and_rankENat_orbit_of_sphere hfin' (hB.of_homeomorph e.symm) hfix' hY
  refine ⟨hodd, fun i => ?_⟩
  rw [← hrk i]
  exact rankENat_congr (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) i e
    (preimage_empty)).toLinearEquiv

end Subgroup

end TopComb.Cech
