module

public import TopComb.TransformationGroups.TorusCircleActions
public import TopComb.TransformationGroups.PGroupNormalizer
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.ToralProductLattice

/-!
# Toral actions on tori are products: Theorem IV.9.5

Theorem IV.9.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 216: for a toral group `G` acting effectively on `M = Tᵏ`, the orbit map `M → M*` is a
trivial principal `G`-fibration, `M ≅ G × M*`. The book reduces to a circle group and uses the
homotopy sequence, Smith theory on the universal covering of `M*`, the Gysin sequence and a
classifying map to `CP^∞`. Here the proof constructs an equivariant map `M → G` directly, without
classifying spaces; the Smith theory enters in the same place, through Theorem III.7.11 on `ℝᵏ`.

* `exists_apply_eq_of_pow_eq_one`: a homeomorphism of prime period of `ℝᵏ` has a fixed point
  (Theorem III.7.11).
* `exists_isLiftedAction`: with `Tʳ ≅ G` through `φ` and `E = φ ∘ p : ℝʳ → G`, the action lifts
  to an action `Φ` of `ℝʳ` on `ℝᵏ` commuting with the translations by `ℤᵏ` (Theorem I.9.1).
  An element `n ∈ ℤʳ` acts by the translation by `L n = Φ (n, 0) ∈ ℤᵏ`
  (`IsLiftedAction.apply_eq_add`).
* `IsLiftedAction.eq_one_of_apply_zero_eq_smul`: if `L n = p w` with `w ∈ ℤᵏ` and `p` prime, then
  `y ↦ Φ (n / p, y) − w` has period `p`, so it has a fixed point, and freeness of the action
  (Theorem IV.9.3) gives `n / p ∈ ℤʳ`. Hence `L : ℤʳ → ℤᵏ` has a left inverse `R`
  (`IsLiftedAction.exists_realExt`, from `exists_comp_eq_id_of_prime_dvd`): this replaces the
  book's statement that `π₁(M*)` is free abelian and `0 → π₁(S¹) → π₁(M) → π₁(M*) → 0` splits.
* `IsLiftedAction.exists_average`: with `R'` the real extension of `R`, the function
  `s ↦ R' (Φ (s, y)) − s` is invariant under `ℤʳ`; its mean `F y` over `Tʳ` (Haar measure)
  satisfies `F (Φ (t, y)) = F y + t`.
* `exists_equivariant_map`: `F` descends to a map `Tᵏ → G` with `F (g x) = g F(x)`.
* `exists_homeomorph_prod_of_equivariant`: such a map gives the equivariant homeomorphism
  `x ↦ (F x, G x)` of `X` onto `G × X/G`, for any compact group acting on a compact Hausdorff space.
* `exists_homeomorph_prod_orbitRel_quotient`: **Theorem IV.9.5**, for a compact connected
  commutative Lie group `G` acting continuously and effectively on `Tᵏ`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction MeasureTheory

namespace TopComb.Torus

variable {k r : ℕ}

/-! ### Fixed points of periodic homeomorphisms of `ℝᵏ` -/

/-- **Euclidean spaces are mod `p` acyclic**: `ℝᵏ` is contractible. -/
theorem isModCohomologyDisk_euclideanSpace (p : ℕ) [Fact p.Prime] :
    Cech.IsModCohomologyDisk p (EuclideanSpace ℝ (Fin k)) ∅ 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv (EuclideanSpace ℝ (Fin k)) PUnit.{1}
  intro i
  rw [← Cech.isModCohomologyDisk_of_subsingleton (p := p) (X := PUnit.{1}) i]
  exact congrArg Cardinal.toENat (Cech.cohomologyIsoOfHomotopyEquiv .rel
    (Smith.fieldCoeff.{0, 0} (ZMod p)) i e).toLinearEquiv.rank_eq.symm

/-- **Homeomorphisms of prime period of `ℝᵏ` have fixed points** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem III.7.11 (p. 145), for the group of order `p` generated
by `h`, acting on the finitistic mod `p` acyclic space `ℝᵏ`). -/
theorem exists_apply_eq_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime]
    (h : EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k)) (hh : h ^ p = 1) :
    ∃ y, h y = y := by
  rcases eq_or_ne h 1 with rfl | hne
  · exact ⟨0, rfl⟩
  have hH : Nat.card (Subgroup.zpowers h) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hh hne]
  have : Finite (Subgroup.zpowers h) :=
    Nat.finite_of_card_ne_zero (by rw [hH]; exact hp.out.ne_zero)
  have hgen : ∀ g : Subgroup.zpowers h, g ∈ Subgroup.zpowers ⟨h, Subgroup.mem_zpowers h⟩ := by
    intro g
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
    exact Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext (by simpa using hn)⟩
  obtain ⟨r, hr, hD, -⟩ := Cech.prime_fixed_isModCohomologyDisk hH
    (h₀ := ⟨h, Subgroup.mem_zpowers h⟩) hgen
    (Cech.finitistic_of_chartedSpace (E := EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)))
    isClosed_empty
    (fun _ ↦ by simp) (isModCohomologyDisk_euclideanSpace p)
  rw [preimage_empty, show r = 0 by omega] at hD
  obtain ⟨⟨y, hy⟩⟩ := Cech.nonempty_of_isModCohomologyDisk hD
  exact ⟨y, hy ⟨h, Subgroup.mem_zpowers h⟩⟩


/-! ### The lifted action of `ℝʳ` -/

section Lift

variable {G : Type*} [Group G] [MulAction G (Fin k → AddCircle (1 : ℝ))]

/-- **A lifted action of `ℝʳ`** on `ℝᵏ` along `E : ℝʳ → G`: `Φ (t, ·)` covers `E t` acting on
`Tᵏ`, commutes with the translations by `ℤᵏ`, and `Φ` is an action of the additive group `ℝʳ`. -/
structure IsLiftedAction (E : EuclideanSpace ℝ (Fin r) → G)
    (Φ : C(EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))) :
    Prop where
  zero : ∀ y, Φ (0, y) = y
  proj : ∀ t y, cover k (Φ (t, y)) = E t • cover k y
  add_lattice : ∀ t y m, cover k m = 0 → Φ (t, y + m) = Φ (t, y) + m
  add : ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y))

/-- **The lifted action of `ℝʳ`**: for a continuous homomorphism `E : ℝʳ → G`, the map
`(t, y) ↦ E t • p y` lifts to an action `Φ` of `ℝʳ` on `ℝᵏ` by maps commuting with the
translations by `ℤᵏ` (the covering action of Theorem I.9.1 for the covering group `ℝʳ`). -/
theorem exists_isLiftedAction [TopologicalSpace G]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] (E : C(EuclideanSpace ℝ (Fin r), G))
    (hE₀ : E 0 = 1)
    (hE : ∀ s t, E (s + t) = E s * E t) :
    ∃ Φ : C(EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)),
      IsLiftedAction (k := k) E Φ := by
  obtain ⟨Φ, h₀, hp, hm⟩ := exists_lift_prod (k := k) E (s₀ := 0) hE₀
  refine ⟨Φ, h₀, hp, hm, fun s t y ↦ ?_⟩
  have := isCoveringMap_cover.eq_of_comp_eq
    (g₁ := fun q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k) ↦ Φ (q.1 + t, q.2))
    (g₂ := fun q ↦ Φ (q.1, Φ (t, q.2))) (by fun_prop) (by fun_prop)
    (funext fun q ↦ by simp [hp, hE, mul_smul]) (0, 0) (by simp [h₀])
  exact congrFun this (s, y)

variable {E : EuclideanSpace ℝ (Fin r) → G}
  {Φ : C(EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))}

/-- **Kernel elements act by translations**: if `E n = 1`, then `Φ (n, ·)` covers the identity
of `Tᵏ` and is the translation by `Φ (n, 0) ∈ ℤᵏ`. -/
theorem IsLiftedAction.apply_eq_add (hΦ : IsLiftedAction E Φ) {n : EuclideanSpace ℝ (Fin r)}
    (hn : E n = 1) (y : EuclideanSpace ℝ (Fin k)) : Φ (n, y) = y + Φ (n, 0) := by
  have := lift_sub_lift (f₁ := fun y ↦ Φ (n, y)) (f₂ := id) (by fun_prop) continuous_id
    (fun y ↦ by simp [hΦ.proj, hn]) y
  rw [id, id, sub_zero] at this
  rw [← this]
  abel

/-- The translation `Φ (n, 0)` of a kernel element lies in `ℤᵏ`. -/
theorem IsLiftedAction.cover_apply_zero (hΦ : IsLiftedAction E Φ) {n : EuclideanSpace ℝ (Fin r)}
    (hn : E n = 1) : cover k (Φ (n, 0)) = 0 := by
  rw [hΦ.proj, hn, one_smul, map_zero]

/-- **The Smith step**: let the lifted action come from a free action of `G`. If `E n = 1` and
`Φ (n, 0) = p w` with `w ∈ ℤᵏ` and `p` prime, then `E (n / p) = 1`. The map
`y ↦ Φ (n / p, y) − w` is a homeomorphism of `ℝᵏ` of period `p`; by Theorem III.7.11 it has a
fixed point `y`, so `E (n / p)` fixes `p y`. -/
theorem IsLiftedAction.eq_one_of_apply_zero_eq_smul (hΦ : IsLiftedAction E Φ)
    (hfree : ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1) {p : ℕ}
    [hp : Fact p.Prime]
    {n : EuclideanSpace ℝ (Fin r)} (hn : E n = 1) {w : EuclideanSpace ℝ (Fin k)}
    (hw : cover k w = 0) (h : Φ (n, 0) = (p : ℝ) • w) : E ((p : ℝ)⁻¹ • n) = 1 := by
  set a := (p : ℝ)⁻¹ • n
  have hjw : ∀ j : ℕ, cover k ((j : ℝ) • w) = 0 := fun j ↦ by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, hw, smul_zero]
  let f : EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) :=
    { toFun := fun y ↦ Φ (a, y) - w
      invFun := fun y ↦ Φ (-a, y + w)
      left_inv := fun y ↦ by
        simp only [sub_add_cancel, ← hΦ.add, neg_add_cancel, hΦ.zero]
      right_inv := fun y ↦ by
        simp only [← hΦ.add, add_neg_cancel, hΦ.zero, add_sub_cancel_right]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hpow : ∀ j : ℕ, ∀ y, (f ^ j) y = Φ ((j : ℝ) • a, y) - (j : ℝ) • w := by
    intro j
    induction j with
    | zero => intro y; simp [hΦ.zero]
    | succ j ih =>
      intro y
      rw [pow_succ', Homeomorph.mul_apply, ih]
      change Φ (a, Φ ((j : ℝ) • a, y) - (j : ℝ) • w) - w = _
      rw [sub_eq_add_neg (Φ ((j : ℝ) • a, y)),
        hΦ.add_lattice _ _ _ (by rw [map_neg, hjw, neg_zero]), ← hΦ.add,
        show ((j + 1 : ℕ) : ℝ) • a = a + (j : ℝ) • a by
          push_cast; rw [add_smul, one_smul, add_comm],
        show ((j + 1 : ℕ) : ℝ) • w = (j : ℝ) • w + w by push_cast; rw [add_smul, one_smul]]
      abel
  have hfp : f ^ p = 1 := by
    ext y
    rw [hpow, show (p : ℝ) • a = n by
      simp only [a, smul_smul, mul_inv_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast hp.out.ne_zero),
        one_smul], hΦ.apply_eq_add hn, h, add_sub_cancel_right]
    rfl
  obtain ⟨y, hy⟩ := exists_apply_eq_of_pow_eq_one f hfp
  refine hfree _ (cover k y) ?_
  rw [← hΦ.proj]
  change Φ (a, y) - w = y at hy
  rw [← sub_eq_zero, ← map_sub, show Φ (a, y) - y = w by nth_rw 2 [← hy]; abel, hw]

end Lift

/-! ### Integer vectors and the lattice homomorphism -/

/-- **Integer vectors**: the inclusion `ℤᵏ → ℝᵏ`. -/
def intVec (k : ℕ) : (Fin k → ℤ) →+ EuclideanSpace ℝ (Fin k) where
  toFun n := (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (n i : ℝ)
  map_zero' := by ext; simp
  map_add' n n' := by ext; simp

@[simp]
theorem intVec_apply (n : Fin k → ℤ) (i : Fin k) : intVec k n i = n i :=
  rfl

theorem intVec_injective : Injective (intVec k) := fun n n' h ↦ funext fun i ↦ by
  have := congrArg (· i) h
  simp only [intVec_apply] at this
  exact_mod_cast this

/-- The lattice `ℤᵏ` is the image of `intVec`. -/
theorem cover_eq_zero_iff_exists_intVec {m : EuclideanSpace ℝ (Fin k)} :
    cover k m = 0 ↔ ∃ n, intVec k n = m := by
  rw [cover_eq_zero_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose n hn using h
    exact ⟨n, by ext i; exact hn i⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, rfl⟩

/-- **The real extension** `ℝᵏ → ℝʳ` of a homomorphism `R : ℤᵏ → ℤʳ`, given by its matrix. -/
def realExt (R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ)) :
    EuclideanSpace ℝ (Fin k) →+ EuclideanSpace ℝ (Fin r) where
  toFun y := (EuclideanSpace.equiv (Fin r) ℝ).symm fun i ↦
    ∑ j, (R (fun l ↦ if j = l then 1 else 0) i : ℝ) * y j
  map_zero' := by ext; simp
  map_add' y z := by ext; simp [mul_add, Finset.sum_add_distrib]

theorem continuous_realExt (R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ)) : Continuous (realExt R) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp <| continuous_pi fun _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous)

/-- The real extension extends `R`. -/
theorem realExt_intVec (R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (w : Fin k → ℤ) :
    realExt R (intVec k w) = intVec r (R w) := by
  ext i
  change ∑ j, (R (fun l ↦ if j = l then 1 else 0) i : ℝ) * (w j : ℝ) = (R w i : ℝ)
  rw [LinearMap.pi_apply_eq_sum_univ R w, Finset.sum_apply]
  push_cast
  simp [mul_comm]

/-- The real extension maps `ℤᵏ` to `ℤʳ`. -/
theorem cover_realExt (R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ)) {m : EuclideanSpace ℝ (Fin k)}
    (hm : cover k m = 0) : cover r (realExt R m) = 0 := by
  obtain ⟨w, rfl⟩ := cover_eq_zero_iff_exists_intVec.1 hm
  rw [realExt_intVec]
  exact cover_eq_zero_iff_exists_intVec.2 ⟨_, rfl⟩

section Lattice

variable {G : Type*} [Group G] [MulAction G (Fin k → AddCircle (1 : ℝ))]
  {E : EuclideanSpace ℝ (Fin r) → G}
  {Φ : C(EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))}

/-- **A left inverse of the lattice homomorphism.** Let the lifted action come from a free
action, with `E t = 1` exactly for `t ∈ ℤʳ`. The translations `L n = Φ (n, 0)`, `n ∈ ℤʳ`, form a
homomorphism `L : ℤʳ → ℤᵏ`; by the Smith step `L n ∈ p ℤᵏ` forces `n ∈ p ℤʳ`, so `L` has a left
inverse `R`, and the real extension of `R` sends `Φ (n, 0)` to `n`. -/
theorem IsLiftedAction.exists_realExt (hΦ : IsLiftedAction E Φ)
    (hfree : ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1)
    (hE₁ : ∀ t, E t = 1 ↔ cover r t = 0) :
    ∃ R : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ), ∀ n, cover r n = 0 → realExt R (Φ (n, 0)) = n := by
  have hι : ∀ n : Fin r → ℤ, E (intVec r n) = 1 := fun n ↦
    (hE₁ _).2 (cover_eq_zero_iff_exists_intVec.2 ⟨n, rfl⟩)
  have hint : ∀ n : Fin r → ℤ, ∃ w, intVec k w = Φ (intVec r n, 0) := fun n ↦
    cover_eq_zero_iff_exists_intVec.1 (hΦ.cover_apply_zero (hι n))
  choose L hL using hint
  let L' : (Fin r → ℤ) →+ (Fin k → ℤ) :=
    { toFun := L
      map_zero' := intVec_injective (by rw [hL, map_zero, hΦ.zero, map_zero])
      map_add' := fun n n' ↦ intVec_injective (by
        rw [hL, map_add, map_add, hL, hL, hΦ.add, hΦ.apply_eq_add (hι n), add_comm]) }
  obtain ⟨R, hR⟩ := exists_comp_eq_id_of_prime_dvd L'.toIntLinearMap fun p hp n w hnw ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have h₁ := hΦ.eq_one_of_apply_zero_eq_smul hfree (p := p) (hι n)
      (cover_eq_zero_iff_exists_intVec.2 ⟨w, rfl⟩) (by
        rw [← hL]
        change intVec k (L' n) = _
        rw [show L' n = L'.toIntLinearMap n from rfl, hnw]
        ext i
        simp)
    obtain ⟨n', hn'⟩ := cover_eq_zero_iff_exists_intVec.1 ((hE₁ _).1 h₁)
    refine ⟨n', funext fun i ↦ ?_⟩
    have h₂ := congrArg (· i) hn'
    have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul] at h₂
    have h₃ : (n i : ℝ) = (p : ℝ) * n' i := by rw [h₂]; field_simp
    exact_mod_cast (show (n i : ℝ) = ((p * n' i : ℤ) : ℝ) by push_cast; exact h₃)
  refine ⟨R, fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := cover_eq_zero_iff_exists_intVec.1 hn
  rw [← hL, realExt_intVec]
  exact congrArg (intVec r) (LinearMap.congr_fun hR n)

end Lattice

/-! ### Averaging -/

/-- The Haar measure of `Tʳ = (ℝ/ℤ)ʳ` has total mass `1`. -/
theorem isProbabilityMeasure_volume_torus :
    IsProbabilityMeasure (volume : Measure (Fin r → AddCircle (1 : ℝ))) :=
  ⟨by rw [volume_pi, Measure.pi_univ]; simp [AddCircle.measure_univ]⟩

/-- **Descending a periodic function to the torus**: a continuous `h : X × ℝʳ → V`, invariant
under the translations by `ℤʳ` in the second variable, is `H ∘ (id × p)` for a continuous
`H : X × Tʳ → V`. -/
theorem exists_continuous_comp_cover {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    (h : X × EuclideanSpace ℝ (Fin r) → V) (hc : Continuous h)
    (hper : ∀ x s n, cover r n = 0 → h (x, s + n) = h (x, s)) :
    ∃ H : X × (Fin r → AddCircle (1 : ℝ)) → V,
      Continuous H ∧ ∀ x s, H (x, cover r s) = h (x, s) := by
  set σ := surjInv (surjective_cover (k := r))
  have hH : ∀ x s, h (x, σ (cover r s)) = h (x, s) := fun x s ↦ by
    have hσ : cover r (σ (cover r s) - s) = 0 := by
      rw [map_sub, surjInv_eq surjective_cover, sub_self]
    rw [← hper x s _ hσ, add_sub_cancel]
  refine ⟨fun q ↦ h (q.1, σ q.2), ?_, hH⟩
  refine ((IsOpenQuotientMap.id.prodMap isOpenQuotientMap_cover).isQuotientMap.continuous_iff).2 ?_
  convert hc using 1
  funext q
  exact hH q.1 q.2

section Average

variable {G : Type*} [Group G] [MulAction G (Fin k → AddCircle (1 : ℝ))]
  {E : EuclideanSpace ℝ (Fin r) → G}
  {Φ : C(EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))}

/-- **The averaged lift** (Haar averaging). Let `R' : ℝᵏ → ℝʳ` be continuous and additive, with
`R'(ℤᵏ) ⊆ ℤʳ` and `R' (Φ (n, 0)) = n` for `n ∈ ℤʳ`. Then `s ↦ R' (Φ (s, y)) − s` is invariant under
`ℤʳ`, and its mean `F y` over `Tʳ` satisfies `F (Φ (t, y)) = F y + t` and
`F (y + m) = F y + R' m` for `m ∈ ℤᵏ`. -/
theorem IsLiftedAction.exists_average (hΦ : IsLiftedAction E Φ)
    (hE₁ : ∀ t, E t = 1 ↔ cover r t = 0) (R' : EuclideanSpace ℝ (Fin k) →+ EuclideanSpace ℝ (Fin r))
    (hR'c : Continuous R') (hR' : ∀ n, cover r n = 0 → R' (Φ (n, 0)) = n) :
    ∃ F : C(EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin r)),
      (∀ t y, F (Φ (t, y)) = F y + t) ∧ ∀ y m, cover k m = 0 → F (y + m) = F y + R' m := by
  have := isProbabilityMeasure_volume_torus (r := r)
  set h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun q ↦ R' (Φ (q.2, q.1)) - q.2
  have hc : Continuous h := by fun_prop
  have hper : ∀ y s n, cover r n = 0 → h (y, s + n) = h (y, s) := by
    intro y s n hn
    have hn' := (hE₁ n).2 hn
    simp only [h]
    rw [hΦ.add s n y, hΦ.apply_eq_add hn' y, hΦ.add_lattice _ _ _ (hΦ.cover_apply_zero hn'),
      map_add, hR' n hn]
    abel
  obtain ⟨H, hHc, hH⟩ := exists_continuous_comp_cover h hc hper
  have hint : ∀ y, Integrable (fun θ ↦ H (y, θ)) (volume : Measure (Fin r → AddCircle (1 : ℝ))) :=
    fun y ↦ (hHc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFc : Continuous fun y ↦ ∫ θ, H (y, θ) := by
    have := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun y θ ↦ H (y, θ)) hHc isCompact_univ
    simpa only [Measure.restrict_univ] using this
  refine ⟨⟨fun y ↦ ∫ θ, H (y, θ), hFc⟩, fun t y ↦ ?_, fun y m hm ↦ ?_⟩
  · have hpt : ∀ θ, H (Φ (t, y), θ) = H (y, θ + cover r t) + t := by
      intro θ
      obtain ⟨s, rfl⟩ := surjective_cover θ
      rw [← map_add, hH, hH]
      simp only [h, ← hΦ.add]
      abel
    simp only [ContinuousMap.coe_mk]
    simp_rw [hpt]
    rw [integral_add (by
        simpa using (hint y).comp_add_right (cover r t)) (integrable_const t),
      integral_add_right_eq_self (fun θ ↦ H (y, θ)), integral_const]
    simp
  · have hpt : ∀ θ, H (y + m, θ) = H (y, θ) + R' m := by
      intro θ
      obtain ⟨s, rfl⟩ := surjective_cover θ
      rw [hH, hH]
      simp only [h, hΦ.add_lattice _ _ _ hm, map_add]
      abel
    simp only [ContinuousMap.coe_mk]
    simp_rw [hpt]
    rw [integral_add (hint y) (integrable_const _), integral_const]
    simp

end Average

/-! ### The equivariant map to `G` -/

section Equivariant

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G (Fin k → AddCircle (1 : ℝ))]
  [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]

/-- **An equivariant map `Tᵏ → G`.** Let `φ : Tʳ → G` be a continuous bijective homomorphism
(from the additive group `Tʳ`) and let `G` act freely on `Tᵏ`. Then there is a map `F : Tᵏ → G`
with `F (g x) = g F(x)`: lift the action to `ℝʳ` acting on `ℝᵏ`, split the lattice homomorphism
`ℤʳ → ℤᵏ` of the translations by the Smith step, and average. -/
theorem exists_equivariant_map (φ : (Fin r → AddCircle (1 : ℝ)) → G) (hφc : Continuous φ)
    (hφa : ∀ a b, φ (a + b) = φ a * φ b) (hφi : Injective φ) (hφs : Surjective φ)
    (hfree : ∀ (g : G) (x : Fin k → AddCircle (1 : ℝ)), g • x = x → g = 1) :
    ∃ F : C(Fin k → AddCircle (1 : ℝ), G), ∀ g x, F (g • x) = g * F x := by
  have hφ₀ : φ 0 = 1 := by
    have := hφa 0 0
    rwa [add_zero, left_eq_mul] at this
  let E : C(EuclideanSpace ℝ (Fin r), G) := ⟨fun t ↦ φ (cover r t), hφc.comp continuous_cover⟩
  have hE₁ : ∀ t, E t = 1 ↔ cover r t = 0 := fun t ↦ by
    change φ (cover r t) = 1 ↔ _
    rw [← hφ₀, hφi.eq_iff]
  obtain ⟨Φ, hΦ⟩ := exists_isLiftedAction (k := k) E (by simp [E, hφ₀])
    (fun s t ↦ by simp [E, hφa])
  obtain ⟨R, hR⟩ := hΦ.exists_realExt hfree hE₁
  obtain ⟨F, hF₁, hF₂⟩ := hΦ.exists_average hE₁ (realExt R) (continuous_realExt R) hR
  set σ := surjInv (surjective_cover (k := k))
  have hσ : ∀ y, φ (cover r (F (σ (cover k y)))) = φ (cover r (F y)) := fun y ↦ by
    have hm : cover k (σ (cover k y) - y) = 0 := by
      rw [map_sub, surjInv_eq surjective_cover, sub_self]
    rw [show σ (cover k y) = y + (σ (cover k y) - y) by abel, hF₂ _ _ hm, map_add,
      cover_realExt R hm, add_zero]
  have hc : Continuous fun x ↦ φ (cover r (F (σ x))) := by
    refine isOpenQuotientMap_cover.isQuotientMap.continuous_iff.2 ?_
    convert hφc.comp (continuous_cover.comp F.continuous) using 1
    funext y
    exact hσ y
  refine ⟨⟨_, hc⟩, fun g x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := surjective_cover x
  obtain ⟨a, rfl⟩ := hφs g
  obtain ⟨t, rfl⟩ := surjective_cover a
  change φ (cover r (F (σ (φ (cover r t) • cover k y)))) = φ (cover r t) * φ (cover r (F (σ _)))
  rw [show φ (cover r t) • cover k y = cover k (Φ (t, y)) from (hΦ.proj t y).symm, hσ, hσ, hF₁,
    map_add, add_comm, hφa]

end Equivariant

/-! ### Products -/

/-- **An equivariant map to the group splits the space** (the trivial principal fibration of
Theorem IV.9.5). Let a compact group `G` act on a compact Hausdorff space `X`, and let `F : X → G`
satisfy `F (g x) = g F(x)`. Then `x ↦ (F x, G x)` is a homeomorphism `X ≅ G × X/G` over `X/G`,
equivariant for the action of `G` on `G × X/G` by left translation in the first factor. -/
theorem exists_homeomorph_prod_of_equivariant {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (F : C(X, G)) (hF : ∀ g x, F (g • x) = g * F x) :
    ∃ e : X ≃ₜ G × orbitRel.Quotient G X, (∀ x, (e x).2 = Quotient.mk _ x) ∧
      ∀ g x, e (g • x) = (g * (e x).1, (e x).2) := by
  have := t2Space_orbitRel_quotient (G := G) (X := X)
  let f : X → G × orbitRel.Quotient G X := fun x ↦ (F x, Quotient.mk _ x)
  have hf : Continuous f := F.continuous.prodMk continuous_quotient_mk'
  have hinj : Injective f := fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ : y ∈ orbit G x := by
      have := Quotient.exact (congrArg Prod.snd hxy).symm
      exact this
    have h₁ : F x = g * F x := by rw [← hF]; exact congrArg Prod.fst hxy
    have hg : g = 1 := right_eq_mul.1 h₁
    rw [hg]
    exact (one_smul G x).symm
  have hsurj : Surjective f := by
    rintro ⟨h, q⟩
    induction q using Quotient.inductionOn with | h y =>
    refine ⟨(h * (F y)⁻¹) • y, Prod.ext ?_ ?_⟩
    · change F _ = h
      rw [hF, inv_mul_cancel_right]
    · exact Quotient.sound (mem_orbit y _)
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩),
    fun x ↦ rfl, fun g x ↦ ?_⟩
  change f (g • x) = (g * (f x).1, (f x).2)
  exact Prod.ext (hF g x) (Quotient.sound (mem_orbit x g))

/-- **Toral actions on tori are products** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.9.5 (p. 216)). Let a toral group `G` (a compact connected commutative Lie
group) act continuously and effectively on `M = Tᵏ`. Then the orbit map `M → M*` is a trivial
principal `G`-fibration: there is a homeomorphism `M ≅ G × M*` over `M*`, equivariant for the
action of `G` on `G × M*` by left translation in the first factor and trivially on `M*`. -/
theorem exists_homeomorph_prod_orbitRel_quotient {G : Type} [Group G] [TopologicalSpace G]
    [IsMulCommutative G] [CompactSpace G] [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    ∃ e : (Fin k → AddCircle (1 : ℝ)) ≃ₜ G × orbitRel.Quotient G (Fin k → AddCircle (1 : ℝ)),
      (∀ x, (e x).2 = Quotient.mk _ x) ∧ ∀ g x, e (g • x) = (g * (e x).1, (e x).2) := by
  have := hG.t2Space
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hG
  let φ : (Fin d → AddCircle (1 : ℝ)) → G := fun a ↦ e.symm fun i ↦ AddCircle.toCircle (a i)
  have hφc : Continuous φ := e.symm.continuous.comp
    (continuous_pi fun i ↦ AddCircle.continuous_toCircle.comp (continuous_apply i))
  have hφa : ∀ a b, φ (a + b) = φ a * φ b := fun a b ↦ by
    simp only [φ, ← map_mul]
    congr 1
    funext i
    simp [AddCircle.toCircle_add]
  have hφi : Injective φ := fun a b hab ↦ funext fun i ↦
    AddCircle.injective_toCircle one_ne_zero (congrFun (e.symm.injective hab) i)
  have hφs : Surjective φ := fun g ↦ by
    choose a ha using fun i ↦ (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective (e g i)
    refine ⟨a, ?_⟩
    simp only [φ, ← AddCircle.homeomorphCircle_apply (one_ne_zero (α := ℝ)), ha]
    exact e.symm_apply_apply g
  obtain ⟨F, hF⟩ := exists_equivariant_map φ hφc hφa hφi hφs
    fun g x hgx ↦ eq_one_of_smul_eq (k := k) hG hgx
  exact exists_homeomorph_prod_of_equivariant F hF

end TopComb.Torus
