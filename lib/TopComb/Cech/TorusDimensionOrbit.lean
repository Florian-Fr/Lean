module

public import TopComb.Cech.BorelFormula

/-!
# The orbit pair for a circle acting on a rational cohomology sphere

If the circle has a nonempty fixed sphere of dimension `r` on an `n`-sphere,
the relative Čech cohomology of the orbit space modulo the fixed set has rank
one in degrees `r+1, r+3, …, n-1` and vanishes elsewhere. We include the
case `n = r`. The calculation uses the Smith–Gysin sequence with rational
coefficients and applies to circle images in a larger group.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open Set MulAction
open scoped Pointwise

universe u

/-- Ranks of a circle orbit space relative to the fixed sphere. -/
def profile (n r i : ℕ) : ℕ := if r < i ∧ i < n ∧ i % 2 ≠ r % 2 then 1 else 0

theorem profile_vanish {n r i : ℕ} (hi : n ≤ i) : profile n r i = 0 :=
  ite_eq_right fun h => hi.not_gt h.2.1

theorem sum_profile (n r N : ℕ) (hN : n ≤ N) :
    ∑ i ∈ Finset.range N, profile n r i = (n - r) / 2 := by
  suffices h : ∀ m, ∑ i ∈ Finset.range m, profile n r i = (min n m - r) / 2 by
    rw [h N, min_eq_left hN]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, profile]
    split <;> omega

/-- Downward induction from vanishing above the top degree. The inequality
alone supplies all the zero ranks. Exactness at the top and in intermediate
degrees supplies the nonzero ranks. -/
theorem orbit_ranks {n r : ℕ} (hr : r ≤ n) (he : Even (n - r)) (f : ℕ → ℕ∞)
    (hv : ∀ i, n ≤ i → f i = 0)
    (hb : ∀ i, f i + ((if i + 1 = r then 1 else 0 : ℕ) : ℕ∞) ≤
      f (i + 2) + ((if i + 1 = n then 1 else 0 : ℕ) : ℕ∞))
    (ht : ∀ i, i + 1 = n → r < n → f i = 1)
    (hs : ∀ i, r < i → i + 2 < n → f i = f (i + 2))
    (i : ℕ) : f i = (profile n r i : ℕ∞) := by
  by_cases hn : n ≤ i
  · rw [hv _ hn, profile_vanish hn, Nat.cast_zero]
  have ih := orbit_ranks hr he f hv hb ht hs (i + 2)
  have he' := Nat.even_iff.mp he
  have ha : profile n r (i + 2) + (if i + 1 = n then 1 else 0) =
      profile n r i + (if i + 1 = r then 1 else 0) := by
    unfold profile
    split_ifs <;> omega
  have h := hb i
  rw [ih, ← Nat.cast_add, ha, Nat.cast_add] at h
  have hup := (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h
  by_cases hi : r < i ∧ i < n ∧ i % 2 ≠ r % 2
  · by_cases hn' : i + 1 = n
    · rw [ht i hn' (by omega), profile, ite_eq_left hi, Nat.cast_one]
    have h' : i + 2 < n := by omega
    rw [hs i hi.1 h', ih, profile, profile, ite_eq_left hi, ite_eq_left (by omega)]
  · rw [profile, ite_eq_right hi, Nat.cast_zero] at hup ⊢
    exact le_bot_iff.mp hup
termination_by n - i

/-- Relative rank in the orbit space of `H`. -/
abbrev orbitRank (H : Type*) [Group H] (X : Type u) [TopologicalSpace X] [MulAction H X]
    (i : ℕ) : ℕ∞ :=
  rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient H X) (orbitMk H X '' fixedPoints H X)
    (Smith.fieldCoeff.{0, u} ℚ) i)

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {n r : ℕ}

section Circle

variable [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The relative orbit calculation for an action of the circle with a nonempty
fixed sphere. It requires only finitely many isotropy groups and a finitistic
orbit space. -/
theorem circle_orbit (hfin : (range fun y : Y => stabilizer Circle y).Finite)
    (hB : Finitistic (orbitRel.Quotient Circle Y)) (hY : IsRatCohomologySphere Y n)
    (hF : IsRatCohomologySphere (fixedPoints Circle Y) r) :
    r ≤ n ∧ Even (n - r) ∧ ∀ i, orbitRank Circle Y i = (profile n r i : ℕ∞) := by
  obtain ⟨hr, he⟩ : r ≤ n ∧ Even (n - r) := by
    rcases circle_fixed_isRatCohomologySphere hB hfin hY with ⟨h, _⟩ | ⟨s, hs, hs', hev⟩
    · exact (not_nonempty_iff.mpr h (nonempty_of_isRatCohomologySphere hF)).elim
    rw [hF.eq hs']
    exact ⟨hs, hev⟩
  have := t2Space_orbitRel_quotient (G := Circle) (X := Y)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := Y)
  let M := Smith.fieldCoeff.{0, u} ℚ
  let f := fun i => rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle Y)
    (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) M i)
  have hA : ∀ g : Circle, g • (∅ : Set Y) ⊆ ∅ := smul_empty_subset
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  let ψ := rationalThomIso M N hH hB
  have hy (j : ℕ) (hj : j + 1 ≠ n) : Subsingleton (cohomology PUnit.{1} Y ∅ M (j + 1)) := by
    apply Smith.subsingleton_of_rankENat_eq_zero (k := ℚ)
    rw [hY]
    simp [hj]
  have hvan := (subsingleton_fixed_orbit_of_vanishing_rational hA isClosed_empty hB hfin M
    (n := n) (fun j hj => Smith.subsingleton_of_rankENat_eq_zero (by
      rw [hY j, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl))).2
  have hv (i : ℕ) (hi : n ≤ i) : f i = 0 := by
    have := hvan i hi
    exact rankENat_eq_zero
  have hb (i : ℕ) : f i + ((if i + 1 = r then 1 else 0 : ℕ) : ℕ∞) ≤
      f (i + 2) + ((if i + 1 = n then 1 else 0 : ℕ) : ℕ∞) := by
    have h := rankENat_le_of_exact (exact_smithGysin₂ M hA isClosed_empty ψ i)
    rw [rankENat_prod, preimage_empty, hF (i + 1), hY (i + 1)] at h
    rw [add_comm _ (f (i + 2))] at h
    simpa only [Nat.succ_ne_zero, ↓reduceIte, zero_add, add_comm] using h
  have ht (i : ℕ) (hi : i + 1 = n) (hlt : r < n) : f i = 1 := by
    have := hvan (i + 1) hi.ge
    have := hvan (i + 2) (by omega)
    have hbij := bijective_of_exact_of_subsingleton
      (exact_smithGysin₁ M hA isClosed_empty ψ i) (exact_smithGysin₂ M hA isClosed_empty ψ i)
    have h := rankENat_congr (LinearEquiv.ofBijective _ hbij)
    rw [rankENat_prod, preimage_empty, hF (i + 1), hY (i + 1)] at h
    simpa only [Nat.succ_ne_zero, ↓reduceIte, ite_eq_left hi,
      ite_eq_right (show i + 1 ≠ r by omega), zero_add, Nat.cast_zero, Nat.cast_one,
      add_zero] using h.symm
  have hs (i : ℕ) (hi : r < i) (hj : i + 2 < n) : f i = f (i + 2) := by
    have := hy i (by omega)
    have := hy (i + 1) (by omega)
    have hbij := bijective_of_exact_of_subsingleton
      (exact_smithGysin₂ M hA isClosed_empty ψ i) (exact_smithGysin₃ M hA isClosed_empty ψ i)
    have h := rankENat_congr (LinearEquiv.ofBijective _ hbij)
    rw [rankENat_prod, preimage_empty, hF (i + 1)] at h
    simpa only [Nat.succ_ne_zero, ↓reduceIte, ite_eq_right (show i + 1 ≠ r by omega),
      zero_add, Nat.cast_zero, add_zero] using h
  refine ⟨hr, he, fun i => ?_⟩
  have heq : orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y =
      orbitMk Circle Y '' fixedPoints Circle Y := by rw [image_empty, empty_union]
  have hf := orbit_ranks hr he f hv hb ht hs i
  unfold f at hf
  rw [heq] at hf
  exact hf

end Circle

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G Y] [ContinuousSMul G Y]

/-- A circle parameterization and its image give homeomorphic orbit pairs.
The dimension calculation is unchanged, including for a nonfaithful action. -/
theorem circle_range (φ : Circle →* G) (hφ : Continuous φ)
    (hfin : (range fun y : Y => stabilizer G y).Finite)
    (hB : Finitistic (orbitRel.Quotient φ.range Y)) (hY : IsRatCohomologySphere Y n)
    (hF : IsRatCohomologySphere (fixedPoints φ.range Y) r) :
    r ≤ n ∧ Even (n - r) ∧ ∀ i, orbitRank φ.range Y i = (profile n r i : ℕ∞) := by
  let : MulAction Circle Y := MulAction.compHom Y φ
  have : ContinuousSMul Circle Y :=
    ⟨(continuous_smul : Continuous fun p : G × Y => p.1 • p.2).comp
      ((hφ.comp continuous_fst).prodMk continuous_snd)⟩
  have hfin' : (range fun y : Y => stabilizer Circle y).Finite := by
    refine (hfin.image (Subgroup.comap φ)).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨stabilizer G y, ⟨y, rfl⟩, Subgroup.ext fun w => Iff.rfl⟩
  have hrel (x y : Y) : orbitRel Circle Y x y ↔ orbitRel φ.range Y x y := by
    rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨⟨φ w, w, rfl⟩, hw⟩
    · rintro ⟨⟨_, w, rfl⟩, hw⟩
      exact ⟨w, hw⟩
  let e : orbitRel.Quotient Circle Y ≃ₜ orbitRel.Quotient φ.range Y :=
    { toEquiv := Quotient.congr (Equiv.refl Y) hrel
      continuous_toFun := continuous_coinduced_dom.2 continuous_quotient_mk'
      continuous_invFun := continuous_coinduced_dom.2 continuous_quotient_mk' }
  have hfix : fixedPoints Circle Y = fixedPoints φ.range Y := by
    ext y
    constructor
    · rintro h ⟨_, w, rfl⟩
      exact h w
    · intro h w
      exact h ⟨φ w, w, rfl⟩
  have hab : e ⁻¹' (orbitMk φ.range Y '' fixedPoints φ.range Y) =
      orbitMk Circle Y '' fixedPoints Circle Y := by
    rw [hfix]
    ext ξ
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, e.injective he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  obtain ⟨hl, he, h⟩ := circle_orbit hfin' (hB.of_homeomorph e.symm) hY
    (by rw [hfix]; exact hF : IsRatCohomologySphere (fixedPoints Circle Y) r)
  exact ⟨hl, he, fun i => (rankENat_congr (cohomologyIsoOfHomeomorph .rel
    (Smith.fieldCoeff.{0,u} ℚ) i e hab).toLinearEquiv).trans (h i)⟩

end TopComb.Cech.TorusDimension
