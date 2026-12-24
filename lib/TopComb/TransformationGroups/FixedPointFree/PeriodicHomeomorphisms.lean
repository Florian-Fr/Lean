module

public import TopComb.EuclideanTelescopes.OpenModel
public import TopComb.TransformationGroups.ExercisesIAcyclicPeriodic
public import TopComb.TransformationGroups.FixedPointFree.EquivariantTelescope

/-!
# Theorem I.8.3: periodic homeomorphisms of euclidean spaces with given fixed point set

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem I.8.3
(p. 61): if `r > 1` is not a prime power and `L` is a finite complex, then `ℝⁿ` admits, for all
sufficiently large `n`, a homeomorphism of period `r` whose fixed point set has the homotopy type of
`L` (`TopComb.exists_periodic_homeomorph`). For `L = ∅` every `n ≥ 8` is sufficient
(`TopComb.exists_periodic_homeomorph_fixedPointFree`), as in the theorem of Kister quoted on p. 61.

Let `r = p q` with coprime `p, q > 1`. The homeomorphism `T(z, w) = (a z, b w)` of `ℂ²`, for roots
of unity `a` and `b` of orders `p` and `q`, has the only fixed point `0`, and there is a
`T`-equivariant map `S³ → S³` which is homotopic to a constant. The telescope of the map which it
induces on `(ℂ² ∖ 0) × ℂ²`, or on the open set `{(v, z) | v ≠ 0 or z ∈ O} × (ℂ² × ℝ^N)` for an open
subset `O ⊆ ℝ^N` of the homotopy type of `L`, is a euclidean space.
-/

@[expose] public section

noncomputable section

open Set Metric Module
open scoped ContinuousMap

namespace TopComb

/-- The isometries `g` of `V` such that the map `h` of the unit sphere commutes with `g`. -/
def equivariantIsometries {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : sphere (0 : V) 1 → sphere (0 : V) 1) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {g | ∀ x y : sphere (0 : V) 1, (y : V) = g x → (h y : V) = g (h x)}
  one_mem' := fun x y hxy => congrArg (fun z => (h z : V)) (Subtype.ext hxy)
  mul_mem' := fun {g g'} hg hg' x y hxy =>
    (hg (sphereIsometry g' x) y hxy).trans (congrArg g (hg' x _ rfl))
  inv_mem' := fun {g} hg x y hxy => by
    have h1 : (x : V) = g y := by
      rw [hxy]
      exact (g.apply_symm_apply _).symm
    rw [hg y x h1]
    exact (g.symm_apply_apply _).symm

/-- **Theorem I.8.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 61): let `r > 1`
be an integer which is not a prime power and let `L` be a finite simplicial complex. For all
sufficiently large `n` there is a homeomorphism of `ℝⁿ` of period `r` whose fixed point set is
homotopy equivalent to `L`. If `L` has `N` vertices, then all `n ≥ 8 + 2 N` are sufficiently
large. -/
theorem exists_periodic_homeomorph {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r) {ι : Type*}
    [Fintype ι] (L : AbstractSimplicialComplex ι) {n : ℕ} (hn : 8 + 2 * Fintype.card ι ≤ n) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), orderOf T = r ∧
      Nonempty ({x // T x = x} ≃ₕ L.Realization) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_coprime_mul_of_not_isPrimePow hr hnp
  obtain ⟨α, hα⟩ := exists_orderOf_circle_eq (Nat.zero_lt_of_lt hp)
  obtain ⟨β, hβ⟩ := exists_orderOf_circle_eq (Nat.zero_lt_of_lt hq)
  let a : Fin 2 → Circle := ![α, β]
  have ha0 : orderOf (a 0) = p := hα
  have ha1 : orderOf (a 1) = q := hβ
  have ha (i) : a i ≠ 1 := by
    intro h
    fin_cases i
    · exact hp.ne' (ha0.symm.trans (orderOf_eq_one_iff.2 h))
    · exact hq.ne' (ha1.symm.trans (orderOf_eq_one_iff.2 h))
  obtain ⟨h, heq, hnull⟩ := exists_equivariant_nullhomotopic hpq (Nat.zero_lt_of_lt hp)
    (Nat.zero_lt_of_lt hq) a ha0 ha1
  -- the action of the group of integers
  let V := EuclideanSpace ℂ (Fin 2)
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let ρ : Multiplicative ℤ →* (V ≃ₗᵢ[ℝ] V) := zpowersHom _ (diagonalIsometry _ a)
  have hρ (k : Multiplicative ℤ) : ρ k = diagonalIsometry _ a ^ k.toAdd := rfl
  have hρ1 : ρ (.ofAdd 1) = diagonalIsometry _ a := by rw [hρ, toAdd_ofAdd, zpow_one]
  have hρc : Continuous fun x : Multiplicative ℤ × V => ρ x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun k => (ρ k).continuous
  have hfix (v : V) (hv : ∀ g, ρ g v = v) : v = 0 := by
    ext i
    have h1 : (a i : ℂ) * v i = v i := (diagonalIsometry_apply a v i).symm.trans
      (congrArg (fun x : V => x i) ((congrArg (· v) hρ1).symm.trans (hv (.ofAdd 1))))
    by_contra hvi
    exact ha i (Circle.ext ((mul_eq_right₀ hvi).1 h1))
  have hmem : diagonalIsometry _ a ∈ equivariantIsometries h := fun x y hxy => by
    have h1 : y = sphereIsometry (diagonalIsometry _ a) x := Subtype.ext hxy
    rw [h1, heq]
    rfl
  have hdim : finrank ℝ V = 4 := by
    rw [← finrank_mul_finrank ℝ ℂ, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  obtain ⟨_, hcs, ⟨e⟩, hker⟩ := exists_mulAction_euclideanSpace (F := ι → ℝ) hρc hfix hnull
    (fun g => (equivariantIsometries h).zpow_mem hmem g.toAdd)
    (isOpen_openModel L.toPreAbstractSimplicialComplex) (n := n) (by
      rw [hdim, finrank_fintype_fun_eq_card]
      omega)
  let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ))
  have hT (k : ℕ) (x) : (T ^ k) x = Multiplicative.ofAdd (k : ℤ) • x := by
    induction k with
    | zero => exact (one_smul _ x).symm
    | succ k ih =>
      rw [pow_succ']
      change Multiplicative.ofAdd (1 : ℤ) • (T ^ k) x = _
      rw [ih, smul_smul, ← ofAdd_add]
      congr 2
      push_cast
      ring
  have hT1 (k : ℕ) : T ^ k = 1 ↔ a 0 ^ k = 1 ∧ a 1 ^ k = 1 := by
    have h1 : T ^ k = 1 ↔ diagonalIsometry (Fin 2) (a ^ k) = 1 := by
      rw [map_pow, ← zpow_natCast (diagonalIsometry (Fin 2) a), ← toAdd_ofAdd (k : ℤ), ← hρ,
        ← hker]
      exact ⟨fun hk x => (hT k x).symm.trans (congrArg (· x) hk),
        fun hk => Homeomorph.ext fun x => (hT k x).trans (hk x)⟩
    rw [h1]
    constructor
    · intro h2
      have h3 (i : Fin 2) : a i ^ k = 1 := by
        have h4 : (a ^ k) i * (EuclideanSpace.single i (1 : ℂ) : V) i =
            (EuclideanSpace.single i (1 : ℂ) : V) i :=
          (diagonalIsometry_apply (a ^ k) (EuclideanSpace.single i 1) i).symm.trans
            (congrArg (fun g : V ≃ₗᵢ[ℝ] V => g (EuclideanSpace.single i 1) i) h2)
        rw [show (EuclideanSpace.single i (1 : ℂ) : V) i = 1 by simp, mul_one] at h4
        exact Circle.ext h4
      exact ⟨h3 0, h3 1⟩
    · rintro ⟨h2, h3⟩
      have h4 : a ^ k = 1 := funext fun i => by
        fin_cases i
        · exact h2
        · exact h3
      rw [h4, map_one]
  refine ⟨T, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hT1 _).2 ⟨?_, ?_⟩))
    (hpq.mul_dvd_of_dvd_of_dvd ?_ ?_), ?_⟩
  · exact orderOf_dvd_iff_pow_eq_one.1 (ha0 ▸ dvd_mul_right p q)
  · exact orderOf_dvd_iff_pow_eq_one.1 (ha1 ▸ dvd_mul_left q p)
  · exact ha0 ▸ orderOf_dvd_of_pow_eq_one ((hT1 _).1 (pow_orderOf_eq_one T)).1
  · exact ha1 ▸ orderOf_dvd_of_pow_eq_one ((hT1 _).1 (pow_orderOf_eq_one T)).2
  · have h1 : {x | T x = x} = MulAction.fixedPoints (Multiplicative ℤ)
        (EuclideanSpace ℝ (Fin n)) := by
      ext x
      refine ⟨fun hx g => ?_, fun hx => hx (.ofAdd 1)⟩
      have h2 : Multiplicative.ofAdd (1 : ℤ) ∈ MulAction.stabilizer (Multiplicative ℤ) x := hx
      have h3 := Subgroup.zpow_mem _ h2 g.toAdd
      rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at h3
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_openModel L
    exact ⟨((Homeomorph.setCongr h1).toHomotopyEquiv.trans e).trans e'⟩

/-- **Theorem I.8.3 for `L = ∅`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 61): if `r > 1` is not a prime power, then for every `n ≥ 8` there is a homeomorphism of `ℝⁿ` of
period `r` without fixed points. -/
theorem exists_periodic_homeomorph_fixedPointFree {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r)
    {n : ℕ} (hn : 8 ≤ n) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), orderOf T = r ∧
      ∀ x, T x ≠ x := by
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_periodic_homeomorph hr hnp (⊤ : AbstractSimplicialComplex Empty)
    (n := n) (by simpa using hn)
  refine ⟨T, hT, fun x hx => ?_⟩
  have h := (TauCeti.mem_standardGeometricComplex_space_iff.1 (e ⟨x, hx⟩).2).2.2
  exact ((⊤ : AbstractSimplicialComplex Empty).isRelLowerSet_faces h).1.choose.elim

end TopComb
