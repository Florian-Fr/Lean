module

public import TopComb.BorelCech.CircleProjectiveValues
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.OnePointAction

/-!
# The rotation of the sphere and the classes of the circle

The circle acts on the sphere `S² = ℂ ∪ {∞}` by rotations, with the fixed points `0` and `∞`. This
action is used to compute two homomorphisms.

* `BorelCech.circleToBorel_circleElement`: **the restriction of** `t ∈ H²(BS¹; ℤ)` to
  `H²(BC_p; ℤ_p)` is not zero.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

section Basis

variable {k : Type} [Field k] {Y : Type} [TopologicalSpace Y]

/-- **The basis `1, b`** of the cohomology ring of a connected space whose cohomology in positive
degrees is spanned by a class `b ≠ 0` of degree `n ≥ 1`. -/
theorem bijective_powers_two [T2Space Y] [ConnectedSpace Y] {n : ℕ} (hn : n ≠ 0)
    {b : Cech.CohomologyGroup k Y n} (hb0 : b ≠ 0)
    (hb : ∀ x : Cech.CohomologyGroup k Y n, ∃ r : k, r • b = x)
    (hY : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (Cech.CohomologyGroup k Y i)) :
    Function.Bijective fun c : Fin (1 + 1) → k =>
      ∑ j, c j • of (Cech.CohomologyGroup k Y) n b ^ (j : ℕ) := by
  have key : ∀ c : Fin (1 + 1) → k, ∑ j, c j • of (Cech.CohomologyGroup k Y) n b ^ (j : ℕ) =
      of (Cech.CohomologyGroup k Y) 0 (c 0 • Cech.one PUnit.{1} Y k) +
        of (Cech.CohomologyGroup k Y) n (c 1 • b) := by
    intro c
    rw [Fin.sum_univ_two]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg (c 0 • ·) (pow_zero _)).trans ?_
      exact ((DirectSum.lof k ℕ (Cech.CohomologyGroup k Y) 0).map_smul (c 0) _).symm
    · refine (congrArg (c 1 • ·) (pow_one _)).trans ?_
      exact ((DirectSum.lof k ℕ (Cech.CohomologyGroup k Y) n).map_smul (c 1) _).symm
  constructor
  · intro c d hcd
    have h : ∀ i, (of (Cech.CohomologyGroup k Y) 0 (c 0 • Cech.one PUnit.{1} Y k) +
        of (Cech.CohomologyGroup k Y) n (c 1 • b)) i =
          (of (Cech.CohomologyGroup k Y) 0 (d 0 • Cech.one PUnit.{1} Y k) +
            of (Cech.CohomologyGroup k Y) n (d 1 • b)) i := fun i => by
      rw [← key, ← key]
      exact congrArg (fun x : Cech.CohomologyRing k Y => x i) hcd
    have h0 := h 0
    have h1 := h n
    rw [DirectSum.add_apply, DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne _ _ _ hn.symm, DirectSum.of_eq_of_ne _ _ _ hn.symm, add_zero,
      add_zero] at h0
    rw [DirectSum.add_apply, DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne _ _ _ hn, DirectSum.of_eq_of_ne _ _ _ hn, zero_add, zero_add] at h1
    funext j
    fin_cases j
    · exact smul_left_injective k (one_ne_zero_of_nonempty (k := k) (Y := Y)) h0
    · exact smul_left_injective k hb0 h1
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, (key 0).trans (by simp)⟩
    | add x y hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨d, rfl⟩ := hy
      exact ⟨c + d, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    | of i x =>
      by_cases h0 : i = 0
      · subst h0
        obtain ⟨r, rfl⟩ := exists_smul_one_eq_of_connectedSpace x
        exact ⟨![r, 0], (key _).trans (by simp)⟩
      · by_cases h1 : i = n
        · subst h1
          obtain ⟨r, rfl⟩ := hb x
          exact ⟨![0, r], (key _).trans (by simp)⟩
        · have := hY i h0 h1
          exact ⟨0, (key 0).trans (by rw [Subsingleton.elim x 0]; simp)⟩

end Basis

section Sphere

open OnePoint

/-- **The sphere** `ℂ ∪ {∞}` is an integral Čech cohomology `2`-sphere. -/
theorem isIntCohomologySphere_onePoint_complex : IsIntCohomologySphere (OnePoint ℂ) 2 :=
  (isIntCohomologySphere_onePoint two_ne_zero).of_homeomorph
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.onePointCongr)

/-- The finite subgroups `C_m`, `m ≥ 2`, of the circle have the fixed points `0` and `∞` on the
sphere. -/
theorem eq_of_fixed_onePoint {m : ℕ} [NeZero m] (hm : 1 < m) {z : OnePoint ℂ}
    (hz : ∀ g : Cech.circleRoots m, g • z = z) : z = ((0 : ℂ) : OnePoint ℂ) ∨ z = ∞ := by
  cases z with
  | infty => exact Or.inr rfl
  | coe z =>
    left
    have : Nontrivial (Cech.circleRoots m) := (Finite.one_lt_card_iff_nontrivial).1 (by
      rwa [card_circleRoots])
    obtain ⟨g, hg⟩ := exists_ne (1 : Cech.circleRoots m)
    have h : ((g : Circle) : ℂ) * z = z := OnePoint.coe_injective (hz g)
    by_contra h0
    refine hg (Subtype.ext (Circle.ext ?_))
    exact mul_right_cancel₀ (fun h => h0 (congrArg _ h)) (h.trans (one_mul z).symm)

/-- The fixed points `0` and `∞`. -/
theorem smul_zero_onePoint (g : Circle) : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
  congrArg OnePoint.some (smul_zero g)

/-- **A class that separates the two fixed points of the rotation**: for every prime `p` there is a
class of `Ȟ²_{S¹}(S²; ℤ)` whose reductions in `H²(BC_p; ℤ_p)` at `0` and `∞` are different. -/
theorem exists_fixedAt_ne (p : ℕ) [Fact p.Prime] :
    ∃ α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) (OnePoint ℂ)) 2,
      fixedAt p ((0 : ℂ) : OnePoint ℂ) (fun g : Cech.circleRoots p => smul_zero_onePoint g)
          (circleToBorel p _ (of (Cech.CohomologyGroup ℤ _) 2 α)) ≠
        fixedAt p ∞ (fun g : Cech.circleRoots p => onePoint_smul_infty g)
          (circleToBorel p _ (of (Cech.CohomologyGroup ℤ _) 2 α)) := by
  have hS := isIntCohomologySphere_onePoint_complex
  have hSp := hS.isModCohomologySphere p
  have hc : ConnectedSpace (OnePoint ℂ) := inferInstance
  have h3 : Subsingleton (Cech.CohomologyGroup ℤ (OnePoint ℂ) 3) :=
    hS.subsingleton (by decide) (by decide)
  have hr : Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) (OnePoint ℂ) 2) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.1 (Cardinal.toENat_eq_one.1 (hSp 2))
  obtain ⟨b, hb0, hb⟩ := finrank_eq_one_iff'.1 hr
  obtain ⟨a, rfl⟩ := surjective_reduceHom p (A := (∅ : Set (OnePoint ℂ))) (n := 2)
    (fun x _ => h3.elim _ _) b
  obtain ⟨α, hα⟩ := exists_equivariant_lift (R := ℤ) (X := OnePoint ℂ) (fun i hi =>
    hS.subsingleton (fun h => by subst h; exact absurd hi (by decide))
      fun h => by subst h; exact absurd hi (by decide)) a
  refine ⟨α, fun h => ?_⟩
  obtain ⟨β, hβ⟩ := exists_circleToBorel_of p α
  have hβa : (toCech (G := Cech.circleRoots p) (∅ : Set (OnePoint ℂ)) (Fp.{0} p) 2).hom β =
      reduceHom p ∅ 2 a := by
    refine DirectSum.of_injective (β := Cech.CohomologyGroup (ZMod p) (OnePoint ℂ)) 2 ?_
    rw [← fibreRingMap_of, ← hβ, fibreRingMap_circleToBorel, hα, reduceRingHom_of]
  rw [hβ] at h
  have hfin : Finite (fixedSub (Cech.circleRoots p) (OnePoint ℂ)) :=
    ((Set.toFinite {((0 : ℂ) : OnePoint ℂ), ∞}).subset fun z hz =>
      eq_of_fixed_onePoint (Fact.out : p.Prime).one_lt hz).to_subtype
  have hmem := mem_of_fixedAt_eq (card_circleRoots p) finitistic_of_compactSpace
    (bijective_powers_two two_ne_zero hb0 hb fun _ h0 h2 =>
      subsingleton_of_isModCohomologySphere hSp h0 h2) hβa _ _ h
    (U := {⟨((0 : ℂ) : OnePoint ℂ), fun g => smul_zero_onePoint g⟩}) (isClopen_discrete _) rfl
  exact OnePoint.infty_ne_coe (0 : ℂ) (congrArg Subtype.val hmem)

/-- The value at a fixed point, reduced to `C_p`. -/
theorem fixedAt_circleToBorel (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousConstSMul Circle X] [T2Space X] [ParacompactSpace X] {x : X}
    (hx : ∀ g : Circle, g • x = x) (α : EquivariantRing ℤ Circle X) :
    fixedAt p x (fun g : Cech.circleRoots p => hx g) (circleToBorel p X α) =
      circleToBorel p PUnit (pointRestriction ℤ x hx α) :=
  (circleToBorel_equivariantRingMap p (.const PUnit.{1} x) (fun g _ => (hx g).symm) α).symm

/-- **The restriction of** `t ∈ H²(BS¹; ℤ)` to `H²(BC_p; ℤ_p)` is a multiple `u w₂`, `u ≠ 0`, of the
generator. -/
theorem circleToBorel_circleElement (p : ℕ) [Fact p.Prime]
    (W : ClassifyingGenerators.{0} p (Cech.circleRoots p)) :
    ∃ u : ZMod p, u ≠ 0 ∧ circleToBorel p PUnit (circleElement ℤ PUnit) = u • W.pull PUnit 2 := by
  obtain ⟨z, hz⟩ := exists_circleToBorel_of p (groupMap (R := ℤ)
    (assocHom (ContinuousMonoidHom.id Circle) (.const PUnit.{1} PUnit.unit)
      (const_equivariant _)).continuous 2 (baseEquiv Circle ℤ 2 (circleClass ℤ)))
  have hz' : circleToBorel p PUnit (circleElement ℤ PUnit) = of (BorelGroup p _ PUnit) 2 z := by
    refine Eq.trans (congrArg _ ?_) hz
    exact (congrArg _ (circleRingEquiv_X ℤ)).trans (Cech.cohomologyRingMap_of _ _ _)
  obtain ⟨u, hu⟩ := exists_smul_pull_point W (card_circleRoots p) z
  refine ⟨u, ?_, hz'.trans hu⟩
  rintro rfl
  rw [zero_smul] at hu
  obtain ⟨α, hα⟩ := exists_fixedAt_ne p
  refine hα ?_
  have key : ∀ (x : OnePoint ℂ) (hx : ∀ g : Circle, g • x = x),
      fixedAt p x (fun g : Cech.circleRoots p => hx g) (circleToBorel p _
        (of (Cech.CohomologyGroup ℤ _) 2 α)) = 0 := by
    intro x hx
    rw [fixedAt_circleToBorel, ← circleRingEquiv_valueAt, valueAt_of (k := 1),
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, map_mul, ← circleElement_point, hz',
      hu, mul_zero]
  rw [key _ smul_zero_onePoint, key _ onePoint_smul_infty]

/-- **The value at a fixed point in** `H^*(BC_p; ℤ_p)`: a class `α` of degree `2k` with the value
`c tᵏ` at `x` has the reduction `c uᵏ w_{2k}`, where `t` restricts to `u w₂`. -/
theorem fixedAt_circleToBorel_of (p : ℕ) [Fact p.Prime] {W : ClassifyingGenerators.{0} p
    (Cech.circleRoots p)} {u : ZMod p}
    (hu : circleToBorel p PUnit (circleElement ℤ PUnit) = u • W.pull PUnit 2)
    {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousConstSMul Circle X] [T2Space X]
    [ParacompactSpace X] {x : X} (hx : ∀ g : Circle, g • x = x) {k : ℕ}
    (α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)) :
    fixedAt p x (fun g : Cech.circleRoots p => hx g) (circleToBorel p X
      (of (Cech.CohomologyGroup ℤ _) (2 * k) α)) =
        (((coeffAt x hx α : ℤ) : ZMod p) * u ^ k) • W.pull PUnit (2 * k) := by
  have hpow : ∀ k, W.pull PUnit 2 ^ k = W.pull PUnit (2 * k) := fun k => by
    induction k with
    | zero => rw [pow_zero, Nat.mul_zero, pull_zero]
    | succ k ih => rw [pow_succ, ih, pull_mul W (Or.inr (Or.inr even_two)), Nat.mul_succ]
  rw [fixedAt_circleToBorel, ← circleRingEquiv_valueAt, valueAt_of,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
    ← circleElement_point, hu, smul_pow, hpow, mul_smul]
  have hC : ∀ c : ℤ, circleToBorel p PUnit (circleRingEquiv ℤ (Polynomial.C c)) =
      algebraMap (ZMod p) _ (c : ZMod p) := fun c => by
    rw [← Polynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast, map_intCast]
  rw [hC, ← Algebra.smul_def]

end Sphere

end TopComb.BorelCech
