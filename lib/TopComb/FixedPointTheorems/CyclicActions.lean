module

public import TopComb.Prime.DeletedProductIndex
public import TopComb.Volovikov.AcyclicRepresentation
public import TopComb.Volovikov.FieldAcyclic
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead

/-!
# Maps of finite order: antipodal maps and orbits

A map `ν : X → X` with `ν^p = id` is an action of the cyclic group `ℤ/p` on `X`
(`TopComb.mulActionOfIterateEqId`). This module states two theorems on actions of cyclic groups for
such maps.

* `TopComb.not_exists_odd_map_of_forall_isZero_reducedSingularHomology` (J. W. Walker): let `X` be a
  nonempty space with vanishing reduced homology `H̃ⱼ(X; ℤ/2)` for `j ≤ d`, and let `ν` be an
  involution of `X`. Then there is no map `f : X → Sᵈ` with `f(ν(x)) = -f(x)`.
* `TopComb.exists_forall_iterate_eq_of_isConnBelow`: let `p` be a prime number, `X` an
  `(n(p - 1) - 1)`-connected space and `ν : X → X` a map with `ν^p = id`. Every map `X → ℝⁿ` is
  constant on some orbit `{x, ν(x), …, ν^{p-1}(x)}`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
* J. W. Walker, *From graphs to ortholattices and equivariant maps*, J. Combin. Theory Ser. B 35
  (1983), 171–192.
* I. Bárány, S. B. Shlosman, A. Szűcs, *On a topological generalization of a theorem of Tverberg*,
  J. London Math. Soc. (2) 23 (1981), 158–164.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti TopComb.Examples Function

namespace TopComb

/-- **The action of `ℤ/p` of a map of finite order**: if `ν^p = id`, then the residue class of `i`
acts as `νⁱ`. -/
@[reducible] def mulActionOfIterateEqId {X : Type*} {p : ℕ} [NeZero p] {ν : X → X}
    (h : ν^[p] = id) : MulAction (Multiplicative (ZMod p)) X where
  smul c x := ν^[(Multiplicative.toAdd c).val] x
  one_smul x := by
    change ν^[(0 : ZMod p).val] x = x
    rw [ZMod.val_zero, iterate_zero_apply]
  mul_smul c c' x := by
    change ν^[(Multiplicative.toAdd c + Multiplicative.toAdd c').val] x = ν^[_] (ν^[_] x)
    rw [ZMod.val_add, IsPeriodicPt.iterate_mod_apply (congrFun h x), iterate_add_apply]

theorem mulActionOfIterateEqId_smul {X : Type*} {p : ℕ} [NeZero p] {ν : X → X} (h : ν^[p] = id)
    (c : Multiplicative (ZMod p)) (x : X) :
    letI := mulActionOfIterateEqId h
    c • x = ν^[(Multiplicative.toAdd c).val] x := rfl

theorem continuousConstSMul_mulActionOfIterateEqId {X : Type*} [TopologicalSpace X] {p : ℕ}
    [NeZero p] {ν : X → X} (h : ν^[p] = id) (hν : Continuous ν) :
    letI := mulActionOfIterateEqId h
    ContinuousConstSMul (Multiplicative (ZMod p)) X :=
  letI := mulActionOfIterateEqId h
  ⟨fun _ => hν.iterate _⟩

/-- **Orbits on which a map is constant** (I. Bárány, S. B. Shlosman, A. Szűcs; Björner,
*Topological methods*, Theorem 13.8, for connected spaces). Let `p` be a prime number, `X` an
`(n(p - 1) - 1)`-connected space and `ν : X → X` a map with `ν^p = id`. For every map `f : X → ℝⁿ`
there is a point `x` with `f(x) = f(ν(x)) = … = f(ν^{p-1}(x))`. -/
theorem exists_forall_iterate_eq_of_isConnBelow {X : Type*} [TopologicalSpace X] {p : ℕ}
    [Fact p.Prime] {n : ℕ} (hX : TopologicalSpace.IsConnBelow (n * (p - 1)) X) {ν : X → X}
    (hν : Continuous ν) (hp : ν^[p] = id) (f : C(X, EuclideanSpace ℝ (Fin n))) :
    ∃ x, ∀ i, f (ν^[i] x) = f x := by
  let := mulActionOfIterateEqId hp
  have := continuousConstSMul_mulActionOfIterateEqId hp hν
  obtain ⟨x, hx⟩ := CyclicIndex.exists_forall_smul_eq
    (GIndex.natCast_le_gIndex_of_isConnBelow (G := Multiplicative (ZMod p)) hX) f
  refine ⟨x, fun i => ?_⟩
  have h := hx (Multiplicative.ofAdd (i : ZMod p))
  rwa [mulActionOfIterateEqId_smul, toAdd_ofAdd, ZMod.val_natCast,
    IsPeriodicPt.iterate_mod_apply (congrFun hp x)] at h

/-- **Antipodal maps of acyclic spaces** (J. W. Walker; Björner, *Topological methods*, the remark
after Theorem 13.6). Let `X` be a nonempty space with `H̃ⱼ(X; ℤ/2) = 0` for all `j ≤ d`, and let `ν`
be an involution of `X`. There is no map `f : X → Sᵈ` with `f(ν(x)) = -f(x)` for all `x`. -/
theorem not_exists_odd_map_of_forall_isZero_reducedSingularHomology {X : Type} [TopologicalSpace X]
    [Nonempty X] {d : ℕ} (hX : ∀ j ≤ d, IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) j).obj (TopCat.of X)))
    {ν : X → X} (hν : Continuous ν) (hi : Involutive ν) :
    ¬ ∃ f : X → Sphere d, Continuous f ∧ ∀ x, f (ν x) = -f x := by
  rintro ⟨f, hf, hodd⟩
  have hp : ν^[2] = id := funext hi
  let := mulActionOfIterateEqId hp
  have := continuousConstSMul_mulActionOfIterateEqId hp hν
  have hac : Volovikov.AcyclicThrough (ZMod 2) X
      (Fintype.card (Fin (d + 1)) * Volovikov.periodicityDegree 2 - 1) := by
    simpa [Volovikov.periodicityDegree, Volovikov.AcyclicThrough] using
      (Volovikov.isZero_reducedSingularHomology_through_iff (ZMod 2) (TopCat.of X) d).1
        ⟨‹Nonempty X›, hX⟩
  have hζ : Volovikov.ζ 2 = -1 := by
    rw [Volovikov.ζ, show (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  obtain ⟨x, hx⟩ := Volovikov.exists_common_zero_of_acyclicThrough (p := 2)
    (G := Multiplicative (ZMod 2)) mul_comm (by decide) (ι := Fin (d + 1))
    (fun _ => MonoidHom.id _) (fun _ => by decide) hac
    (fun j x => (((f x).1 j : ℝ) : ℂ)) (fun j => by fun_prop)
    (fun j g x => by
      rw [mulActionOfIterateEqId_smul, hζ, MonoidHom.id_apply]
      obtain h | h : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 := by
        have := ZMod.val_lt (Multiplicative.toAdd g)
        omega
      · rw [h, iterate_zero_apply, pow_zero, one_mul]
      · rw [h, iterate_one, hodd, pow_one]
        simp)
    (fun _ j x => Complex.ofReal_im _)
  have h1 : ‖(f x).1‖ = 1 := mem_sphere_zero_iff_norm.1 (f x).2
  rw [show (f x).1 = 0 from PiLp.ext fun j => Complex.ofReal_eq_zero.1 (hx j), norm_zero] at h1
  exact zero_ne_one h1

end TopComb
