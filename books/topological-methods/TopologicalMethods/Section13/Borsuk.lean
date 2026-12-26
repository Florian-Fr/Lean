module

public import TopComb.BorsukUlam
public import TopComb.BorsukUlamLyusternikShnirelman
public import TopComb.FixedPointTheorems.Overview
public import TopComb.Simplicial.Tucker

/-!
# Section 13: Borsuk's theorem

A. Björner, *Topological methods*, Theorem 13.6 and the text after it, p. 1864, and Theorem 13.8,
p. 1865.

The sphere `Sᵈ` is the unit sphere `Sphere d` in `ℝᵈ⁺¹`. A `ℤ_p`-space is a space `T` with a map
`ν : T → T` such that `νᵖ = id`; for `p = 2` it is an antipodality space, and an equivariant map
`f : T → Sᵈ` is one with `f(ν(x)) = -f(x)`. The chapter also requires that `ν` has no fixed points;
this is not used in the statements.
-/

public section

open CategoryTheory.Limits Function Set TauCeti TopComb TopComb.BorsukUlam TopComb.Examples

namespace TopologicalMethods

/-- **Theorem 13.6 (i)** (Borsuk, Lyusternik, Shnirelman, p. 1864): if `Sᵈ` is covered by `d + 1`
sets that are all closed or all open, then one of these sets contains a pair of antipodal points. -/
theorem theorem_13_6_i {d : ℕ} (A : Fin (d + 1) → Set (Sphere d))
    (hA : (∀ i, IsClosed (A i)) ∨ ∀ i, IsOpen (A i)) (hcov : ⋃ i, A i = univ) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i :=
  hA.elim (fun h => exists_antipodal_mem_of_closed_cover A h hcov)
    fun h => exists_antipodal_mem_of_open_cover A h hcov

/-- **Theorem 13.6 (ii)** (Borsuk–Ulam, p. 1864): for every map `f : Sᵈ → ℝᵈ` there is a point `x`
with `f(x) = f(-x)`. -/
theorem theorem_13_6_ii {d : ℕ} {f : Sphere d → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) :
    ∃ x, f x = f (-x) :=
  exists_antipodal_eq_euclidean le_rfl hf

/-- **Theorem 13.6 (iii)** (Borsuk–Ulam, p. 1864): every odd map `f : Sᵈ → ℝᵈ` has a zero. -/
theorem theorem_13_6_iii {d : ℕ} {f : Sphere d → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (hodd : ∀ y, f (-y) = -f y) : ∃ x, f x = 0 :=
  exists_zero_of_odd_euclidean le_rfl hf hodd

/-- **Theorem 13.6 (iv)** (p. 1864): there is no equivariant map `Sⁿ → Sᵈ` if `n > d`. -/
theorem theorem_13_6_iv {n d : ℕ} (h : d < n) :
    ¬ ∃ f : Sphere n → Sphere d, Continuous f ∧ ∀ x, f (-x) = -f x :=
  fun ⟨_, hf, hodd⟩ => no_odd_map h hf hodd

/-- **Theorem 13.6 (v)** (p. 1864): there is no equivariant map `T → Sᵈ` for a `d`-connected
antipodality space `T`. -/
theorem theorem_13_6_v {d : ℕ} {T : Type*} [TopologicalSpace T]
    (hT : TopologicalSpace.IsConnBelow (d + 1) T) {ν : T → T} (hν : Continuous ν)
    (hi : Involutive ν) : ¬ ∃ f : T → Sphere d, Continuous f ∧ ∀ x, f (ν x) = -f x := by
  rintro ⟨f, hf, hodd⟩
  have := Nat.fact_prime_two
  obtain ⟨x, hx⟩ := exists_forall_iterate_eq_of_isConnBelow (p := 2) (n := d + 1)
    (by simpa using hT) hν (funext hi) ⟨fun x => (f x).1, continuous_subtype_val.comp hf⟩
  have h1 : -(f x).1 = (f x).1 := (congrArg Subtype.val (hodd x)).symm.trans (hx 1)
  have h2 := mem_sphere_zero_iff_norm.1 (f x).2
  have h3 : (2 : ℝ) • (f x).1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at h2
  exact zero_ne_one h2

/-- **Section 13, Tucker's lemma** (p. 1864): consider a triangulation of the ball `Bⁿ` that is
symmetric with respect to `x ↦ -x` on the boundary, and a labeling of its vertices by `±1, …, ±n`
such that antipodal vertices of the boundary have opposite labels. Then there is an edge whose two
vertices have opposite labels. -/
theorem section_13_tucker {n : ℕ} {V : Type*} [DecidableEq V] (T : BallTriangulation n V)
    (lab : V → ℤ) (hlab : ∀ v, lab v ≠ 0 ∧ |lab v| ≤ n)
    (hanti : ∀ v, {v} ∈ T.boundary → lab (T.ν v) = -lab v) :
    ∃ u w, {u, w} ∈ T.K ∧ lab w = -lab u :=
  T.exists_complementary_edge lab hlab hanti

/-- **Section 13, Walker's form of Theorem 13.6 (v)** (p. 1864): there is no equivariant map
`T → Sᵈ` for a nonempty antipodality space `T` with `H̃ᵢ(T; ℤ₂) = 0` for all `i ≤ d`. -/
theorem section_13_walker {d : ℕ} {T : Type} [TopologicalSpace T] [Nonempty T]
    (hT : ∀ i ≤ d, IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) i).obj (TopCat.of T)))
    {ν : T → T} (hν : Continuous ν) (hi : Involutive ν) :
    ¬ ∃ f : T → Sphere d, Continuous f ∧ ∀ x, f (ν x) = -f x :=
  not_exists_odd_map_of_forall_isZero_reducedSingularHomology hT hν hi

/-- **Theorem 13.8, for connected spaces** (Bárány, Shlosman and Szűcs, p. 1865): let `p` be a prime
number and `X` an `(n(p - 1) - 1)`-connected space with a map `ν : X → X` such that `νᵖ = id`. For
every map `f : X → ℝⁿ` there is a point `x` with `f(x) = f(ν(x)) = … = f(νᵖ⁻¹(x))`. The chapter
states this for the space of `p` balls of dimension `n(p - 1)` with a common boundary. -/
theorem theorem_13_8_connected {p n : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (hX : TopologicalSpace.IsConnBelow (n * (p - 1)) X) {ν : X → X} (hν : Continuous ν)
    (hp : ν^[p] = id) (f : C(X, EuclideanSpace ℝ (Fin n))) :
    ∃ x, ∀ i < p, f (ν^[i] x) = f x := by
  obtain ⟨x, hx⟩ := exists_forall_iterate_eq_of_isConnBelow hX hν hp f
  exact ⟨x, fun i _ => hx i⟩

end TopologicalMethods
