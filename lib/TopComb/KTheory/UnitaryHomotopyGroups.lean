module

public import TopComb.KTheory.UnitaryHomotopyConjugation
public import TopComb.KTheory.UnitaryHomotopyStability
public import TopComb.TransformationGroups.OverHigherDisksUnitary

@[expose] public section

/-!
# Homotopy groups of the unitary groups and squares in the orthogonal groups

* `TopComb.nullhomotopic_unitaryGroup`: every map `S^{2n} → U(N)`, `n < N`, is null-homotopic;
* `TopComb.subsingleton_homotopyGroup_unitaryGroup`: `π_{2n}(U(N)) = 0` for `1 ≤ n < N`;
* `TopComb.nullhomotopic_sq_orthogonalGroup`: let `X` be the `k`-sphere, `k + 2 ≤ N`, such that
  `2 a` is a multiple of the class of the trivial line bundle for all `a ∈ KO(SX)`. Then the square
  of every map `X → O(N)` is null-homotopic;
* `TopComb.nullhomotopic_sq_orthogonalGroup_even`, `TopComb.nullhomotopic_sq_orthogonalGroup_odd`:
  this holds for `k` even and for `k ≡ 1 mod 4`;
* `TopComb.homotopyGroup_mul_self_eq_one_of_mod_four`: `2 π_k(O(N)) = 0` for `k ≡ 0, 1, 2 mod 4`,
  `1 ≤ k ≤ N - 2`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.11
(pp. 360-361).
-/

noncomputable section

open Set Topology CategoryTheory Function Matrix Module
open Metric (sphere)
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Topology.Homotopy

namespace TopComb

section Families

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {Y : Type} [TopologicalSpace Y]

/-- A map into the unitary group is a continuous family of automorphisms of `𝕜ᴺ`. -/
theorem isContinuousFamily_unitary (g : C(Y, unitaryGroup (Fin N) 𝕜)) :
    IsContinuousFamily fun y => UnitaryGroup.toLinearEquiv (g y) := by
  have h : Continuous fun q : Y × (Fin N → 𝕜) => (g q.1 : Matrix (Fin N) (Fin N) 𝕜) *ᵥ q.2 :=
    (continuous_subtype_val.comp (g.continuous.comp continuous_fst)).matrix_mulVec continuous_snd
  exact h

end Families

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

instance compactSpace_unitSphere : CompactSpace (sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

omit [FiniteDimensional ℝ E] in
theorem nonempty_unitSphere (h : 0 < finrank ℝ E) : Nonempty (sphere (0 : E) 1) :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-! ### Unitary groups -/

/-- **Maps of spheres of even dimension into unitary groups**: every map `S^{2n} → U(N)`, `n < N`,
is null-homotopic. -/
theorem nullhomotopic_unitaryGroup {n N : ℕ} (hE : finrank ℝ E = 2 * n + 1) (hN : n < N)
    (g : C(sphere (0 : E) 1, unitaryGroup (Fin N) ℂ)) : g.Nullhomotopic := by
  have := nonempty_unitSphere (E := E) (by omega)
  obtain ⟨D, h⟩ := exists_isClutching (isContinuousFamily_unitary g)
  obtain ⟨m, H⟩ := h.exists_homotopy_of_eq_zsmul
    ((TopVectorBundle.exists_of_eq_zsmul_iff D).2 (isStablyTrivial_suspension_sphere E hE D))
  exact nullhomotopic_unitaryGroup_of_family (by omega) g H

/-- **`π_{2n}(U(N)) = 0` for `1 ≤ n < N`**, for every base point. -/
theorem subsingleton_homotopyGroup_unitaryGroup {n N : ℕ} [NeZero n] (hN : n < N)
    (c : unitaryGroup (Fin N) ℂ) :
    Subsingleton (HomotopyGroup (Fin (2 * n)) (unitaryGroup (Fin N) ℂ) c) := by
  have h : ∀ a : HomotopyGroup (Fin (2 * n)) (unitaryGroup (Fin N) ℂ) c, a = 1 := fun a => by
    induction a using Quotient.inductionOn with
    | h p =>
      exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).2
        (nullhomotopic_unitaryGroup (by simp) hN _)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-! ### Orthogonal groups -/

section Orthogonal

variable {N : ℕ}

/-- The square of a map into the orthogonal group, as a map into the special orthogonal group. -/
def orthogonalSq {Y : Type*} [TopologicalSpace Y] (g : C(Y, orthogonalGroup (Fin N) ℝ)) :
    C(Y, specialOrthogonalGroup (Fin N) ℝ) :=
  ⟨fun y => ⟨(g y * g y : orthogonalGroup (Fin N) ℝ), (g y * g y).2, by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff.1 (g y).2)
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      star_trivial] at h
    exact (Matrix.det_mul _ _).trans h⟩, by fun_prop⟩

/-- **Squares of maps into the orthogonal group**: let `X` be a sphere of dimension `k`, and let
`2 a` be a multiple of the class of the trivial line bundle for all `a ∈ KO(SX)`. If `k + 2 ≤ N`,
then the square of every map `X → O(N)` is homotopic to a constant map in `SO(N)`. -/
theorem nullhomotopic_orthogonalSq (h0 : 0 < finrank ℝ E) (hN : finrank ℝ E + 1 ≤ N)
    (hX : ∀ a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension (sphere (0 : E) 1)), ∃ m : ℤ,
      2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _))
    (g : C(sphere (0 : E) 1, orthogonalGroup (Fin N) ℝ)) : (orthogonalSq g).Nullhomotopic := by
  have := nonempty_unitSphere (E := E) h0
  obtain ⟨m, H, L, hH, hH0, hH1⟩ :=
    exists_homotopy_sq (isContinuousFamily_unitary (𝕜 := ℝ) g) hX
  refine nullhomotopic_orthogonalGroup_of_family hN _ ⟨H, L, hH, hH0, fun x => (hH1 x).trans ?_⟩
  refine congrArg (fun F => LinearEquiv.prodCongr F (.refl ℝ (Fin m → ℝ))) ?_
  exact LinearEquiv.ext fun v => Matrix.mulVec_mulVec v (g x).1 (g x).1

theorem nullhomotopic_sq_orthogonalGroup (h0 : 0 < finrank ℝ E) (hN : finrank ℝ E + 1 ≤ N)
    (hX : ∀ a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension (sphere (0 : E) 1)), ∃ m : ℤ,
      2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _))
    (g : C(sphere (0 : E) 1, orthogonalGroup (Fin N) ℝ)) : (g * g).Nullhomotopic :=
  (nullhomotopic_orthogonalSq h0 hN hX g).comp_right
    ⟨fun A : specialOrthogonalGroup (Fin N) ℝ => (⟨A, A.2.1⟩ : orthogonalGroup (Fin N) ℝ),
      continuous_subtype_val.subtype_mk _⟩

/-- **Squares of maps of spheres of even dimension into orthogonal groups**: for every map
`g : S^{2n} → O(N)`, `2n + 2 ≤ N`, the map `x ↦ g(x)²` is null-homotopic. -/
theorem nullhomotopic_sq_orthogonalGroup_even {n : ℕ} (hE : finrank ℝ E = 2 * n + 1)
    (hN : 2 * n + 2 ≤ N) (g : C(sphere (0 : E) 1, orthogonalGroup (Fin N) ℝ)) :
    (g * g).Nullhomotopic :=
  have := nonempty_unitSphere (E := E) (by omega)
  nullhomotopic_sq_orthogonalGroup (by omega) (by omega)
    (exists_two_nsmul_eq_suspension (isStablyTrivial_suspension_sphere E hE)) g

/-- The square of an element of `π_k(O(N), 1)` vanishes if the squares of the maps `S^k → O(N)` are
null-homotopic. -/
theorem homotopyGroup_mul_self_eq_one {k : ℕ} [NeZero k]
    (h : ∀ g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, orthogonalGroup (Fin N) ℝ),
      (g * g).Nullhomotopic)
    (a : HomotopyGroup (Fin k) (orthogonalGroup (Fin N) ℝ) 1) : a * a = 1 := by
  induction a using Quotient.inductionOn with
  | h p =>
    refine (homotopyGroup_mk_mul p p).trans
      ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).2 ?_)
    convert h (GenLoop.toSphere p) using 1
    ext1 s
    obtain ⟨z, rfl⟩ := TauCeti.cubeToSphere_surjective k s
    rw [ContinuousMap.mul_apply, GenLoop.toSphere_cubeToSphere,
      GenLoop.toSphere_cubeToSphere]
    rfl

/-- **`2 π_{2n}(O(N)) = 0` for `n ≥ 1` and `2n + 2 ≤ N`**, in the multiplicative notation of the
homotopy groups. -/
theorem homotopyGroup_mul_self_eq_one_even {n : ℕ} [NeZero n] (hN : 2 * n + 2 ≤ N)
    (a : HomotopyGroup (Fin (2 * n)) (orthogonalGroup (Fin N) ℝ) 1) : a * a = 1 :=
  homotopyGroup_mul_self_eq_one (nullhomotopic_sq_orthogonalGroup_even (by simp) hN) a

/-- **Squares of maps of spheres of dimension `4j + 1` into orthogonal groups**: for every map
`g : S^{4j+1} → O(N)`, `4j + 3 ≤ N`, the map `x ↦ g(x)²` is null-homotopic. -/
theorem nullhomotopic_sq_orthogonalGroup_odd {j : ℕ} (hE : finrank ℝ E = 4 * j + 2)
    (hN : 4 * j + 3 ≤ N) (g : C(sphere (0 : E) 1, orthogonalGroup (Fin N) ℝ)) :
    (g * g).Nullhomotopic :=
  nullhomotopic_sq_orthogonalGroup (by omega) (by omega)
    (exists_two_nsmul_eq_suspension_sphere E hE) g

/-- **`2 π_{4j+1}(O(N)) = 0` for `4j + 3 ≤ N`**, in the multiplicative notation of the homotopy
groups. -/
theorem homotopyGroup_mul_self_eq_one_odd {j : ℕ} (hN : 4 * j + 3 ≤ N)
    (a : HomotopyGroup (Fin (4 * j + 1)) (orthogonalGroup (Fin N) ℝ) 1) : a * a = 1 :=
  homotopyGroup_mul_self_eq_one (nullhomotopic_sq_orthogonalGroup_odd (by simp) hN) a

/-- **`2 π_i(O(N)) = 0` for `i ≡ 0, 1, 2 mod 4`**, `i ≥ 1` and `i + 2 ≤ N`, in the multiplicative
notation of the homotopy groups (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Section VI.11 (p. 360)). -/
theorem homotopyGroup_mul_self_eq_one_of_mod_four {i : ℕ} [NeZero i] (hi : i % 4 ≠ 3)
    (hN : i + 2 ≤ N) (a : HomotopyGroup (Fin i) (orthogonalGroup (Fin N) ℝ) 1) : a * a = 1 := by
  refine homotopyGroup_mul_self_eq_one (fun g => ?_) a
  obtain h | h := Nat.even_or_odd' i |>.choose_spec
  · exact nullhomotopic_sq_orthogonalGroup_even (n := i / 2) (by simp; omega) (by omega) g
  · exact nullhomotopic_sq_orthogonalGroup_odd (j := i / 4) (by simp; omega) (by omega) g

end Orthogonal

end TopComb
