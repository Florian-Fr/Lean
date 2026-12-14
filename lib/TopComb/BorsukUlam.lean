module

public import PaperLib.Topology.BorsukUlam.OctahedralTucker

@[expose] public section

/-!
# The Borsuk–Ulam theorem for a single sphere

A small import for the ordinary Borsuk–Ulam theorem on the unit sphere `Sphere n` of
`EuclideanSpace ℝ (Fin (n + 1))`. The theorems are namespaced wrappers around the vendored
`PaperLib.Topology.BorsukUlam.OctahedralTucker` (Kuhn parity), whose names live at the root; this
file imports nothing else from the library.

* **Odd zeros**: a continuous odd map from `Sphere n` to `Fin k → ℝ`, to
  `EuclideanSpace ℝ (Fin k)` or to a real normed space of dimension at most `n` has a zero
  (`BorsukUlam.exists_zero_of_odd`, `BorsukUlam.exists_zero_of_odd_euclidean`,
  `BorsukUlam.exists_zero_of_odd_finrank`).
* **Antipodal coincidence**: every continuous map to these targets takes the same value at some
  pair of antipodal points (`BorsukUlam.exists_antipodal_eq`,
  `BorsukUlam.exists_antipodal_eq_euclidean`, `BorsukUlam.exists_antipodal_eq_finrank`).
* **No odd maps to smaller spheres**: for `k < d` there is no continuous odd map
  `Sphere d → Sphere k` (`BorsukUlam.no_odd_map`).

The sphere `Examples.Sphere n`, the antipodal map `Examples.antipode n` and `sphere_nonempty` are
defined here; the index theory (`Index/Sphere.lean`, `Index/Use.lean`) builds on them.

A typical application, Theorem 3.1 of arXiv:2301.00246:

```
open TopComb TopComb.Examples in
example {n : ℕ} (f : C(Sphere n, EuclideanSpace ℝ (Fin n))) : ∃ x, f x = f (-x) :=
  BorsukUlam.exists_antipodal_eq_euclidean le_rfl f.continuous
```

Statements with other domains stay with their proofs: Borsuk–Ulam on the sup-norm sphere
(`PaperLib.Configuration.borsuk_ulam`), on the boundary of the crosspolytope
(`TopComb.borsuk_ulam_crosspolytope`) and for products of spheres (`TopComb.Products`).
-/

noncomputable section

open Metric

namespace TopComb

namespace Examples

/-- The unit sphere `S^n` of `ℝⁿ⁺¹`, with the Euclidean norm. -/
abbrev Sphere (n : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)

/-- The antipodal map of `S^n`. -/
def antipode (n : ℕ) : C(Sphere n, Sphere n) := ⟨fun x => -x, by fun_prop⟩

end Examples

open Examples

theorem sphere_nonempty (d : ℕ) : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩

namespace BorsukUlam

variable {n : ℕ}

/-- **Borsuk–Ulam**: a continuous odd map `S^n → ℝ^k` with `k ≤ n` has a zero. -/
theorem exists_zero_of_odd {k : ℕ} (hk : k ≤ n) {f : Sphere n → Fin k → ℝ}
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  _root_.exists_zero_of_continuous_odd_sphere hk hf hodd

/-- **Borsuk–Ulam** with a Euclidean target: a continuous odd map
`S^n → EuclideanSpace ℝ (Fin k)` with `k ≤ n` has a zero. -/
theorem exists_zero_of_odd_euclidean {k : ℕ} (hk : k ≤ n)
    {f : Sphere n → EuclideanSpace ℝ (Fin k)} (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    ∃ x, f x = 0 :=
  _root_.exists_zero_of_continuous_odd_sphere_euclidean hk hf hodd

/-- **Borsuk–Ulam** with a finite-dimensional target: a continuous odd map from `S^n` to a real
normed space of dimension at most `n` has a zero. -/
theorem exists_zero_of_odd_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ n) {f : Sphere n → E}
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  _root_.exists_zero_of_continuous_odd_sphere_finrank hdim hf hodd

/-- **Borsuk–Ulam**: every continuous map `S^n → ℝ^k` with `k ≤ n` identifies a pair of antipodal
points. -/
theorem exists_antipodal_eq {k : ℕ} (hk : k ≤ n) {f : Sphere n → Fin k → ℝ}
    (hf : Continuous f) : ∃ x, f x = f (-x) :=
  _root_.exists_antipodal_eq_of_continuous_sphere hk hf

/-- **Borsuk–Ulam** with a Euclidean target: every continuous map
`S^n → EuclideanSpace ℝ (Fin k)` with `k ≤ n` identifies a pair of antipodal points. -/
theorem exists_antipodal_eq_euclidean {k : ℕ} (hk : k ≤ n)
    {f : Sphere n → EuclideanSpace ℝ (Fin k)} (hf : Continuous f) : ∃ x, f x = f (-x) :=
  _root_.exists_antipodal_eq_of_continuous_sphere_euclidean hk hf

/-- **Borsuk–Ulam** with a finite-dimensional target: every continuous map from `S^n` to a real
normed space of dimension at most `n` identifies a pair of antipodal points. -/
theorem exists_antipodal_eq_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ n) {f : Sphere n → E}
    (hf : Continuous f) : ∃ x, f x = f (-x) :=
  _root_.exists_antipodal_eq_of_continuous_sphere_finrank hdim hf

/-- **Borsuk–Ulam**: for `k < d` there is no continuous odd map `S^d → S^k`. Followed by the
inclusion `S^k ⊆ ℝ^{k+1}`, such a map would be an odd map to a space of dimension `k + 1 ≤ d`
without zeros. -/
theorem no_odd_map {d k : ℕ} (hk : k < d) {g : Sphere d → Sphere k} (hg : Continuous g) :
    ¬ ∀ x, g (-x) = -g x := fun hodd => by
  obtain ⟨x, hx⟩ := exists_zero_of_odd_euclidean hk (continuous_subtype_val.comp hg)
    fun x => congrArg Subtype.val (hodd x)
  have h1 : ‖(g x : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (g x).property
  rw [show (g x : EuclideanSpace ℝ (Fin (k + 1))) = 0 from hx, norm_zero] at h1
  exact zero_ne_one h1

end BorsukUlam

end TopComb
