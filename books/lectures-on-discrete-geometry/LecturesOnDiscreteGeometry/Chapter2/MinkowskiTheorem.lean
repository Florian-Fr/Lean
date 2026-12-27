module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Chapter 2: Minkowski's theorem

J. Matoušek, *Lectures on Discrete Geometry*, Theorems 2.1.1 and 2.2.1, pp. 17–22.

A lattice in `ℝ^d` is a discrete subgroup `Λ` that spans `ℝ^d`: a `Submodule ℤ` with
`IsZLattice ℝ Λ`. Its determinant is `ZLattice.covolume Λ`. The set need not be bounded.
-/

public section

open MeasureTheory Module Submodule

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Theorem 2.2.1** (p. 22), Minkowski's theorem for general lattices. Let `Λ` be a lattice in
`ℝ^d` and let `C ⊆ ℝ^d` be a convex set that is symmetric about the origin and has volume greater
than `2^d det Λ`. Then `C` contains a point of `Λ` different from `0`. -/
theorem theorem_2_2_1 (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {C : Set (Fin d → ℝ)} (hs : ∀ x ∈ C, -x ∈ C) (hC : Convex ℝ C)
    (h : ENNReal.ofReal (2 ^ d * ZLattice.covolume Λ) < volume C) : ∃ x ∈ Λ, x ≠ 0 ∧ x ∈ C := by
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let b := Free.chooseBasis ℤ Λ
  have hF := ZLattice.isAddFundamentalDomain b (volume : Measure (Fin d → ℝ))
  have hfin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : Countable Λ.toAddSubgroup := inferInstanceAs (Countable Λ)
  obtain ⟨x, hx, hxC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := Λ.toAddSubgroup) hF hs hC (by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF,
        ENNReal.ofReal_mul (by positivity), ofReal_measureReal hfin, mul_comm] at h
      simpa [ENNReal.ofReal_pow] using h)
  exact ⟨x, x.2, fun h => hx (Subtype.ext h), hxC⟩

/-- The lattice `ℤ^d`. -/
private theorem mem_integers (x : Fin d → ℝ) :
    x ∈ span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) ↔ ∃ z : Fin d → ℤ, x = fun i => (z i : ℝ) := by
  rw [Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast]
  refine ⟨fun h => ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec.symm⟩, ?_⟩
  rintro ⟨z, rfl⟩ i
  exact ⟨z i, rfl⟩

private theorem countable_integers :
    Countable (span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
  inferInstanceAs (Countable (span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))))

private theorem volume_fundamentalDomain_integers :
    volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) = 1 := by
  rw [ZSpan.volume_fundamentalDomain]
  have : (Matrix.of (Pi.basisFun ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simp [this]

/-- **Theorem 2.1.1** (p. 17), Minkowski's theorem. A convex set `C ⊆ ℝ^d` that is symmetric about
the origin and has volume greater than `2^d` contains a point with integer coordinates different
from `0`. -/
theorem theorem_2_1_1 {C : Set (Fin d → ℝ)} (hs : ∀ x ∈ C, -x ∈ C) (hC : Convex ℝ C)
    (h : 2 ^ d < volume C) : ∃ z : Fin d → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ C := by
  have := countable_integers (d := d)
  have hF := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) volume
  obtain ⟨x, hx, hxC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := (span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup) hF hs hC (by
      rw [volume_fundamentalDomain_integers, one_mul]
      simpa using h)
  obtain ⟨z, hz⟩ := (mem_integers _).1 x.2
  exact ⟨z, fun h => hx (Subtype.ext (by rw [hz, h]; ext; simp)), hz ▸ hxC⟩

/-- **The claim in the proof of Theorem 2.1.1** (p. 17). If a measurable set `S ⊆ ℝ^d`, for instance
a convex set, has volume greater than `1`, then `S` meets its translate `S + z` for some nonzero
integer vector `z`. -/
theorem page_17_claim {S : Set (Fin d → ℝ)} (hS : Convex ℝ S ∨ NullMeasurableSet S)
    (h : 1 < volume S) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ (S ∩ (fun x i => x i + z i) '' S).Nonempty := by
  have hS' : NullMeasurableSet S :=
    hS.elim (fun h => nullMeasurableSet_of_null_frontier (h.addHaar_frontier volume)) id
  have := countable_integers (d := d)
  have hF := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) volume
  obtain ⟨x, y, hxy, hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (L := (span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup) hF hS'
    (by rwa [volume_fundamentalDomain_integers])
  obtain ⟨_, ⟨s, hs, rfl⟩, t, ht, hst⟩ := Set.not_disjoint_iff.1 hd
  obtain ⟨z, hz⟩ := (mem_integers _).1 (y - x).2
  have h1 : s = fun i => t i + (z i : ℝ) := by
    have h2 : (y : Fin d → ℝ) + t = x + s := hst
    have h3 : (y : Fin d → ℝ) - x = fun i => (z i : ℝ) := hz
    ext i
    have h4 := congrFun h2 i
    have h5 := congrFun h3 i
    simp only [Pi.add_apply, Pi.sub_apply] at h4 h5
    linarith
  refine ⟨z, fun h => hxy (Subtype.ext ?_), s, hs, t, ht, h1.symm⟩
  have h3 : (y : Fin d → ℝ) - x = fun i => (z i : ℝ) := hz
  rw [h] at h3
  exact (sub_eq_zero.1 (h3.trans (by ext; simp))).symm

end LecturesOnDiscreteGeometry
