module

public import TopComb.OrthogonalFrames.EqualValues
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Functions on spheres and orthogonal frames

* `TopComb.OrthogonalFrames.exists_orthonormal_eq`, the theorem of Kakutani (`n = 2`), Yamabe and
  Yujobô: a continuous function `S^n → ℝ` has the same value at `n + 1` pairwise orthogonal points.
  `TopComb.OrthogonalFrames.exists_orthonormalBasis_eq` is the version for the unit sphere of a
  finite-dimensional inner product space.
* `TopComb.OrthogonalFrames.exists_orthogonal_diameters`, the theorem of C.-T. Yang: a continuous
  map `S^{dn} → ℝ^d` with `d ≥ 1` maps the `2 n` endpoints of `n` pairwise orthogonal diameters to
  one point. The case `n = 1` is the Borsuk–Ulam theorem, and the case `d = 1`, `n = 2` is a theorem
  of F. J. Dyson.
-/

noncomputable section

open Set Topology Metric Module
open scoped RealInnerProductSpace

namespace TopComb.OrthogonalFrames

/-- **The theorem of Kakutani, Yamabe and Yujobô.** For each continuous function `f : S^n → ℝ` there
are `n + 1` pairwise orthogonal points of `S^n` at which `f` has the same value. -/
theorem exists_orthonormal_eq {n : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : Continuous f) :
    ∃ x : Fin (n + 1) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Orthonormal ℝ (fun i => (x i : EuclideanSpace ℝ (Fin (n + 1)))) ∧
        ∀ i j, f (x i) = f (x j) :=
  (Z2.coindexGE_sphere n).heightGE.exists_orthonormal_eq continuous_subtype_val
    (fun x => by rw [TauCeti.Sphere.neg_one_smul]; rfl) (fun x => norm_eq_of_mem_sphere x) hf

/-- **The theorem of Kakutani, Yamabe and Yujobô** for an inner product space `V` of finite
dimension: each real function that is continuous on the unit sphere of `V` is constant on some
orthonormal basis. -/
theorem exists_orthonormalBasis_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i j, f (b i) = f (b j) := by
  rcases h : finrank ℝ V with _ | n
  · exact ⟨(stdOrthonormalBasis ℝ V).reindex (finCongr h), fun i => i.elim0⟩
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr
  have he (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : e.symm x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map, norm_eq_of_mem_sphere]
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => e.symm x :=
    e.symm.continuous.comp continuous_subtype_val
  obtain ⟨x, hx, hfx⟩ := exists_orthonormal_eq (hf.comp_continuous hc he)
  have ho : Orthonormal ℝ fun i => e.symm (x i) := hx.comp_linearIsometryEquiv e.symm
  have hs : ⊤ ≤ Submodule.span ℝ (range fun i => e.symm (x i)) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, h])).ge
  exact ⟨OrthonormalBasis.mk ho hs, fun i j => by
    rw [OrthonormalBasis.coe_mk]; exact hfx i j⟩

/-- **Yang's theorem.** Let `d ≥ 1`. For each continuous map `f : S^{dn} → ℝ^d` there are `n`
pairwise orthogonal diameters of the sphere such that `f` maps their `2 n` endpoints to one
point. -/
theorem exists_orthogonal_diameters {d n : ℕ} (hd : 0 < d)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d * n + 1))) 1 → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin (d * n + 1))) 1,
      Orthonormal ℝ (fun i => (x i : EuclideanSpace ℝ (Fin (d * n + 1)))) ∧
        ∃ c, ∀ i, f (x i) = c ∧ f (-x i) = c := by
  rcases n with _ | m
  · exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, 0, fun i => i.elim0⟩
  obtain ⟨x, hx, c, hc⟩ := (Z2.coindexGE_sphere (d * (m + 1))).heightGE.exists_orthonormal_orbits hd
    continuous_subtype_val (fun x => by rw [TauCeti.Sphere.neg_one_smul]; rfl)
    (fun x => norm_eq_of_mem_sphere x)
    (f := fun x => WithLp.ofLp (f x)) ((PiLp.continuous_ofLp 2 _).comp hf)
  refine ⟨x, hx, WithLp.toLp 2 c, fun i => ⟨?_, ?_⟩⟩
  · exact WithLp.ofLp_injective 2 (hc i).1
  · rw [← TauCeti.Sphere.neg_one_smul]
    exact WithLp.ofLp_injective 2 (hc i).2

end TopComb.OrthogonalFrames
