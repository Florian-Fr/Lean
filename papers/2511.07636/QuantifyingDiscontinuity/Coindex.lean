module

public import QuantifyingDiscontinuity.Defs
public import TopComb.Rips.Critical.ModulusBounds

/-!
# Coindex bounds for scale-invariant discontinuity

An equivariant map from a sphere into the configuration space gives a lower bound for the
scale-invariant modulus of every injection into Euclidean space. The antipodal-pair maps
give the sphere and Euclidean cases of Theorem 3.5, Corollary 3.6, and Theorem 1.2 of
arXiv:2511.07636.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Examples TopComb.Rips TopComb.Discontinuity
open scoped ENNReal ContinuousMap

namespace QuantifyingDiscontinuity

/-- Theorem 3.5 of arXiv:2511.07636: a coindex lower bound for the configuration space
bounds the scale-invariant modulus of any injection into Euclidean space. -/
theorem theorem_3_5 {X : Type*} [TopologicalSpace X] {d k : ℕ} (hd : 1 ≤ d)
    (hk : CoindexGE (Conf₂.swap (X := X)) k)
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) :
    ENNReal.ofReal (cnk (d - 1) k) ≤ alpha f hf := by
  cases d with
  | zero => omega
  | succ n =>
    let e := (AngSphere.geoSphereIsometry n).symm
    have odd : ∀ z, (e ∘ normalizedDiff f hf) (Conf₂.swap z) = -(e ∘ normalizedDiff f hf) z := by
      intro z
      change e (normalizedDiff f hf (Conf₂.swap z)) = -e (normalizedDiff f hf z)
      rw [normalizedDiff_swap]
      rfl
    have h := cnk_le_modDisc_of_coindex hk (e ∘ normalizedDiff f hf) odd
    rw [modDisc_comp_isometry (normalizedDiff f hf) e.isometry] at h
    simpa only [Nat.succ_sub_one, alpha] using h

/-- The antipodal-pair map used for the sphere case of Corollary 3.6 of
arXiv:2511.07636. -/
theorem Conf₂.coindexGE_sphere (k : ℕ) :
    CoindexGE (Conf₂.swap (X := Sphere k)) k := by
  let g : Sphere k → Conf₂ (Sphere k) := fun x =>
    ⟨(x, -x), fun h => (projectiveDoubleCover k).free x h.symm⟩
  refine ⟨⟨g, (continuous_id.prodMk continuous_neg).subtype_mk _⟩, fun x => ?_⟩
  change g (-x) = Conf₂.swap (g x)
  apply Subtype.ext
  simp [g, Conf₂.swap]

/-- The antipodal-pair map used for the Euclidean case of Corollary 3.6 of
arXiv:2511.07636. -/
theorem Conf₂.coindexGE_euclidean (k : ℕ) :
    CoindexGE (Conf₂.swap (X := EuclideanSpace ℝ (Fin (k + 1)))) k := by
  obtain ⟨g, hg⟩ := Conf₂.coindexGE_sphere k
  let i : Sphere k → EuclideanSpace ℝ (Fin (k + 1)) := Subtype.val
  let j := Conf₂.map i Subtype.val_injective
  have hj : Continuous j :=
    Conf₂.continuous_map i Subtype.val_injective continuous_subtype_val
  refine ⟨⟨j ∘ g, hj.comp g.continuous⟩, fun x => ?_⟩
  change j (g (-x)) = Conf₂.swap (j (g x))
  rw [hg]
  exact Conf₂.map_swap i Subtype.val_injective (g x)

/-- The Euclidean case of Corollary 3.6 of arXiv:2511.07636. -/
theorem corollary_3_6_euclidean {d k : ℕ}
    (f : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f) (hd : 1 ≤ d) :
    ENNReal.ofReal (cnk (d - 1) k) ≤ alpha f hf :=
  theorem_3_5 hd (Conf₂.coindexGE_euclidean k) f hf

/-- The sphere case of Corollary 3.6 of arXiv:2511.07636. -/
theorem corollary_3_6_sphere {d k : ℕ}
    (f : Sphere k → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) (hd : 1 ≤ d) :
    ENNReal.ofReal (cnk (d - 1) k) ≤ alpha f hf :=
  theorem_3_5 hd (Conf₂.coindexGE_sphere k) f hf

/-- Theorem 1.2 of arXiv:2511.07636: the critical Vietoris–Rips coindex scale bounds the
scale-invariant modulus of an injection from a sphere into Euclidean space. -/
theorem theorem_1_2 {d k : ℕ} (f : Sphere k → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f) (hd : 1 ≤ d) :
    ENNReal.ofReal (cnk (d - 1) k) ≤ alpha f hf :=
  corollary_3_6_sphere f hf hd

end QuantifyingDiscontinuity
