module

public import TopComb.MetricThickening.CriticalSphere.CriticalJoin
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Linear isometries between labeled regular simplices

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset Module
open scoped Classical RealInnerProductSpace

namespace TopComb.CriticalSphere

/-- A labeling of the vertices of a regular simplex. -/
structure RegularFrame (n : ℕ) where
  vertex : Fin (n + 2) → AngSphere (SphereAmbient n)
  injective_vertex : Function.Injective vertex
  regular : IsRegularSphereSimplex (Finset.univ.image vertex)

namespace RegularFrame

abbrev Vertices (n : ℕ) := Fin (n + 2)

def reference (n : ℕ) : RegularFrame n :=
  ⟨referenceSimplexVertex n, referenceSimplexVertex_injective n, isRegular_referenceSimplex n⟩

variable {n : ℕ}

def ambient (b : RegularFrame n) (i : Vertices n) : SphereAmbient n := b.vertex i

theorem sum_ambient (b : RegularFrame n) : ∑ i, b.ambient i = 0 := by
  have h := sum_eq_zero_of_isRegularSphereSimplex (by simp [SphereAmbient]) b.regular
  rwa [Finset.sum_image (fun _ _ _ _ h => b.injective_vertex h)] at h

theorem inner_ambient (b : RegularFrame n) (i j : Vertices n) :
    ⟪b.ambient i, b.ambient j⟫ = if i = j then 1 else -1 / ((n : ℝ) + 1) := by
  split_ifs with h
  · subst j
    simp [ambient]
  · have hh := b.regular.2 (b.vertex i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (b.vertex j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun e => h (b.injective_vertex e))
    simpa [ambient, SphereAmbient] using hh

theorem affineIndependent_ambient (b : RegularFrame n) : AffineIndependent ℝ b.ambient := by
  let s := Finset.univ.image b.vertex
  let f (i : Vertices n) : s := ⟨b.vertex i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hi : Function.Injective f := fun i j h => b.injective_vertex (congrArg Subtype.val h)
  exact AffineIndependent.comp_embedding (⟨f, hi⟩ : Vertices n ↪ s)
    (support_affineIndependent_of_regular (by simp [SphereAmbient]) b.regular)

/-- The homogeneous coordinates of the vertices are a basis of the ambient space with one
extra coordinate. -/
def augmentedBasis (b : RegularFrame n) : Basis (Vertices n) ℝ (SphereAmbient n × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => (b.ambient i, 1)) (by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have hh₁ := congrArg Prod.fst hw
    have hh₂ := congrArg Prod.snd hw
    simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at hh₁
    simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_one] at hh₂
    exact b.affineIndependent_ambient.eq_zero_of_sum_eq_zero hh₂ hh₁ i (mem_univ i))
    (by simp [SphereAmbient, Module.finrank_prod, Nat.add_assoc])

@[simp] theorem augmentedBasis_apply (b : RegularFrame n) (i : Vertices n) :
    b.augmentedBasis i = (b.ambient i, 1) := by simp [augmentedBasis]

def augmentedChange (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    (SphereAmbient n × ℝ) ≃ₗ[ℝ] (SphereAmbient n × ℝ) :=
  b.augmentedBasis.equiv c.augmentedBasis σ

@[simp] theorem augmentedChange_vertex (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n))
    (i : Vertices n) : augmentedChange b c σ (b.ambient i, 1) = (c.ambient (σ i), 1) := by
  have h := Basis.equiv_apply b.augmentedBasis c.augmentedBasis σ (i := i)
  simpa [augmentedChange] using h

theorem augmentedChange_snd (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n))
    (v : SphereAmbient n × ℝ) : (augmentedChange b c σ v).2 = v.2 := by
  let g := LinearMap.snd ℝ (SphereAmbient n) ℝ
  have h : g.comp (augmentedChange b c σ).toLinearMap = g := by
    apply b.augmentedBasis.ext
    intro i
    simp [g, augmentedChange_vertex]
  exact congrArg (fun L : (SphereAmbient n × ℝ) →ₗ[ℝ] ℝ => L v) h

theorem augmentedChange_vertical (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    augmentedChange b c σ (0, 1) = (0, 1) := by
  let L := augmentedChange b c σ
  have hb : ∑ i, (b.ambient i, (1 : ℝ)) = (0, (n : ℝ) + 2) := by
    apply Prod.ext
    · simp [Prod.fst_sum, sum_ambient]
    · simp [Prod.snd_sum, Vertices]
  have hc : ∑ i, (c.ambient (σ i), (1 : ℝ)) = (0, (n : ℝ) + 2) := by
    calc
      _ = ∑ i, (c.ambient i, (1 : ℝ)) := Equiv.sum_comp σ (fun i => (c.ambient i, (1 : ℝ)))
      _ = _ := Prod.ext (by simp [Prod.fst_sum, sum_ambient]) (by simp [Prod.snd_sum, Vertices])
  have h := congrArg L hb
  rw [map_sum] at h
  simp only [L, augmentedChange_vertex] at h
  rw [hc] at h
  have he : (0, (n : ℝ) + 2) = ((n : ℝ) + 2) • ((0, 1) : SphereAmbient n × ℝ) := by simp
  rw [he, map_smul] at h
  exact smul_right_injective _ (by positivity : (n : ℝ) + 2 ≠ 0) h.symm

/-- The change of coordinates between the vertices of two labeled regular simplices. -/
def frameMap (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    SphereAmbient n →ₗ[ℝ] SphereAmbient n :=
  (LinearMap.fst ℝ _ _).comp ((augmentedChange b c σ).toLinearMap.comp (LinearMap.inl ℝ _ _))

theorem augmentedChange_eq_prodMap (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    (augmentedChange b c σ).toLinearMap = (frameMap b c σ).prodMap LinearMap.id := by
  apply LinearMap.ext
  intro v
  have hv : v = ((v.1, 0) : SphereAmbient n × ℝ) + v.2 • ((0,1) : SphereAmbient n × ℝ) := by simp
  apply Prod.ext
  · change (augmentedChange b c σ v).1 = (augmentedChange b c σ (v.1, 0)).1
    have hh := congrArg (augmentedChange b c σ) hv
    rw [map_add, map_smul, augmentedChange_vertical] at hh
    exact (congrArg Prod.fst hh).trans (by simp)
  · exact augmentedChange_snd b c σ v

@[simp] theorem frameMap_vertex (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n))
    (i : Vertices n) : frameMap b c σ (b.ambient i) = c.ambient (σ i) := by
  have h := augmentedChange_vertex b c σ i
  have he := congrArg (fun L : (SphereAmbient n × ℝ) →ₗ[ℝ] _ => L (b.ambient i, 1))
    (augmentedChange_eq_prodMap b c σ)
  exact congrArg Prod.fst (he.symm.trans h)

theorem inner_frameMap (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n))
    (v w : SphereAmbient n) : ⟪frameMap b c σ v, frameMap b c σ w⟫ = ⟪v,w⟫ := by
  have hrepr (v : SphereAmbient n) :
      ∑ i, b.augmentedBasis.repr (v,0) i • b.ambient i = v := by
    have h := congrArg Prod.fst (b.augmentedBasis.sum_repr (v,0))
    simpa only [Prod.fst_sum, Prod.smul_fst, augmentedBasis_apply] using h
  conv_lhs => rw [← hrepr v, ← hrepr w]
  conv_rhs => rw [← hrepr v, ← hrepr w]
  simp only [map_sum, map_smul, frameMap_vertex, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  simp only [inner_ambient, Equiv.apply_eq_iff_eq]

theorem det_frameMap_perm (b : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    LinearMap.det (frameMap b b σ) = (Equiv.Perm.sign σ : ℝ) := by
  rw [← mul_one (LinearMap.det _), ← LinearMap.det_id (A := ℝ) (M := ℝ),
    ← LinearMap.det_prodMap, ← augmentedChange_eq_prodMap]
  rw [← LinearMap.det_toMatrix b.augmentedBasis]
  have h : LinearMap.toMatrix b.augmentedBasis b.augmentedBasis
      (augmentedChange b b σ).toLinearMap = Equiv.Perm.permMatrix ℝ σ⁻¹ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.augmentedBasis.repr
      (b.augmentedBasis.equiv b.augmentedBasis σ (b.augmentedBasis j)) i = _
    rw [Basis.equiv_apply, Basis.repr_self]
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Equiv.eq_symm_apply,
      Finsupp.single_apply, eq_comm]
  rw [h, Matrix.det_permutation]
  simp

end RegularFrame
end TopComb.CriticalSphere
