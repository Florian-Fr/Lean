module

public import TopComb.Cohomology.Projective.LineProjection
public import TauCeti.Topology.Grassmannian.Plucker

public section

/-!
# Segre and Plücker coordinates

The Segre point of a tuple of projective lines in coordinates. The
linear alternating map takes a decomposable tensor to its Plücker minors.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SegreCoordinates.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Segre
open TauCeti Projectivization ContinuousMap
open scoped LinearAlgebra.Projectivization unitInterval

variable {N r : ℕ}
abbrev TensorCoords (N r : ℕ) := (Fin r → Fin N) → ℂ
abbrev WedgeCoords (N r : ℕ) := Set.powersetCard (Fin N) r → ℂ
abbrev Ambient (N r : ℕ) := TensorCoords N r × WedgeCoords N r

def tensor (v : Fin r → ComplexEuclidean N) : TensorCoords N r :=
  fun J => ∏ i, v i (J i)

theorem tensor_ne (v : Fin r → ComplexEuclidean N) (hn : ∀ i, v i ≠ 0) : tensor v ≠ 0 := by
  classical
  have h (i : Fin r) : ∃ j, v i j ≠ 0 := by
    by_contra! he
    exact hn i (by ext j; exact he j)
  choose J hJ using h
  exact fun eq => (Finset.prod_ne_zero_iff.mpr (fun i _ => hJ i)) (congrFun eq J)

private theorem tensor_scale (v : Fin r → ComplexEuclidean N) (c : Fin r → ℂ) :
    tensor (fun i => c i • v i) = (∏ i, c i) • tensor v := by
  funext J; simp [tensor,Finset.prod_mul_distrib]

private theorem continuous_tensor : Continuous (tensor (N := N) (r := r)) := by
  unfold tensor; fun_prop

def point (p : Fin r → ComplexLines N) : Projectivization ℂ (TensorCoords N r) :=
  mk ℂ (tensor fun i => (p i).rep) (tensor_ne _ fun i => (p i).rep_ne_zero)

theorem point_mk (v : Fin r → ComplexEuclidean N) (h : ∀ i, v i ≠ 0) :
    point (fun i => mk ℂ (v i) (h i)) = mk ℂ (tensor v) (tensor_ne v h) := by
  choose c hc using fun i => exists_smul_eq_mk_rep ℂ (v i) (h i)
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨∏ i, (c i : ℂ),?_⟩
  rw [←tensor_scale]
  exact congrArg tensor (funext hc)

theorem continuous_point : Continuous (point (N := N) (r := r)) := by
  let q := Pi.map fun _ : Fin r => (mk' ℂ : {v : ComplexEuclidean N // v ≠ 0} → ComplexLines N)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_mk'
  apply hq.isQuotientMap.continuous_iff.mpr
  have h : Continuous (fun v : Fin r → {w : ComplexEuclidean N // w ≠ 0} => tensor (fun i => (v i).val)) :=
    continuous_tensor.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  exact (continuous_mk (K := ℂ) h (fun v => tensor_ne _ fun i => (v i).property)).congr
    (fun v => (point_mk _ (fun i => (v i).property)).symm)

/-- Antisymmetrization in ordered matrix coordinates, followed by restriction
to the increasing column sets. -/
def alternating : TensorCoords N r →ₗ[ℂ] WedgeCoords N r where
  toFun z s := ∑ perm : Equiv.Perm (Fin r), (Equiv.Perm.sign perm : ℤ) •
    z (fun i => Set.powersetCard.ofFinEmbEquiv.symm s (perm.symm i))
  map_add' z w := by ext s; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c z := by ext s; simp [Finset.mul_sum,mul_left_comm]

theorem alternating_tensor (v : Fin r → ComplexEuclidean N) :
    alternating (tensor v) = plucker (fun i => (EuclideanSpace.equiv _ ℂ) (v i)) := by
  ext s
  rw [plucker_apply,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro perm _
  rw [Units.smul_def]
  congr 1
  exact (Equiv.prod_comp perm (fun i => v i (Set.powersetCard.ofFinEmbEquiv.symm s (perm.symm i)))).symm.trans
    (Finset.prod_congr rfl fun i _ => by simp)

variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace X]

/-- Linear interpolation gives a projective homotopy on a family of lines
whenever it stays nonzero on those lines. -/
theorem homotopic_linear {g₀ g₁ : C(X,ℙ ℂ W)} (f : C(X,ℙ ℂ V))
    (w : X → V) (nw : ∀ x, w x ≠ 0) (hw : ∀ x, f x = mk ℂ (w x) (nw x))
    (A B : V →L[ℂ] W) [Nonempty (ℙ ℂ W)]
    (hn : ∀ (t : I) x, (1-(t.val:ℂ)) • A (w x) + (t.val:ℂ) • B (w x) ≠ 0)
    (h₀ : ∀ x, ∀ h, mk ℂ (A (w x)) h = g₀ x)
    (h₁ : ∀ x, ∀ h, mk ℂ (B (w x)) h = g₁ x) : g₀.Homotopic g₁ := by
  let G (t : I) : V →ₗ[ℂ] W := (1-(t.val:ℂ)) • A.toLinearMap + (t.val:ℂ) • B.toLinearMap
  have hc : Continuous (fun p : I × V => G p.1 p.2) := by
    change Continuous (fun p : I × V => (1-(p.1.val:ℂ)) • A p.2 + (p.1.val:ℂ) • B p.2)
    fun_prop
  have hd (p : I × X) : f p.2 ∈ linearProjectionDomain (G p.1)  := by
    rw [hw,mk_mem_linearProjectionDomain_iff]
    exact hn p.1 p.2
  let F (p : I × X) := linearProjection (G p.1) (f p.2)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun p =>
    (continuousAt_linearProjection hc (hd p)).comp (f := fun z : I × X => (z.1,f z.2))
      (continuous_fst.prodMk (f.continuous.comp continuous_snd)).continuousAt
  refine ⟨{ toContinuousMap := ⟨F,hF⟩, map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }⟩
  · change linearProjection (G 0) (f x) = _
    have e : G 0 = A.toLinearMap := by ext; simp [G]
    have h := hn 0 x
    simp at h
    rw [e,hw,linearProjection_mk _ _ h]
    exact h₀ x h
  · change linearProjection (G 1) (f x) = _
    have e : G 1 = B.toLinearMap := by ext; simp [G]
    have h := hn 1 x
    simp at h
    rw [e,hw,linearProjection_mk _ _ h]
    exact h₁ x h

end TopComb.Geometry.Segre
