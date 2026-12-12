module

public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Coindex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The regular simplex threshold as a lower bound on the critical scale

Below the regular simplex angle, the linear realization of every Rips simplex
in Euclidean space misses the origin. Carathéodory reduces a putative zero to
at most n+2 positive barycentric coordinates. Taking an inner product with
each vertex forces every weight to be strictly less than 1/(n+2).
-/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Real Set Finset

/-- Angular edge length of the regular simplex with n+2 vertices in Sⁿ. -/
def simplexAngle (n : ℕ) : ℝ := arccos (-1/((n:ℝ)+1))

/-- Spherical Jung bound at the origin, stated for arbitrary sets of unit vectors. -/
theorem zero_notMem_convexHull_of_inner {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n+1)))}
    (unit : ∀ x ∈ A, ‖x‖ = 1)
    (pair : ∀ x ∈ A, ∀ y ∈ A, -1/((n:ℝ)+1) < inner ℝ x y) : 0 ∉ convexHull ℝ A := by
  classical
  intro hzero
  obtain ⟨ι,_,z,w,subset,ind,hpos,mass,hz⟩ := eq_pos_convex_span_of_mem_convexHull hzero
  have mem (i : ι) : z i ∈ A := subset ⟨i,rfl⟩
  have count : Fintype.card ι ≤ n+2 := by
    have dim := (vectorSpan ℝ (Set.range z)).finrank_le
    rw [finrank_euclideanSpace_fin] at dim
    exact ind.card_le_finrank_succ.trans (by omega)
  have huniv : (univ : Finset ι).Nonempty := by
    by_contra! h
    simp [h] at mass
  have small (i : ι) : w i*((n:ℝ)+2) < 1 := by
    let L (j : ι) := w j * (((n:ℝ)+1) * inner ℝ (z i) (z j)+1)
    have positivity (j : ι) : 0<L j := by
      have h := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (pair _ (mem i) _ (mem j))
      exact mul_pos (hpos _) (by linarith)
    have row : ∑ j, w j*inner ℝ (z i) (z j) = 0 := by
      have h := congrArg (inner ℝ (z i)) hz
      simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using h
    have sum : ∑ j, L j = 1 := by
      calc
        _ = ∑ j, (((n:ℝ)+1)*(w j*inner ℝ (z i) (z j)) + w j) := by
          apply sum_congr rfl; intro j _; dsimp [L]; ring
        _ = 1 := by rw [sum_add_distrib,← mul_sum,row,mass]; ring
    have diag : L i = w i*((n:ℝ)+2) := by
      unfold L
      rw [inner_self_eq_one_of_norm_eq_one (unit _ (mem i))]
      ring
    by_cases other : ∃ j, j ≠ i
    · obtain ⟨j,hj⟩ := other
      simpa only [diag,sum] using single_lt_sum hj (mem_univ i) (mem_univ j) (positivity j)
        (fun j _ _ => (positivity j).le)
    · have hu : (univ : Finset ι) = {i} := by
        ext j; simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]; exact by_contra fun h => other ⟨j,h⟩
      rw [hu,sum_singleton] at hz
      have nz : z i ≠ 0 := by intro eq; simpa [eq] using unit _ (mem i)
      exact False.elim ((smul_ne_zero (hpos i).ne' nz) hz)
  have lt := sum_lt_sum_of_nonempty huniv fun i _ => small i
  rw [← sum_mul,mass,one_mul] at lt
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at lt
  have upper : (Fintype.card ι : ℝ) ≤ n+2 := by exact_mod_cast count
  linarith

private def vertexSum (n : ℕ) := Finsupp.linearCombination ℝ
  (fun x : Sphere n => (x.val : EuclideanSpace ℝ (Fin (n+1))))

/-- Linear extension from vertices to the weak simplicial realization is
continuous. Each face sees only finitely many barycentric coordinates. -/
private theorem continuous_vertexSum (n : ℕ) (K : AbstractSimplicialComplex (Sphere n)) :
    Continuous (fun x : K.Realization => vertexSum n x.val) := by
  classical
  apply AbstractSimplicialComplex.continuous_iff_faceInclusion.mpr
  intro σ
  have coords : Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ.val =>
      (x.val : Sphere n → ℝ)) := continuous_induced_dom
  have hc : Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ.val =>
      ∑ i ∈ σ.val, x.val i • i.val) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp coords).smul continuous_const
  apply hc.congr
  intro x
  simp only [Function.comp_apply,AbstractSimplicialComplex.faceInclusion_val]
  exact (Finsupp.sum_of_support_subset x.val (AbstractSimplicialComplex.StandardSimplex.support_subset x)
    (fun i t => t • i.val) (fun _ _ => zero_smul ..)).symm

/-- The normalized barycenter maps the Rips complex equivariantly into Sⁿ
strictly below the regular simplex angle. -/
theorem rips_indexLE_of_lt_simplexAngle {n : ℕ} {r : ℝ} (hr : r<π) (h0 : 0≤r)
    (hs : r < simplexAngle n) : IndexLE (Rips.action (Rips.whole n) hr h0) n := by
  classical
  let : DecidableEq (Sphere n) := Classical.decEq _
  let K := FlagComplex.complex (Rips.graph (Rips.whole n) hr) (Rips.refl (Rips.whole n) hr h0)
  apply indexLE_of_nonzero (⟨fun x : K.Realization => vertexSum n x.val,continuous_vertexSum n K⟩)
  · intro x h
    obtain ⟨σ,hσ,hx⟩ := AbstractSimplicialComplex.mem_realization_iff.mp x.property
    have himage := Set.mem_image_of_mem (vertexSum n) hx
    rw [(vertexSum n).image_convexHull] at himage
    simp only [Finset.coe_image,Set.image_image,vertexSum,
      Finsupp.linearCombination_single,one_smul] at himage
    change (vertexSum n) x.val ∈ convexHull ℝ (Subtype.val '' (σ : Set (Sphere n))) at himage
    change (vertexSum n) x.val = 0 at h
    rw [h] at himage
    apply zero_notMem_convexHull_of_inner (A := Subtype.val '' (σ : Set (Sphere n))) _ _ himage
    · rintro _ ⟨v,_,rfl⟩
      exact Rips.unit v
    · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
      have edge : Rips.θ v w ≤ r := hσ.2 v hv w hw
      rw [Rips.angle_formula] at edge
      exact lt_of_not_ge (fun hle => (edge.trans_lt hs).not_ge (arccos_le_arccos hle))
  · intro x
    change vertexSum n ((FlagComplex.deck (Rips.refl (Rips.whole n) hr h0)).realizationMap x).val =
      -vertexSum n x.val
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (FlagComplex.deck (Rips.refl (Rips.whole n) hr h0)) x,vertexSum,
      Finsupp.linearCombination_mapDomain]
    simp [Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_def,FlagComplex.deck,
      FlagComplex.map,Rips.graph,Rips.whole]
    change (∑ i ∈ x.val.support, x.val i • (-i.val)) = -∑ i ∈ x.val.support, x.val i • i.val
    simp only [smul_neg,Finset.sum_neg_distrib]

/-- For k≥n+1, the critical scale is at least the angular edge length of the
regular simplex. This is the lower bound of Theorem 5.2 of arXiv:2301.00246. -/
theorem simplexAngle_le_cnk {n k : ℕ} (hk : n+1≤k) : simplexAngle n ≤ cnk n k := by
  apply le_cnk (arccos_le_pi _)
  intro r h0 hr hc
  by_contra! hs
  have upper := (rips_indexLE_of_lt_simplexAngle hr h0 hs).index_le (le_refl (n:ℝ))
  have h : (k:ℝ) ≤ n := WithTop.coe_le_coe.mp (hc.le_index.trans upper)
  exact_mod_cast (show ¬k≤n by omega) (by exact_mod_cast h)

end TopComb.Rips
