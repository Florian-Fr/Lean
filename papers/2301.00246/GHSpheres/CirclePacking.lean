module

public import GHSpheres.ProjectivePacking
public import TopComb.Index.Connectivity

/-! # Equally spaced lines in the projective circle and Theorem 5.1 -/

@[expose] public section

noncomputable section
namespace GHSpheres

open TopComb TopComb.Examples Real

/-- The point at angle `t` in the oriented coordinate plane. -/
def circlePoint (t : ℝ) : Rips.S 1 :=
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cos t, sin t]
  ⟨v, mem_sphere_zero_iff_norm.mpr (by
    have hs := EuclideanSpace.real_norm_sq_eq v
    simp [v,Fin.sum_univ_two] at hs
    exact hs.resolve_right (by change ‖v‖ ≠ -1; linarith [norm_nonneg v]))⟩

/-- Geodesic length along a circular arc of at most a half turn. -/
theorem angle_circlePoint {s t : ℝ} (hst : s ≤ t) (hπ : t-s ≤ π) :
    Rips.θ (circlePoint s) (circlePoint t) = t-s := by
  rw [Rips.angle_formula, ← arccos_cos (sub_nonneg.mpr hst) hπ]
  congr 1
  simp [circlePoint,PiLp.inner_apply,Fin.sum_univ_two,cos_sub]

/-- `k+1` equally spaced unoriented lines with projective separation `π/(k+1)`. -/
theorem exists_packed_circle (k : ℕ) : ∃ C : Finset (RP 1),
    Rips.Packed (π / ((k:ℝ)+1)) C ∧ C.card = k+1 := by
  classical
  let δ := π / ((k:ℝ)+1)
  have hδ : 0 < δ := div_pos pi_pos (by positivity)
  have turns : ((k:ℝ)+1) * δ = π := by dsimp [δ]; field_simp
  let v (i : Fin (k+1)) := projection 1 (circlePoint ((i.val : ℝ)*δ))
  have ordered {i j : Fin (k+1)} (hij : i < j) : δ ≤ Rips.pdist (v i) (v j) := by
    have hgap : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hlast : (j.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show j.val ≤ k by omega)
    have hfirst : 0 ≤ (i.val:ℝ) := by positivity
    have lower : δ ≤ (j.val:ℝ)*δ - (i.val:ℝ)*δ := by nlinarith [mul_le_mul_of_nonneg_right hgap hδ.le]
    have upper : (j.val:ℝ)*δ - (i.val:ℝ)*δ ≤ π - δ := by
      nlinarith [mul_le_mul_of_nonneg_right hlast hδ.le,mul_nonneg hfirst hδ.le]
    rw [Rips.pdist_proj,Rips.sep,Rips.neg_right,angle_circlePoint (by linarith) (by linarith)]
    exact le_min lower (by linarith)
  have gap {i j : Fin (k+1)} (hij : i ≠ j) : δ ≤ Rips.pdist (v i) (v j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered h
    · have hh := ordered h
      dsimp only [v] at hh ⊢
      simp only [Rips.pdist_proj,Rips.sep,Rips.neg_right] at hh ⊢
      rw [Rips.comm (circlePoint ((i.val:ℝ)*δ))]
      exact hh
  have inj : Function.Injective v := by
    intro i j he
    by_contra h
    have hx := gap h
    rw [he] at hx
    exact hδ.not_ge (hx.trans (Rips.pdist_self _))
  refine ⟨Finset.univ.image v,?_,by simp [Finset.card_image_of_injective _ inj]⟩
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact gap (fun he => hxy (congrArg v he))

/-- The projective circle packing gives the critical bound in every degree. -/
theorem cnk_circle_le_of_packing (k : ℕ) : cnk 1 k ≤ π - π / ((k:ℝ)+1) := by
  obtain ⟨C,hC,size⟩ := exists_packed_circle k
  apply cnk_le_of_packed (by positivity) _ C hC size.ge
  exact (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by nlinarith [show 0 ≤ π*(k:ℝ) by positivity])

/-- Even-degree upper bound of Theorem 5.1, including degree zero. -/
theorem cnk_circle_even_le (l : ℕ) : cnk 1 (2*l) ≤ 2*π*l/(2*(l:ℝ)+1) := by
  convert cnk_circle_le_of_packing (2*l) using 1
  push_cast
  field_simp
  ring

/-- The connectivity consequence of the Adamaszek–Adams homotopy classification
used in the open intervals between successive circle critical radii. -/
def CircleVRConnectivityInput : Prop :=
  ∀ (l : ℕ) (r : ℝ) (h0 : 0 ≤ r) (hπ : r < π),
    2*π*l/(2*(l:ℝ)+1) < r → r < 2*π*(l+1)/(2*(l:ℝ)+3) →
      ConnectedCover.ConnectedBelow (Rips.vr (Rips.whole 1) hπ h0).Realization (2*l+1)

/-- Odd-degree upper bound of Theorem 5.1 from the connectivity of the circle
Rips complex between successive critical radii. -/
theorem cnk_circle_odd_le_of_connectivity (h : CircleVRConnectivityInput) (l : ℕ) :
    cnk 1 (2*l+1) ≤ 2*π*l/(2*(l:ℝ)+1) := by
  let a := 2*π*l/(2*(l:ℝ)+1)
  let b := 2*π*(l+1)/(2*(l:ℝ)+3)
  have hab : a < b := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 2*(l:ℝ)+1) (by positivity : 0 < 2*(l:ℝ)+3)).mpr
    linarith only [pi_pos]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : b < π := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(l:ℝ)+3)).mpr
    linarith only [pi_pos]
  by_contra! hg
  obtain ⟨r,hr,hs⟩ := exists_between (lt_min hg hab)
  have h0 := ha.trans hr.le
  have hπ := (hs.trans_le (min_le_right _ _)).trans hb
  have inv : Function.Involutive (Rips.action (Rips.whole 1) hπ h0) := by
    intro p
    apply Subtype.ext
    simp only [Rips.action,FlagComplex.action,PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp]
    change Finsupp.mapDomain (Neg.neg ∘ Neg.neg) _ = _
    simp
  have hc := ConnectedCover.coindex inv (h l r h0 hπ hr (hs.trans_le (min_le_right _ _)))
  exact (hs.trans_le (min_le_left _ _)).not_ge (cnk_le_of_coindex h0 hπ hc)

end GHSpheres
