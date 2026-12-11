module

public import TopComb.MW.LML.AssemblyColumn
public import TopComb.MW.LML.AssemblyDiskGerm
public import TopComb.MW.LML.CubeShell

@[expose] public section

/-! # Concordance classification of PL disk automorphisms by the two signs. -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ}

private theorem interval_rescale {r : ℝ} (hr : r<1) :
    ∃ a : PLEquiv (Icc (-1 : ℝ) 1) (Icc r 1),
      (a.toHomeomorph ⟨-1,by norm_num⟩ : ℝ) = r ∧
      (a.toHomeomorph ⟨1,by norm_num⟩ : ℝ) = 1 := by
  let c := (1-r)/2
  have hc : 0 < c := by dsimp [c]; linarith
  let b := 1-c
  have h₀ : c*(-1)+b = r := by dsimp [b,c]; ring
  have h₁ : c*1+b = 1 := by dsimp [b];ring
  let F (t : ℝ) := c*t+b
  let G (t : ℝ) := c⁻¹*(t-b)
  refine ⟨PLEquiv.ofInverse F G (isPLOn_add (isPLOn_const_mul (isPLOn_id _) _) (isPLOn_const' _ _))
    (isPLOn_const_mul (isPLOn_add (isPLOn_id _) (isPLOn_const' (-b) _)) _) ?_ ?_ ?_ ?_,h₀,h₁⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := hx
    change r ≤ c*x+b ∧ c*x+b ≤ 1
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hl hc.le],by linarith [mul_le_mul_of_nonneg_left hu hc.le]⟩
  · intro y hy
    obtain ⟨hl,hu⟩ := hy
    change -1 ≤ c⁻¹*(y-b) ∧ c⁻¹*(y-b) ≤ 1
    rw [← div_eq_inv_mul,le_div_iff₀ hc,div_le_iff₀ hc]
    constructor <;> linarith
  · intro x _
    change c⁻¹ * (c*x+b-b) = x
    rw [add_sub_cancel_right,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  · intro x _
    change c*(c⁻¹*(x-b))+b=x
    rw [←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,sub_add_cancel]

private theorem shell_chart {r : ℝ} (hr : 0 < r) (hr1 : r<1) :
    ∃ C : PLEquiv (CubeBd n ×ˢ Icc (-1 : ℝ) 1) (cubeShell n r),
      (∀ x : CubeBd n, (C.toHomeomorph ⟨((x : V n),-1),x.2,by norm_num⟩ : V n) = r • (x : V n)) ∧
      ∀ x : CubeBd n, (C.toHomeomorph ⟨((x : V n),1),x.2,by norm_num⟩ : V n) = x := by
  obtain ⟨a,h₀,h₁⟩ := interval_rescale hr1
  obtain ⟨P,hP⟩ := exists_product_map (PLEquiv.refl (CubeBd n)) a
  let b := cubeShellEquiv n r hr hr1
  refine ⟨P.trans b,fun x => ?_,fun x => ?_⟩
  · have h := hP ⟨((x : V n),-1),x.2,by norm_num⟩
    rw [h₀] at h
    exact (congrArg (fun z => (b.toHomeomorph z : V n)) (Subtype.ext h)).trans (cubeShellEquiv_inner _ _ _ _ x)
  · have h := hP ⟨((x : V n),1),x.2,by norm_num⟩
    rw [h₁] at h
    exact (congrArg (fun z => (b.toHomeomorph z : V n)) (Subtype.ext h)).trans (cubeShellEquiv_outer _ _ _ _ x)

private theorem shell_straighten (S E f : PLEquiv (Cube n) (Cube n)) (r : ℝ) (hr : 0 < r) (hr1 : r<1)
    (L : V n →ₗ[ℝ] V n) (ls : ∀ x : Cube n, (S.toHomeomorph x : V n) = L x)
    (li : ∀ x : V n, L (L x) = x) (ln : ∀ x : V n, ‖L x‖ = ‖x‖)
    (ho : ∀ x : Cube n, (x : V n) ∈ CubeBd n → (E.toHomeomorph x : V n) = f.toHomeomorph x)
    (hi : ∀ x : Cube n, ‖(x : V n)‖ ≤ r → (E.toHomeomorph x : V n) = S.toHomeomorph x) :
    DiskConcordant S f := by
  have n₀ (x : Cube n) (hx : ‖(x : V n)‖ ≤ r) : ‖(E.toHomeomorph x : V n)‖ = ‖(x : V n)‖ := by
    rw [hi x hx,ls,ln]
  have n₁ (x : Cube n) (hy : ‖(E.toHomeomorph x : V n)‖ ≤ r) : ‖(E.toHomeomorph x : V n)‖ = ‖(x : V n)‖ := by
    let y := L (E.toHomeomorph x)
    have hy' : ‖y‖ ≤ r := (ln _).le.trans hy
    let z : Cube n := ⟨y,mem_closedBall_zero_iff.2 (hy'.trans hr1.le)⟩
    have h : E.toHomeomorph z = E.toHomeomorph x := Subtype.ext ((hi z hy').trans ((ls z).trans (li _)))
    have e := congrArg (fun z : Cube n => ‖(z : V n)‖) (E.toHomeomorph.injective h)
    exact (ln _).symm.trans e
  have hpair : E.MapsPair (cubeShell n r) (cubeShell n r) := by
    intro x
    have hx := mem_closedBall_zero_iff.1 x.2
    have hy := mem_closedBall_zero_iff.1 (E.toHomeomorph x).2
    change (r ≤ ‖(E.toHomeomorph x : V n)‖ ∧ ‖(E.toHomeomorph x : V n)‖ ≤ 1) ↔
      r ≤ ‖(x : V n)‖ ∧ ‖(x : V n)‖ ≤ 1
    rw [and_iff_left hy,and_iff_left hx]
    constructor
    · intro h
      by_contra! hl
      exact hl.not_ge ((n₀ x hl.le) ▸ h)
    · intro h
      by_contra! hl
      exact hl.not_ge ((n₁ x hl.le).symm ▸ h)
  have hsub : cubeShell n r ⊆ Cube n := fun _ hy => mem_closedBall_zero_iff.2 hy.2
  let A := E.restrictPair hsub hsub hpair
  obtain ⟨C,h₀,h₁⟩ := shell_chart (n := n) hr hr1
  apply diskConcordant_of_side ((C.trans A).trans C.symm)
  · intro x
    let src : CubeBd n ×ˢ Icc (-1 : ℝ) 1 := ⟨((x : V n),-1),x.2,by norm_num⟩
    let sx : Cube n := S.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩
    have hs : (sx : V n) ∈ CubeBd n := by
      change (S.toHomeomorph _ : V n) ∈ CubeBd n
      rw [ls,mem_sphere_zero_iff_norm,ln]
      exact mem_sphere_zero_iff_norm.1 x.2
    let dst : CubeBd n ×ˢ Icc (-1 : ℝ) 1 := ⟨((sx : V n),-1),hs,by norm_num⟩
    let z : Cube n := ⟨C.toHomeomorph src,hsub (C.toHomeomorph src).2⟩
    have hz : (z : V n) = r • (x : V n) := h₀ x
    have hnr : ‖(z : V n)‖ ≤ r := by
      rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.1 x.2,mul_one]
    have h : A.toHomeomorph (C.toHomeomorph src) = C.toHomeomorph dst := by
      apply Subtype.ext
      calc
        _ = (E.toHomeomorph z : V n) := E.restrictPair_apply _ _ _ _
        _ = L (z : V n) := (hi z hnr).trans (ls z)
        _ = r • (sx : V n) := by rw [hz,L.map_smul,show (sx : V n) = L x from ls _]
        _ = _ := (h₀ ⟨sx,hs⟩).symm
    exact congrArg Subtype.val (C.toHomeomorph.symm_apply_eq.2 h)
  · intro x
    let src : CubeBd n ×ˢ Icc (-1 : ℝ) 1 := ⟨((x : V n),1),x.2,by norm_num⟩
    let fx : Cube n := f.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩
    have hs : (fx : V n) ∈ CubeBd n := by
      have eq := f.image_plBoundary (isPLBall_closedBall n) ⟨x,sphere_subset_closedBall x.2⟩
      rw [plBoundary_closedBall] at eq
      exact eq.2 x.2
    let dst : CubeBd n ×ˢ Icc (-1 : ℝ) 1 := ⟨((fx : V n),1),hs,by norm_num⟩
    let z : Cube n := ⟨C.toHomeomorph src,hsub (C.toHomeomorph src).2⟩
    have hz : z = ⟨x,sphere_subset_closedBall x.2⟩ := Subtype.ext (h₁ x)
    have h : A.toHomeomorph (C.toHomeomorph src) = C.toHomeomorph dst := by
      apply Subtype.ext
      calc
        _ = (E.toHomeomorph z : V n) := E.restrictPair_apply _ _ _ _
        _ = (fx : V n) := by rw [hz];exact ho _ x.2
        _ = _ := (h₁ ⟨fx,hs⟩).symm
    exact congrArg Subtype.val (C.toHomeomorph.symm_apply_eq.2 h)

/-- Any PL disk automorphism is concordant, on the whole disk at both ends, to the
identity or to reflection in an arbitrarily prescribed coordinate. -/
theorem diskConcordant_or_reflection (i : Fin n) (f : PLEquiv (Cube n) (Cube n)) :
    DiskConcordant f (PLEquiv.refl _) ∨ DiskConcordant f (diskCoordinateReflection i) := by
  obtain ⟨S,E,r,hs,hr,hr1,ho,hi⟩ := exists_disk_standard_germ i f
  rcases hs with rfl | rfl
  · exact Or.inl (shell_straighten _ _ _ _ hr hr1 LinearMap.id (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) ho hi).symm
  · apply Or.inr
    apply (shell_straighten _ _ _ _ hr hr1 (negCoord i).toLinearMap (diskCoordinateReflection_apply i) ?_ ?_ ho hi).symm
    · intro x
      ext j
      by_cases h : j=i <;> simp [negCoord_apply,h]
    · intro x
      have h (z : V n) : ‖negCoord i z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
        by simpa only [Real.norm_eq_abs,abs_negCoord_apply] using norm_le_pi_norm z j
      have he : negCoord i (negCoord i x) = x := funext fun j => by by_cases hj : j=i <;> simp [negCoord_apply,hj]
      exact (h x).antisymm (by simpa only [he] using h (negCoord i x))

/-- A disk map with a positive-determinant affine patch is concordant to the identity. -/
theorem diskConcordant_id_of_positive_patch (f : PLEquiv (Cube n) (Cube n)) (hf : HasPositiveAffinePatch f) :
    DiskConcordant f (PLEquiv.refl _) := by
  obtain ⟨E,r,hr,hr1,ho,hi⟩ := exists_disk_identity_germ_of_positive_patch f hf
  exact (shell_straighten (PLEquiv.refl _) E f r hr hr1 LinearMap.id (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ho hi).symm

end TopComb.MW.LinearFrame.LML
