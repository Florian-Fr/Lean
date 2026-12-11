module

public import TopComb.MW.LML.AssemblyLinearGerm
public import TopComb.MW.LML.AssemblyDiskConcordance
public import TopComb.MW.PLB.Finger.Choice

@[expose] public section

/-! # Straightening an affine patch of a PL disk automorphism with prescribed boundary. -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal Filter Topology Matrix

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Mat" => fun n : ℕ => Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private theorem restrict_supported {F : V n → V n} (hF : TauCeti.IsPLOn F univ)
    (hb : Function.Bijective F) (ho : ∀ x, 1 ≤ ‖x‖ → F x = x) :
    ∃ H : PLEquiv (Cube n) (Cube n), ∀ x : Cube n, (H.toHomeomorph x : V n) = F x := by
  have hmem (x : V n) : F x ∈ Cube n ↔ x ∈ Cube n := by
    constructor
    · intro hx
      by_contra hn
      have hn' : 1 ≤ ‖x‖ := (lt_of_not_ge (fun h => hn (mem_closedBall_zero_iff.2 h))).le
      exact hn (ho x hn' ▸ hx)
    · intro hx
      by_contra hn
      have hn' : 1 ≤ ‖F x‖ := (lt_of_not_ge (fun h => hn (mem_closedBall_zero_iff.2 h))).le
      have he : F x = x := hb.1 (ho (F x) hn')
      exact hn (he.symm ▸ hx)
  have hi : F '' Cube n = Cube n := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hmem x).2 hx
    · obtain ⟨x,rfl⟩ := hb.2 y
      exact fun hy => ⟨x,(hmem x).1 hy,rfl⟩
  refine ⟨PLEquiv.ofInjOn' (isCell_closedBall n).isCompactPolyhedron (hF.mono (subset_univ _))
    hb.1.injOn hi, PLEquiv.ofInjOn'_apply _ _ _ _⟩

private def EqualBoundary (f g : PLEquiv (Cube n) (Cube n)) : Prop :=
  ∀ x : Cube n, (x : V n) ∈ CubeBd n → (f.toHomeomorph x : V n) = g.toHomeomorph x

private theorem mem_boundary (e : PLEquiv (Cube n) (Cube n)) (x : Cube n) :
    (e.toHomeomorph x : V n) ∈ CubeBd n ↔ (x : V n) ∈ CubeBd n := by
  have h := e.image_plBoundary (isPLBall_closedBall n) x
  rwa [plBoundary_closedBall] at h

private theorem boundary_inv (e : PLEquiv (Cube n) (Cube n)) (h : EqualBoundary e (PLEquiv.refl _)) :
    EqualBoundary e.symm (PLEquiv.refl _) := by
  intro x hx
  have he : e.toHomeomorph x = x := Subtype.ext (h x hx)
  exact congrArg Subtype.val ((e.toHomeomorph.symm_apply_eq).2 he.symm)

private def HasGerm (f : PLEquiv (Cube n) (Cube n)) (g : V n → V n) : Prop :=
  ∀ᶠ z in 𝓝 (0 : V n), ∀ hz : z ∈ Cube n, (f.toHomeomorph ⟨z,hz⟩ : V n) = g z

private theorem translation (a : V n) (ha : ‖a‖ < 1) :
    ∃ e : PLEquiv (Cube n) (Cube n), EqualBoundary e (PLEquiv.refl _) ∧
      HasGerm e (fun x => x+a) := by
  obtain ⟨F,hpl,hb,ho,he⟩ := exists_supported_affineGerm a 0 ha (by simp)
  obtain ⟨e,h⟩ := restrict_supported hpl hb ho
  refine ⟨e, fun x hx => (h x).trans (ho x (mem_sphere_zero_iff_norm.1 hx).ge), ?_⟩
  filter_upwards [he] with z hz
  intro hh
  simpa only [zero_apply,add_zero] using (h ⟨_,hh⟩).trans hz

/-- A full-dimensional positively oriented affine patch of the given disk map. -/
def HasPositiveAffinePatch (e : PLEquiv (Cube n) (Cube n)) : Prop :=
  ∃ (a : Cube n) (r : ℝ) (B : V n →L[ℝ] V n), 0 < r ∧ closedBall (a : V n) r ⊆ ball 0 1 ∧
    0 < (LinearMap.toMatrix' B.toLinearMap).det ∧ ∀ x : Cube n, (x : V n) ∈ closedBall (a:V n) r →
      (e.toHomeomorph x : V n) = (e.toHomeomorph a : V n) + B ((x : V n) - a)

private theorem centered_germ_from_patch (e : PLEquiv (Cube n) (Cube n)) {a : Cube n} {r : ℝ}
    {B : V n →L[ℝ] V n} (hr : 0 < r) (ha : closedBall (a : V n) r ⊆ ball 0 1)
    (heq : ∀ x : Cube n, (x : V n) ∈ closedBall (a:V n) r →
      (e.toHomeomorph x : V n) = (e.toHomeomorph a : V n) + B ((x : V n) - a)) :
    let M := LinearMap.toMatrix' B.toLinearMap
    M.det ≠ 0 ∧ ∃ e' : PLEquiv (Cube n) (Cube n), EqualBoundary e' e ∧ HasGerm e' M.mulVec := by
  let M := LinearMap.toMatrix' B.toLinearMap
  obtain ⟨f,g,_,_,hm,_,hi,_,he,_⟩ := UKCollar.exists_maps' e
  have hinj : InjOn f (Cube n) := fun x hx y hy hh => (hi x hx).symm.trans ((congrArg g hh).trans (hi y hy))
  have hB (x : V n) (hx : x ∈ closedBall (a:V n) r) : f x = f a + B (x-(a:V n)) := by
    have hx' := ball_subset_closedBall (ha hx)
    rw [he _ hx',he _ a.2]
    exact heq ⟨x,hx'⟩ hx
  have hb₀ : (a:V n) ∈ ball 0 1 := ha (mem_closedBall_self hr.le)
  have hac : (a:V n) ∈ Cube n := ball_subset_closedBall hb₀
  have hay : f a ∈ ball 0 1 := by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hm hac)).lt_of_ne ?_)
    intro h
    have hs : f a ∈ CubeBd n := mem_sphere_zero_iff_norm.2 h
    rw [he a hac,mem_boundary] at hs
    exact (mem_ball_zero_iff.1 hb₀).ne (mem_sphere_zero_iff_norm.1 hs)
  have ker : B.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    let s := r/(‖x‖+1)
    have hs : 0 < s := div_pos hr (by positivity)
    have hs' : s * (‖x‖+1) = r := div_mul_cancel₀ _ (by positivity)
    have hz : (a:V n) + s • x ∈ closedBall (a:V n) r := by
      rw [mem_closedBall_iff_norm,add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      nlinarith
    have hh := hB (a+s • x) hz
    simp only [add_sub_cancel_left,map_smul,show B x = 0 from hx,smul_zero,add_zero] at hh
    have hz' := hinj (ball_subset_closedBall (ha hz)) hac hh
    have hz'' : s • x = 0 := add_left_cancel (hz'.trans (add_zero (a:V n)).symm)
    exact (smul_eq_zero.1 hz'').resolve_left hs.ne'
  have het (x : V n) : M *ᵥ x = B x := LinearMap.toMatrix'_mulVec _ _
  have hmI : Function.Injective M.mulVec := fun x y h => (LinearMap.ker_eq_bot.1 ker) ((het x).symm.trans (h.trans (het y)))
  have hd := ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 hmI)).ne_zero
  obtain ⟨T,hT,gT⟩ := translation (a:V n) (mem_ball_zero_iff.1 hb₀)
  obtain ⟨U,hU,gU⟩ := translation (f a) (mem_ball_zero_iff.1 hay)
  let e' := (T.trans e).trans U.symm
  refine ⟨hd,e',?_,?_⟩
  · intro x hx
    have eqT : T.toHomeomorph x = x := Subtype.ext (hT x hx)
    change (U.symm.toHomeomorph (e.toHomeomorph (T.toHomeomorph x)) : V n) = _
    rw [eqT]
    exact boundary_inv U hU _ ((mem_boundary e x).2 hx)
  · have b0 : Tendsto B (𝓝 0) (𝓝 0) := by
      have ht : Tendsto B (𝓝 0) (𝓝 (B 0)) := B.continuous.continuousAt
      rwa [map_zero] at ht
    have gU' := b0.eventually gU
    have cb0 : Cube n ∈ 𝓝 (0 : V n) := closedBall_mem_nhds _ one_pos
    have bb := closedBall_mem_nhds (0 : V n) hr
    filter_upwards [gT,gU',b0.eventually cb0,bb] with x htx hux hbx hxr
    intro hx
    have hta : (T.toHomeomorph ⟨x,hx⟩ : V n) ∈ closedBall (a:V n) r := by
      rw [htx hx,mem_closedBall_iff_norm,add_sub_cancel_right]
      exact mem_closedBall_zero_iff.1 hxr
    have eq := hB _ hta
    have hs : (T.toHomeomorph ⟨x,hx⟩ : V n) - a = x := by rw [htx hx,add_sub_cancel_right]
    rw [he _ (T.toHomeomorph ⟨x,hx⟩).2,hs] at eq
    have hu : (U.toHomeomorph ⟨B x,hbx⟩ : V n) = (e.toHomeomorph (T.toHomeomorph ⟨x,hx⟩) : V n) := by
      rw [hux hbx,add_comm,eq]
    change (U.toHomeomorph.symm (e.toHomeomorph (T.toHomeomorph ⟨x,hx⟩)) : V n) = _
    exact (congrArg Subtype.val ((U.toHomeomorph.symm_apply_eq).2 (Subtype.ext hu.symm))).trans (het x).symm

private theorem centered_germ (e : PLEquiv (Cube n) (Cube n)) :
    ∃ M : Mat n, M.det ≠ 0 ∧
      ∃ e' : PLEquiv (Cube n) (Cube n), EqualBoundary e' e ∧ HasGerm e' M.mulVec := by
  obtain ⟨f,_,hf,_,_,_,_,_,he,_⟩ := UKCollar.exists_maps' e
  obtain ⟨a,r,B,hr,ha,hB⟩ := TopComb.MW.L4.Finger.exists_affine_ball
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _))
  let x : Cube n := ⟨a,ball_subset_closedBall (ha (mem_closedBall_self hr.le))⟩
  refine ⟨LinearMap.toMatrix' B.toLinearMap,centered_germ_from_patch (a:=x) e hr ha ?_⟩
  intro z hz
  rw [← he _ z.2,← he _ x.2]
  exact hB z hz

private def reflectionMatrix (i : Fin n) : Mat n :=
  Matrix.diagonal fun j => if j=i then -1 else 1

private theorem reflection_det (i : Fin n) : (reflectionMatrix i).det = -1 := by
  simp [reflectionMatrix,Matrix.det_diagonal,Finset.prod_ite_eq']

private theorem reflection_mulVec (i : Fin n) (x : V n) : reflectionMatrix i *ᵥ x = negCoord i x := by
  ext j
  by_cases h : j=i <;> simp [reflectionMatrix, Matrix.mulVec_diagonal,negCoord_apply,h]

private theorem normalize_centered_germ (e F S : PLEquiv (Cube n) (Cube n))
    (M N : Mat n) (hFb : EqualBoundary F e) (hFg : HasGerm F M.mulVec)
    (hpos : 0 < (M*N).det) (hsN : ∀ x : Cube n, (S.toHomeomorph x : V n) = N *ᵥ (x : V n))
    (hNN : ∀ x : V n, N *ᵥ (N *ᵥ x) = x) :
    ∃ (E : PLEquiv (Cube n) (Cube n)) (r : ℝ), 0 < r ∧ r < 1 ∧ EqualBoundary E e ∧
      ∀ x : Cube n, ‖(x : V n)‖ ≤ r → (E.toHomeomorph x : V n) = S.toHomeomorph x := by
  obtain ⟨G,hG,hi,ho,hg⟩ := realizesMatrix_of_det_pos _ hpos
  obtain ⟨A,hA⟩ := restrict_supported hG hi ho
  have hAb : EqualBoundary A (PLEquiv.refl _) := fun x hx => (hA x).trans (ho _ (mem_sphere_zero_iff_norm.1 hx).ge)
  let E := F.trans A.symm
  have hb : EqualBoundary E e := fun x hx =>
    (boundary_inv A hAb _ ((mem_boundary F x).2 hx)).trans (hFb x hx)
  have hn : Tendsto N.mulVec (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (Matrix.toLin' N) (𝓝 0) (𝓝 (Matrix.toLin' N 0)) := (Matrix.toLin' N).continuous_of_finiteDimensional.continuousAt
    rw [map_zero] at ht
    exact (show (Matrix.toLin' N : V n → V n) = N.mulVec from funext fun z => Matrix.toLin'_apply N z) ▸ ht
  have hg' : ∀ᶠ x : V n in 𝓝 0, ∀ hx : x ∈ Cube n,
      (E.toHomeomorph ⟨x,hx⟩ : V n) = S.toHomeomorph ⟨x,hx⟩ := by
    filter_upwards [hFg,hg.comp_tendsto hn] with x hF hGx
    intro hx
    let xx : Cube n := ⟨x,hx⟩
    have hA' := hA (S.toHomeomorph xx)
    change G (N *ᵥ x) = (M*N) *ᵥ (N *ᵥ x) at hGx
    rw [hsN] at hA'
    change _ = G (N *ᵥ x) at hA'
    rw [hGx,← Matrix.mulVec_mulVec,hNN] at hA'
    exact congrArg Subtype.val ((A.toHomeomorph.symm_apply_eq).2 (Subtype.ext ((hF hx).trans hA'.symm)))
  obtain ⟨r,hr,heq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hg'
  refine ⟨E,min r (1/2),lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num),hb,fun x hx => ?_⟩
  exact heq (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _))) x.2

/-- An affine patch may be straightened to either sign at the center without changing
the given map anywhere on the outer boundary. -/
theorem exists_disk_standard_germ (i : Fin n) (e : PLEquiv (Cube n) (Cube n)) :
    ∃ (S : PLEquiv (Cube n) (Cube n)) (E : PLEquiv (Cube n) (Cube n)) (r : ℝ),
      (S = PLEquiv.refl _ ∨ S = diskCoordinateReflection i) ∧ 0 < r ∧ r < 1 ∧
      (∀ x : Cube n, (x : V n) ∈ CubeBd n → (E.toHomeomorph x : V n) = e.toHomeomorph x) ∧
      ∀ x : Cube n, ‖(x : V n)‖ ≤ r → (E.toHomeomorph x : V n) = S.toHomeomorph x := by
  obtain ⟨M,hd,F,hFb,hFg⟩ := centered_germ e
  suffices h : ∃ (S : PLEquiv (Cube n) (Cube n)) (N : Mat n),
      (S = PLEquiv.refl _ ∨ S = diskCoordinateReflection i) ∧ 0 < (M*N).det ∧
      (∀ x : Cube n, (S.toHomeomorph x : V n) = N *ᵥ (x : V n)) ∧
      ∀ x : V n, N *ᵥ (N *ᵥ x) = x by
    obtain ⟨S,N,hs,hpos,hsN,hNN⟩ := h
    obtain ⟨E,r,hr,hr1,hB,hg⟩ := normalize_centered_germ e F S M N hFb hFg hpos hsN hNN
    exact ⟨S,E,r,hs,hr,hr1,hB,hg⟩
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨diskCoordinateReflection i,reflectionMatrix i,Or.inr rfl,?_,fun x => (reflection_mulVec i x).symm,fun x => ?_⟩
    · rw [Matrix.det_mul,reflection_det,mul_neg_one]
      exact neg_pos.2 hneg
    · rw [reflection_mulVec,reflection_mulVec]
      ext j
      by_cases h : j=i <;> simp [negCoord_apply,h]
  · exact ⟨PLEquiv.refl _,1,Or.inl rfl,by simpa using hpos,fun x => (Matrix.one_mulVec _).symm,by simp⟩

/-- A specified positive affine patch permits the identity germ, retaining the original
parametrization on the outer boundary. -/
theorem exists_disk_identity_germ_of_positive_patch (e : PLEquiv (Cube n) (Cube n)) (h : HasPositiveAffinePatch e) :
    ∃ (E : PLEquiv (Cube n) (Cube n)) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ x : Cube n, (x : V n) ∈ CubeBd n → (E.toHomeomorph x : V n) = e.toHomeomorph x) ∧
      ∀ x : Cube n, ‖(x : V n)‖ ≤ r → (E.toHomeomorph x : V n) = x := by
  obtain ⟨a,r,B,hr,ha,hpos,he⟩ := h
  obtain ⟨_,F,hFb,hFg⟩ := centered_germ_from_patch e hr ha he
  exact normalize_centered_germ e F (PLEquiv.refl _) _ 1 hFb hFg (by simpa using hpos)
    (fun x => (Matrix.one_mulVec _).symm) (by simp)

end TopComb.MW.LinearFrame.LML
