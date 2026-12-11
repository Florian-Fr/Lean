module

public import TopComb.MW.PLB.Statements
public import TopComb.MW.Global.Model

@[expose] public section

/-!
# Tools for the PL-B assemblies (local disjunction and local realization for `r ≥ 3`)

* `ExtOff F`: the extension hypothesis of local disjunction (`F^r|∂N^×` extends over `N^×` off the
  diagonal); `LDSol Reg F`: a solution of local disjunction for `F` in `Reg`.
* **The key reduction**: for a proper family `F'` equal to a proper family `F` on the boundary
  spheres, `tup F'` maps `CubeProdBd` off the diagonal as soon as `tup F` does
  (`tup_mapsTo_offDiag_of_eqOn`). Hence `ExtOff` moves along the straight line (`ExtOff.of_eqOn`),
  and local disjunction only depends on the boundary values (`LDSol.of_eqOn`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

variable {r d : ℕ} {n : Fin r → ℕ}

/-- The extension hypothesis of local disjunction: `F^r|∂N^×` extends over `N^×` into
`([-1,1]^d)^r − δ_r`. -/
def ExtOff (F : CubeFamily r d n) : Prop :=
  ∃ G : CubeSp n → Fin r → Fin d → ℝ, ContinuousOn G (CubeProd n) ∧
    MapsTo G (CubeProd n) (OffDiag r d (Cube d)) ∧ EqOn G (tup F) (CubeProdBd n)

/-- A solution of local disjunction for `F` in the class `Reg`. -/
def LDSol (Reg : FamilyClass r d) (F : CubeFamily r d n) : Prop :=
  ∃ F' : CubeFamily r d n, IsProperFamily F' ∧ Reg n F' ∧
    (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧ RFoldFree F'

theorem mem_cube_of_mem_cubeProd {x : CubeSp n} (hx : x ∈ CubeProd n) (i : Fin r) :
    x i ∈ Cube (n i) :=
  mem_closedBall_zero_iff.2 ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx))

/-- A point of the boundary sphere of the product cube has a coordinate on its boundary sphere. -/
theorem exists_mem_sphere_of_mem_cubeProdBd {x : CubeSp n} (hx : x ∈ CubeProdBd n) :
    ∃ j, x j ∈ sphere (0 : Fin (n j) → ℝ) 1 := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  by_contra h
  push Not at h
  have hlt : ∀ j, ‖x j‖ < 1 := fun j => lt_of_le_of_ne
    ((norm_le_pi_norm x j).trans hx1.le) fun e => h j (mem_sphere_zero_iff_norm.2 e)
  have : ‖x‖ < 1 := by
    rcases isEmpty_or_nonempty (Fin r) with hr | hr
    · rw [Subsingleton.elim x 0, norm_zero]; exact zero_lt_one
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
      exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        hj i (Finset.mem_univ _)) (hlt j)
  linarith

/-- **The key reduction.** If `F'` and `F` are proper and agree on the boundary spheres, and
`tup F` maps `∂N^×` off the diagonal, so does `tup F'`. -/
theorem tup_mapsTo_offDiag_of_eqOn {F F' : CubeFamily r d n} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1))
    (hbd : MapsTo (tup F) (CubeProdBd n) (OffDiag r d (Cube d))) :
    MapsTo (tup F') (CubeProdBd n) (OffDiag r d (Cube d)) := by
  intro x hx
  have hxc : ∀ i, x i ∈ Cube (n i) := mem_cube_of_mem_cubeProd (sphere_subset_closedBall hx)
  refine ⟨fun i => (hF' i).2.1 (hxc i), ?_⟩
  by_contra h
  push Not at h
  obtain ⟨j, hj⟩ := exists_mem_sphere_of_mem_cubeProdBd hx
  have hFj : F' j (x j) ∈ sphere 0 1 := by
    rw [heq j hj]; exact ((hF j).2.2 _ (hxc j)).2 hj
  have hall : ∀ i, x i ∈ sphere (0 : Fin (n i) → ℝ) 1 := fun i =>
    ((hF' i).2.2 _ (hxc i)).1 (by rw [show F' i (x i) = F' j (x j) from h i j]; exact hFj)
  obtain ⟨_, i, k, hik⟩ := hbd hx
  apply hik
  simp only [tup]
  rw [← heq i (hall i), ← heq k (hall k)]
  exact h i k

/-- The straight line from `F` to `F'`. -/
def segFam (F F' : CubeFamily r d n) (t : ℝ) : CubeFamily r d n :=
  fun i x => (1 - t) • F i x + t • F' i x

theorem segFam_zero (F F' : CubeFamily r d n) : segFam F F' 0 = F := by
  funext i x; simp [segFam]

theorem segFam_one (F F' : CubeFamily r d n) : segFam F F' 1 = F' := by
  funext i x; simp [segFam]

theorem segFam_eqOn {F F' : CubeFamily r d n} (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1))
    (t : ℝ) (i : Fin r) : EqOn (segFam F F' t i) (F i) (sphere 0 1) := fun x hx => by
  simp only [segFam]; rw [heq i hx, ← add_smul, sub_add_cancel, one_smul]

theorem convex_comb_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : E} (ha : a ∈ ball (0 : E) 1) (hb : b ∈ ball (0 : E) 1) :
    (1 - t) • a + t • b ∈ ball (0 : E) 1 :=
  convex_ball (0 : E) 1 ha hb (by linarith [ht.2]) ht.1 (by ring)

theorem convex_comb_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : E} (ha : a ∈ closedBall (0 : E) 1)
    (hb : b ∈ closedBall (0 : E) 1) : (1 - t) • a + t • b ∈ closedBall (0 : E) 1 :=
  convex_closedBall (0 : E) 1 ha hb (by linarith [ht.2]) ht.1 (by ring)

theorem mem_ball_of_proper {m : ℕ} {f : (Fin m → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Cube m) ∧ MapsTo f (Cube m) (Cube d) ∧
      ∀ u ∈ Cube m, (f u ∈ sphere 0 1 ↔ u ∈ sphere 0 1))
    {x : Fin m → ℝ} (hx : x ∈ Cube m) (hxs : x ∉ sphere (0 : Fin m → ℝ) 1) :
    f x ∈ ball (0 : Fin d → ℝ) 1 := by
  have h1 := hf.2.1 hx
  have h2 : f x ∉ sphere (0 : Fin d → ℝ) 1 := fun h => hxs ((hf.2.2 x hx).1 h)
  rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at h1
  rw [mem_sphere_zero_iff_norm] at h2
  exact lt_of_le_of_ne h1 h2

/-- The straight line between two proper families with the same boundary values is proper at
every time. -/
theorem isProperFamily_segFam {F F' : CubeFamily r d n} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsProperFamily (segFam F F' t) := by
  intro i
  have hc : ContinuousOn (fun x => (1 - t) • F i x + t • F' i x) (Cube (n i)) :=
    ((hF i).1.const_smul (1 - t)).add ((hF' i).1.const_smul t)
  refine ⟨hc, fun x hx => convex_comb_mem_closedBall ht ((hF i).2.1 hx) ((hF' i).2.1 hx), fun x hx => ?_⟩
  by_cases hxs : x ∈ sphere (0 : Fin (n i) → ℝ) 1
  · simp only [hxs, iff_true]
    rw [segFam_eqOn heq t i hxs]; exact ((hF i).2.2 x hx).2 hxs
  · simp only [hxs, iff_false]
    intro hs
    have := convex_comb_mem_ball ht (mem_ball_of_proper (hF i) hx hxs)
      (mem_ball_of_proper (hF' i) hx hxs)
    rw [mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at hs
    exact (ne_of_lt this) (by simpa [segFam] using hs)

theorem continuousOn_tup_segFam {F F' : CubeFamily r d n} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') :
    ContinuousOn (fun p : ℝ × CubeSp n => tup (segFam F F' p.1) p.2) (Icc 0 1 ×ˢ CubeProd n) := by
  refine continuousOn_pi.2 fun i => ?_
  have hc : ContinuousOn (fun p : ℝ × CubeSp n => p.2 i) (Icc 0 1 ×ˢ CubeProd n) :=
    ((continuous_apply i).comp continuous_snd).continuousOn
  have hm : MapsTo (fun p : ℝ × CubeSp n => p.2 i) (Icc 0 1 ×ˢ CubeProd n) (Cube (n i)) :=
    fun p hp => mem_cube_of_mem_cubeProd hp.2 i
  simp only [tup, segFam]
  exact ((continuous_const.sub continuous_fst).continuousOn.smul ((hF i).1.comp hc hm)).add
    (continuous_fst.continuousOn.smul ((hF' i).1.comp hc hm))

/-- **`ExtOff` moves to a family with the same boundary values** (HEP along the straight
line). -/
theorem ExtOff.of_eqOn {F F' : CubeFamily r d n} (hF : IsProperFamily F)
    (hF' : IsProperFamily F') (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1)) (h : ExtOff F) :
    ExtOff F' := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  have hbd : MapsTo (tup F) (CubeProdBd n) (OffDiag r d (Cube d)) := fun x hx => by
    rw [← hGb hx]; exact hGm (sphere_subset_closedBall hx)
  have hK : IsHtpy (fun t => tup (segFam F F' t)) (CubeProdBd n) (OffDiag r d (Cube d)) :=
    ⟨(continuousOn_tup_segFam hF hF').mono (prod_mono subset_rfl sphere_subset_closedBall),
      fun t ht => tup_mapsTo_offDiag_of_eqOn hF (isProperFamily_segFam hF hF' heq ht)
        (fun i => segFam_eqOn heq t i) hbd⟩
  obtain ⟨H, hH, -, hHb⟩ := exists_hep_closedBall (E := CubeSp n) one_pos hGc hGm hK
    (fun x hx => by rw [segFam_zero]; exact (hGb hx).symm)
  refine ⟨H 1, hH.continuousOn_slice ⟨zero_le_one, le_rfl⟩, hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩,
    fun x hx => ?_⟩
  rw [hHb 1 ⟨zero_le_one, le_rfl⟩ x hx, segFam_one]

/-- A solution for a family is a solution for every family with the same boundary values. -/
theorem LDSol.of_eqOn {Reg : FamilyClass r d} {F F' : CubeFamily r d n}
    (heq : ∀ i, EqOn (F' i) (F i) (sphere 0 1)) (h : LDSol Reg F) : LDSol Reg F' := by
  obtain ⟨G, hG, hReg, hGb, hfree⟩ := h
  exact ⟨G, hG, hReg, fun i x hx => by rw [hGb i hx, heq i hx], hfree⟩

end TopComb.MW.L4

/-! ### Transport along homeomorphisms of cubes -/

namespace TopComb.MW.L4

variable {r d d' : ℕ} {n : Fin r → ℕ}

/-- A homeomorphism of cubes `[-1,1]^d ≅ [-1,1]^{d'}` preserving the boundary spheres, given by
mutually inverse ambient maps. -/
structure CubeIso (d d' : ℕ) where
  H : (Fin d → ℝ) → Fin d' → ℝ
  H' : (Fin d' → ℝ) → Fin d → ℝ
  cont : ContinuousOn H (Cube d)
  cont' : ContinuousOn H' (Cube d')
  maps : MapsTo H (Cube d) (Cube d')
  maps' : MapsTo H' (Cube d') (Cube d)
  left : LeftInvOn H' H (Cube d)
  right : LeftInvOn H H' (Cube d')
  bd : ∀ y ∈ Cube d, (H y ∈ sphere 0 1 ↔ y ∈ sphere 0 1)

namespace CubeIso

variable (e : CubeIso d d')

theorem bd' : ∀ y ∈ Cube d', (e.H' y ∈ sphere 0 1 ↔ y ∈ sphere 0 1) := fun y hy => by
  rw [← e.bd _ (e.maps' hy), e.right hy]

theorem injOn : InjOn e.H (Cube d) := e.left.injOn

theorem injOn' : InjOn e.H' (Cube d') := e.right.injOn

/-- The inverse homeomorphism. -/
def symm : CubeIso d' d where
  H := e.H'
  H' := e.H
  cont := e.cont'
  cont' := e.cont
  maps := e.maps'
  maps' := e.maps
  left := e.right
  right := e.left
  bd := e.bd'

/-- Transport of a family. -/
def map (F : CubeFamily r d n) : CubeFamily r d' n := fun i x => e.H (F i x)

theorem isProperFamily_map {F : CubeFamily r d n} (hF : IsProperFamily F) :
    IsProperFamily (e.map F) := fun i =>
  ⟨e.cont.comp (hF i).1 (hF i).2.1, fun x hx => e.maps ((hF i).2.1 hx), fun x hx => by
    simp only [map]; rw [e.bd _ ((hF i).2.1 hx)]; exact (hF i).2.2 x hx⟩

theorem rFoldFree_map {F : CubeFamily r d n} (hF : IsProperFamily F) (h : RFoldFree F) :
    RFoldFree (e.map F) := fun x hx => by
  obtain ⟨i, j, hij⟩ := h x hx
  exact ⟨i, j, fun e' => hij (e.injOn ((hF i).2.1 (mem_cube_of_mem_cubeProd hx i))
    ((hF j).2.1 (mem_cube_of_mem_cubeProd hx j)) e')⟩

theorem mapsTo_offDiag : MapsTo (fun y : Fin r → Fin d → ℝ => fun i => e.H (y i))
    (OffDiag r d (Cube d)) (OffDiag r d' (Cube d')) := fun y hy =>
  ⟨fun i => e.maps (hy.1 i), by
    obtain ⟨i, j, hij⟩ := hy.2
    exact ⟨i, j, fun h => hij (e.injOn (hy.1 i) (hy.1 j) h)⟩⟩

theorem extOff_map {F : CubeFamily r d n} (h : ExtOff F) :
    ExtOff (e.map F) := by
  obtain ⟨G, hGc, hGm, hGb⟩ := h
  refine ⟨fun x i => e.H (G x i), continuousOn_pi.2 fun i => e.cont.comp
    ((continuous_apply i).comp_continuousOn hGc) fun x hx => (hGm hx).1 i,
    fun x hx => e.mapsTo_offDiag (hGm hx), fun x hx => ?_⟩
  funext i
  simp only [map, tup]; rw [hGb hx]; rfl

theorem map_symm_map {F : CubeFamily r d n} (hF : IsProperFamily F) :
    ∀ i, ∀ x ∈ Cube (n i), e.symm.map (e.map F) i x = F i x := fun i _ hx =>
  e.left ((hF i).2.1 hx)

/-- A solution for the transported family gives a solution for the family (in `all`). -/
theorem ldSol_of_map {F : CubeFamily r d n} (hF : IsProperFamily F)
    (h : LDSol (FamilyClass.all r d') (e.map F)) : LDSol (FamilyClass.all r d) F := by
  obtain ⟨F', hF', -, hb, hfree⟩ := h
  refine ⟨e.symm.map F', e.symm.isProperFamily_map hF', trivial, fun i x hx => ?_,
    e.symm.rFoldFree_map hF' hfree⟩
  simp only [map, symm]
  rw [hb i hx]
  exact e.left ((hF i).2.1 (sphere_subset_closedBall hx))

/-- The same, keeping PL-ness when `H'` is PL. -/
theorem ldSol_pl_of_map {F : CubeFamily r d n} (hF : IsProperFamily F)
    (hH' : TauCeti.IsPiecewiseAffineOn e.H' (Cube d'))
    (h : LDSol (FamilyClass.pl r d') (e.map F)) : LDSol (FamilyClass.pl r d) F := by
  obtain ⟨F', hF', hpl, hb, hfree⟩ := h
  refine ⟨e.symm.map F', e.symm.isProperFamily_map hF', fun i => ?_, fun i x hx => ?_,
    e.symm.rFoldFree_map hF' hfree⟩
  · exact hH'.comp (hpl i) (hF' i).2.1
  · simp only [map, symm]
    rw [hb i hx]
    exact e.left ((hF i).2.1 (sphere_subset_closedBall hx))

end CubeIso

end TopComb.MW.L4
