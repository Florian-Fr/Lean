module

public import TopComb.HW.FKTLemma5Balls
public import TopComb.HW.FKTWeberDisj
public import TopComb.Unknot.LinkBoundary

@[expose] public section

/-!
# Step B of Weber's theorem: the link balls `f(Λ_σ)` and the traces `C_σ` (W4)

In Weber's Lemma 5 ([We67, §6]) the link parts `f(Λ_σ)`, `f(Λ_τ)` of the faces `σ`, `τ` (their
intersections with the link sphere `S = Φ.link δ` of Weber's neighbourhood `N`) are PL balls of
dimensions `p - r - 1`, `q - r - 1`, and the link double set `Y = f(Λ_σ) ∩ f(Λ_τ)` lies in
collapsible traces `C_σ ⊆ f(Λ_σ)`, `C_τ ⊆ f(Λ_τ)` (Weber's "admissiblement
collapsible" is read as `C₂ ∩ ∂N = C_σ`, `C₁ ∩ ∂N = C_τ`).

* `face_eq_stdFace`, `isPLBallE_face`, `notMem_plBoundary_face`: a closed face with `n + 1`
  vertices is a PL `n`-ball; its points with all coordinates positive are not on its boundary.
* `exists_linkBall_weber`: in the situation of Lemma 5 (`f` affine on a subdivision `L₁` of `K`
  with Weber's invariant, faces `ρ ⊆ σ` of `K`, `γ ∈ L₁` top-dimensional in `ρ`), for all small
  `δ`, `f(Λ_σ)` is a PL `(#(σ ∖ ρ) - 1)`-ball whose boundary points lie in the images of the
  facets `σ ∖ {i}`, `i ∈ σ ∖ ρ`, and every compact polyhedron `Y ⊆ f(Λ_σ)` of dimension `≤ k`
  (`2k + 2 < #(σ ∖ ρ)`) missing these facets lies in a collapsible compact polyhedron
  `C ⊆ f(Λ_σ)` of dimension `≤ k + 1` missing them too (Lemma 3 in the ball `f(Λ_σ)`: the cone
  from a generic interior point through the chart `oppProj : Λ_σ ≅ face (σ ∖ ρ)`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Closed faces as PL balls -/

section Faces

theorem face_eq_stdFace (T : Finset (Fin (N + 1))) : face T = stdFace T := by
  classical
  rw [face_eq_convexHull, stdFace, Finset.coe_image]

/-- **A closed face with `n + 1` vertices is a PL `n`-ball.** -/
theorem isPLBallE_face {T : Finset (Fin (N + 1))} {n : ℕ} (hT : #T = n + 1) :
    IsPLBallE n (face T) := by
  classical
  rw [face_eq_stdFace]
  have hne : (stdFace T).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < #T)
    exact ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))⟩
  have := isPLBall_of_isCell (isCell_stdFace T) hne
  rwa [finrank_vectorSpan_stdFace hT] at this

/-- The coordinate embedding of `ℝ^{m+2}` onto the coordinates of a face `T` with `m + 2`
vertices. -/
def faceEmb {m : ℕ} (T : Finset (Fin (N + 1))) (hT : #T = m + 2) :
    (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  ∑ j : Fin (m + 2), (LinearMap.proj j).smulRight (Pi.single (T.orderEmbOfFin hT j) 1)

theorem faceEmb_apply {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) (y : Fin (m + 2) → ℝ) :
    faceEmb T hT y = ∑ j, y j • (Pi.single (T.orderEmbOfFin hT j) 1 : Fin (N + 1) → ℝ) := by
  simp [faceEmb]

theorem faceEmb_apply_emb {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2)
    (y : Fin (m + 2) → ℝ) (j : Fin (m + 2)) : faceEmb T hT y (T.orderEmbOfFin hT j) = y j := by
  rw [faceEmb_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [(T.orderEmbOfFin hT).injective.ne hj']
  · simp

theorem faceEmb_injective {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) :
    Function.Injective (faceEmb T hT) := fun y y' h => funext fun j => by
  rw [← faceEmb_apply_emb hT y j, ← faceEmb_apply_emb hT y' j, h]

theorem faceEmb_image {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) :
    faceEmb T hT '' stdFace (Finset.univ : Finset (Fin (m + 2))) = face T := by
  classical
  rw [stdFace, ← LinearMap.coe_toAffineMap, AffineMap.image_convexHull, face_eq_convexHull,
    Finset.coe_image, ← Set.image_comp]
  congr 1
  ext x
  simp only [Finset.coe_univ, Set.image_univ, Set.mem_range, Function.comp_apply,
    LinearMap.coe_toAffineMap, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨T.orderEmbOfFin hT j, Finset.orderEmbOfFin_mem T hT j, ?_⟩
    rw [faceEmb_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · simp
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ∈ Set.range (T.orderEmbOfFin hT) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := hi'
    refine ⟨j, ?_⟩
    rw [faceEmb_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · simp

/-- **Interior points of a closed face**: a point of `face T` (`#T ≥ 2`) whose coordinates in `T`
are all positive is not on the boundary of the ball `face T`. -/
theorem notMem_plBoundary_face {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face T) (hpos : ∀ i ∈ T, 0 < x i) :
    x ∉ plBoundary (m + 1) (face T) := by
  classical
  set L := faceEmb T hT with hL
  have hcp : IsCompactPolyhedron (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isCell_stdFace _).isCompactPolyhedron
  have hpl : TauCeti.IsPLOn L (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isPiecewiseAffineOn_affineMap L.toAffineMap _).isPLOn
  let e := PLEquiv.ofInjOn' hcp hpl (faceEmb_injective hT).injOn (faceEmb_image hT)
  obtain ⟨y, hy, rfl⟩ := (faceEmb_image hT).ge hx
  have hey : (e.toHomeomorph ⟨y, hy⟩ : Fin (N + 1) → ℝ) = L y := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [← hey, e.image_plBoundary (isPLBall_stdFace_univ m), mem_plBoundary_stdFace_iff hy]
  rintro ⟨j, hj⟩
  have := hpos _ (Finset.orderEmbOfFin_mem T hT j)
  rw [faceEmb_apply_emb] at this
  exact this.ne' hj

/-- A point of a PL ball off its boundary is a PL interior point. -/
theorem isPLInteriorPoint_of_notMem_plBoundary {s k : ℕ} {V : Set (Fin s → ℝ)}
    (hV : IsPLBallE k V) {x : Fin s → ℝ} (hx : x ∉ plBoundary k V) :
    IsPLInteriorPoint k V x :=
  ⟨V, subset_rfl, hV, self_mem_nhdsWithin, hx⟩

end Faces

/-! ### Interior apexes of a closed face -/

section Apex

variable {T : Finset (Fin (N + 1))} {e₀ : Fin (N + 1)}

/-- The affine parametrization `w ↦ e₀ + ∑ⱼ wⱼ (eⱼ - e₀)` of the plane of `face T`, by the
coordinates `wⱼ`, `j ∈ T ∖ {e₀}`. -/
def faceApex (T : Finset (Fin (N + 1))) (e₀ : Fin (N + 1)) :
    (↥(T.erase e₀) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (∑ j : ↥(T.erase e₀), (LinearMap.proj j).smulRight
    ((Pi.single j.1 1 : Fin (N + 1) → ℝ) - Pi.single e₀ 1)).toAffineMap +
    AffineMap.const ℝ (↥(T.erase e₀) → ℝ) (Pi.single e₀ 1 : Fin (N + 1) → ℝ)

theorem faceApex_apply (w : ↥(T.erase e₀) → ℝ) (i : Fin (N + 1)) :
    faceApex T e₀ w i = ∑ j, w j * (Pi.single j.1 (1 : ℝ) : Fin (N + 1) → ℝ) i -
      (∑ j, w j) * (Pi.single e₀ (1 : ℝ) : Fin (N + 1) → ℝ) i +
        (Pi.single e₀ (1 : ℝ) : Fin (N + 1) → ℝ) i := by
  simp [faceApex, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem faceApex_apply_mem (w : ↥(T.erase e₀) → ℝ) (j : ↥(T.erase e₀)) :
    faceApex T e₀ w j.1 = w j := by
  have hj : j.1 ≠ e₀ := (Finset.mem_erase.1 j.2).1
  rw [faceApex_apply, Finset.sum_eq_single j]
  · simp [hj]
  · intro j' _ hj'
    have : j'.1 ≠ j.1 := fun h => hj' (Subtype.ext h)
    simp [this]
  · simp

theorem faceApex_apply_base (w : ↥(T.erase e₀) → ℝ) :
    faceApex T e₀ w e₀ = 1 - ∑ j, w j := by
  rw [faceApex_apply, Finset.sum_eq_zero fun j _ => by
    simp [(Finset.mem_erase.1 j.2).1]]
  simp only [Pi.single_eq_same]
  ring

theorem faceApex_apply_out (he₀ : e₀ ∈ T) (w : ↥(T.erase e₀) → ℝ) {i : Fin (N + 1)}
    (hi : i ∉ T) : faceApex T e₀ w i = 0 := by
  rw [faceApex_apply]
  have hie : i ≠ e₀ := fun h => hi (h ▸ he₀)
  rw [Finset.sum_eq_zero fun j _ => by
    have : j.1 ≠ i := fun h => hi (h ▸ (Finset.mem_erase.1 j.2).2)
    simp [this.symm]]
  simp [hie]

theorem faceApex_injective : Function.Injective (faceApex T e₀) := fun w w' h =>
  funext fun j => by rw [← faceApex_apply_mem w j, ← faceApex_apply_mem w' j, h]

/-- The open set of apex coordinates of points of the open face. -/
def faceApexSet (T : Finset (Fin (N + 1))) (e₀ : Fin (N + 1)) : Set (↥(T.erase e₀) → ℝ) :=
  {w | (∀ j, 0 < w j) ∧ ∑ j, w j < 1}

theorem isOpen_faceApexSet : IsOpen (faceApexSet T e₀) := by
  have h1 : IsOpen {w : ↥(T.erase e₀) → ℝ | ∀ j, 0 < w j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have h2 : Continuous fun w : ↥(T.erase e₀) → ℝ => ∑ j, w j := by fun_prop
  exact h1.inter (isOpen_lt h2 continuous_const)

theorem faceApexSet_nonempty (he₀ : e₀ ∈ T) : (faceApexSet T e₀).Nonempty := by
  refine ⟨fun _ => ((#T : ℝ))⁻¹, fun _ => inv_pos.2 (by
    have : 0 < #T := Finset.card_pos.2 ⟨e₀, he₀⟩
    exact_mod_cast this), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem he₀,
    nsmul_eq_mul]
  have hT : 0 < #T := Finset.card_pos.2 ⟨e₀, he₀⟩
  have hT' : ((#T - 1 : ℕ) : ℝ) = (#T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hT', ← div_eq_mul_inv, div_lt_one (by exact_mod_cast hT)]
  linarith

/-- The apexes of the open set lie in the open face. -/
theorem faceApex_mem (he₀ : e₀ ∈ T) {w : ↥(T.erase e₀) → ℝ} (hw : w ∈ faceApexSet T e₀) :
    faceApex T e₀ w ∈ face T ∧ ∀ i ∈ T, 0 < faceApex T e₀ w i := by
  have hpos : ∀ i ∈ T, 0 < faceApex T e₀ w i := by
    intro i hi
    by_cases hie : i = e₀
    · subst hie; rw [faceApex_apply_base]; linarith [hw.2]
    · rw [faceApex_apply_mem w ⟨i, Finset.mem_erase.2 ⟨hie, hi⟩⟩]; exact hw.1 _
  refine ⟨mem_face_of (fun i => ?_) (fun i hi => faceApex_apply_out he₀ w hi) ?_, hpos⟩
  · by_cases hi : i ∈ T
    · exact (hpos i hi).le
    · rw [faceApex_apply_out he₀ w hi]
  · rw [← Finset.add_sum_erase T _ he₀, faceApex_apply_base,
      ← Finset.sum_coe_sort (T.erase e₀)]
    simp only [faceApex_apply_mem]
    ring

end Apex

/-! ### The link ball `f(Λ_σ)` in Weber's situation -/

section Weber

/-- **The link ball and its traces** ([We67, §6], Lemma 5; Lemma 3 in the ball `f(Λ_σ)`). Let
`f` be affine on a subdivision `L₁` of `K` with Weber's invariant, `ρ ⊆ σ` faces of `K` with
`#(σ ∖ ρ) = m' + 2`, and `γ ∈ L₁` a simplex in `face ρ` with `#γ = #ρ`. For a frame `Φ` of `f(γ)`
and `0 < λ < 1`, for all small `δ`, with `Λ_σ = face σ ∩ f⁻¹ (Φ.link δ)`:
* `f(Λ_σ)` is a PL `(m' + 1)`-ball;
* its boundary points lie in the images of the facets `σ ∖ {i}`, `i ∈ σ ∖ ρ`;
* every compact polyhedron `Y ⊆ f(Λ_σ)` of dimension `≤ k` (`0 ≤ k`, `2k + 2 ≤ m' + 1`) missing
  these facets lies in a collapsible compact polyhedron `C ⊆ f(Λ_σ)` of dimension `≤ k + 1` that
  misses them too (Weber's `C_σ` for the link double set `Y`). -/
theorem exists_linkBall_weber {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    (hf : WInv K f) {σ ρ : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hρK : ρ ∈ K.faces)
    (hρσ : ρ ⊆ σ) {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {m' : ℕ} (hm' : #(σ \ ρ) = m' + 2) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      IsPLBallE (m' + 1) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}) ∧
      (∀ y ∈ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}, (∀ i ∈ σ \ ρ, y ∉ f '' face (σ.erase i)) →
        y ∉ plBoundary (m' + 1) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ})) ∧
      ∀ {k : ℤ} {Y : Set (Fin d → ℝ)}, IsCompactPolyhedron Y → DimLE Y k → 0 ≤ k →
        2 * k + 2 ≤ m' + 1 → Y ⊆ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} →
        (∀ i ∈ σ \ ρ, Disjoint Y (f '' face (σ.erase i))) →
        ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
          DimLE C (k + 1) ∧ Y ⊆ C ∧ C ⊆ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∧
          ∀ i ∈ σ \ ρ, Disjoint C (f '' face (σ.erase i)) := by
  classical
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hinjσ : InjOn f (face σ) := hf.2.1 σ hσK
  have hσL : face σ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hσK
  have hspan := face_subset_affineSpan (L₁.indep hγ) hγne hγρ hcard
  have hγσ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face σ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρσ⟩
  obtain ⟨δ₀, hδ₀, hfar⟩ := exists_tube_far hL₁.finite hfL hσL (isCompact_face σ).isClosed hγ Φ
    (fun x hx y hy h => hinjσ hx (hγσ hy) h) hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  have hfar := hfar δ hδ hδδ₀
  have hfpl : TauCeti.IsPiecewiseAffineOn f (face σ) :=
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hσK)
  set Λ : Set (Fin (N + 1) → ℝ) := {x | x ∈ face σ ∧ f x ∈ Φ.link δ} with hΛ_def
  have hΛσ : Λ ⊆ face σ := fun x hx => hx.1
  have hfaceσ : IsCompactPolyhedron (face σ) := by
    rw [← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _
  have hΛp : IsCompactPolyhedron Λ :=
    hfaceσ.inter_preimage hfpl.isPLOn (Φ.isCompactPolyhedron_link hδ)
  have hΛpos : ∀ z ∈ Λ, 0 < ∑ i ∈ σ \ ρ, z i := fun z hz =>
    sum_sdiff_pos_of_link hL₁ hfL hσK hρK hρσ hγ hspan Φ hδ hfar hz.1 hz.2
  have hΛinj : InjOn (oppProj σ ρ) Λ :=
    injOn_oppProj_link hL₁ hfL hσK hρK hρσ hinjσ hγ hγρ hspan Φ hδ hfar
  have hΛsurj : face (σ \ ρ) ⊆ oppProj σ ρ '' Λ :=
    subset_image_oppProj_link hL₁ hfL hσK hρσ hinjσ hfpl.continuousOn hγ hγρ Φ hlam0
      hlam1.le hδ hfar
  have hΛim : oppProj σ ρ '' Λ = face (σ \ ρ) := Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact oppProj_mem_face hz.1 (hΛpos z hz)) hΛsurj
  -- the PL interpolation `κ` of `oppProj` on `Λ`, with the faces `Λ ∩ σ ∖ {i}`
  have hYi : ∀ i : ↥(σ \ ρ), IsCompactPolyhedron (Λ ∩ face (σ.erase i.1)) := fun i =>
    hΛp.inter (by rw [← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _)
  obtain ⟨κ, hκpl, hκinj, hκim, hκY⟩ := exists_pwProj_interp hΛp (J := Unit)
    (P := fun _ => Λ) (fun _ => hΛp) (fun _ => subset_rfl) (fun y hy => mem_iUnion.2 ⟨(), hy⟩)
    (fun _ => oppNum σ ρ) (fun _ => oppDen σ ρ)
    (fun _ y hy => by rw [oppDen_apply]; exact hΛpos y hy)
    (fun _ y _ => oppProj_eq_projMap y) hΛinj (ι := ↥(σ \ ρ))
    (Y := fun i => Λ ∩ face (σ.erase i.1)) hYi (fun _ => inter_subset_left)
  rw [hΛim] at hκim
  -- its PL inverse `g` on `face (σ ∖ ρ)`
  have hκPL : TauCeti.IsPLOn κ Λ := hκpl.isPLOn
  let Φκ := PLEquiv.ofInjOn' hΛp hκPL hκinj (rfl : κ '' Λ = κ '' Λ)
  obtain ⟨-, g, -, hg, -, hge⟩ := Φκ.exists_maps
  have hgΛ' : ∀ a ∈ κ '' Λ, g a ∈ Λ ∧ κ (g a) = a := fun a ha => by
    have h1 := hge ⟨a, ha⟩
    refine ⟨h1 ▸ (Φκ.toHomeomorph.symm ⟨a, ha⟩).2, ?_⟩
    rw [h1]
    have h2 := PLEquiv.ofInjOn'_apply hΛp hκPL hκinj rfl (Φκ.toHomeomorph.symm ⟨a, ha⟩)
    rw [← h2]
    simp [Φκ]
  have hgPA : TauCeti.IsPiecewiseAffineOn g (κ '' Λ) :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hΛp.isCompact.image_of_continuousOn hκPL.continuousOn)
  rw [hκim] at hgΛ' hgPA
  have hgκ : ∀ z ∈ Λ, g (κ z) = z := fun z hz => by
    have ha : κ z ∈ face (σ \ ρ) := hκim ▸ mem_image_of_mem κ hz
    exact hκinj (hgΛ' _ ha).1 hz (hgΛ' _ ha).2
  -- the chart `h = f ∘ g` of `f(Λ_σ)` on `face (σ ∖ ρ)`
  set M := face (σ \ ρ) with hM_def
  have hMp : IsCompactPolyhedron M := by
    rw [hM_def, ← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _
  set h : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun q => f (g q) with hh_def
  have hhpl : TauCeti.IsPiecewiseAffineOn h M :=
    hfpl.comp hgPA fun q hq => (hgΛ' q hq).1.1
  have hhinj : InjOn h M := fun q hq q' hq' hqq => by
    have := hinjσ (hgΛ' q hq).1.1 (hgΛ' q' hq').1.1 hqq
    rw [← (hgΛ' q hq).2, ← (hgΛ' q' hq').2, this]
  have hhM : h '' M = f '' Λ := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨g q, (hgΛ' q hq).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨κ z, hκim ▸ mem_image_of_mem κ hz, by simp only [hh_def, hgκ z hz]⟩
  -- the facets correspond
  have hcorr : ∀ q ∈ M, ∀ i ∈ σ \ ρ, h q ∈ f '' face (σ.erase i) → q i = 0 := by
    rintro q hq i hi ⟨z, hz, hzq⟩
    have hgq := hgΛ' q hq
    have hz' : g q = z := hinjσ hgq.1.1 (face_erase_subset σ i hz) hzq.symm
    have hmem : q ∈ κ '' (Λ ∩ face (σ.erase i)) := ⟨g q, ⟨hgq.1, hz' ▸ hz⟩, hgq.2⟩
    rw [hκY ⟨i, hi⟩] at hmem
    obtain ⟨z', ⟨-, hz'i⟩, rfl⟩ := hmem
    exact oppProj_apply_eq_zero (zero_of_mem_face hz'i (Finset.notMem_erase i σ))
  have hball : IsPLBallE (m' + 1) M := isPLBallE_face (by rw [hm'])
  let e := PLEquiv.ofInjOn' hMp hhpl.isPLOn hhinj hhM
  have he : ∀ q : M, (e.toHomeomorph q : Fin d → ℝ) = h q := fun q =>
    PLEquiv.ofInjOn'_apply _ _ _ _ _
  have hbd : ∀ y ∈ f '' Λ, (∀ i ∈ σ \ ρ, y ∉ f '' face (σ.erase i)) →
      y ∉ plBoundary (m' + 1) (f '' Λ) := by
    intro y hy hyi hyb
    rw [← hhM] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [← he ⟨q, hq⟩, e.image_plBoundary hball] at hyb
    refine notMem_plBoundary_face hm' hq (fun i hi => ?_) hyb
    rcases (hq.1.1 i).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      obtain ⟨z, hz, hzq⟩ := hΛsurj hq
      have hzi : z i = 0 := by
        have h1 : oppProj σ ρ z i = 0 := by rw [hzq]; exact h0.symm
        simp only [oppProj, Pi.smul_apply, smul_eq_mul, hi, ↓reduceIte] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (inv_ne_zero (hΛpos z hz).ne')
        · exact h2
      have hzf : z ∈ face (σ.erase i) := mem_face_erase_of hz.1 hzi
      have hmem : q ∈ oppProj σ ρ '' (Λ ∩ face (σ.erase i)) := ⟨z, ⟨hz, hzf⟩, hzq⟩
      rw [← hκY ⟨i, hi⟩] at hmem
      obtain ⟨z'', hz'', rfl⟩ := hmem
      exact hyi i hi ⟨z'', hz''.2, by simp only [hh_def, hgκ z'' hz''.1]⟩
  refine ⟨hball.of_plEquiv e, hbd, fun {k Y} hYp hYk hk0 hk hYΛ hYd => ?_⟩
  -- the generic cone through the chart
  obtain ⟨e₀, he₀⟩ : (σ \ ρ).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w₀, hw₀⟩ := faceApexSet_nonempty (T := σ \ ρ) he₀
  set q₀ := faceApex (σ \ ρ) e₀ w₀ with hq₀
  have hq₀M := (faceApex_mem he₀ hw₀).1
  have hq₀pos := (faceApex_mem he₀ hw₀).2
  set X := Y ∪ {h q₀} with hX_def
  have hXp : IsCompactPolyhedron X := hYp.union (by
    have := isCompactPolyhedron_convexHull_finset ({h q₀} : Finset (Fin d → ℝ))
    rwa [Finset.coe_singleton, convexHull_singleton] at this)
  have hXk : DimLE X k := hYk.union (dimLE_of_subset (P := AffineSubspace.mk' (h q₀) ⊥)
    (by rintro _ rfl; exact AffineSubspace.self_mem_mk' _ _)
    (by rw [AffineSubspace.direction_mk', finrank_bot]; exact_mod_cast hk0))
  have hXM : X ⊆ h '' M := union_subset (hhM ▸ hYΛ) (by
    rintro _ rfl; exact mem_image_of_mem h hq₀M)
  have hV : finrank ℝ (↥((σ \ ρ).erase e₀) → ℝ) = m' + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem he₀, hm']
    rfl
  have hcvx : Convex ℝ M := by rw [hM_def, ← convexHull_vtx]; exact convex_convexHull ℝ _
  obtain ⟨C, hcol, hCp, hCk, hXC, hCM, hCB⟩ := exists_trace_of_chart hMp hhpl hhinj
    (faceApex (σ \ ρ) e₀) faceApex_injective isOpen_faceApexSet ⟨w₀, hw₀⟩
    (MB := {q | ∃ i ∈ σ \ ρ, q i = 0}) (Bd := ⋃ i ∈ σ \ ρ, f '' face (σ.erase i))
    (fun w hw x hx t ht => hcvx hx (faceApex_mem he₀ hw).1 ht.1 (by linarith [ht.2]) (by ring))
    (fun w hw x hx t ht => by
      rintro ⟨i, hi, hzero⟩
      have hai := (faceApex_mem he₀ hw).2 i hi
      have hxi : 0 ≤ x i := hx.1.1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
      nlinarith [ht.1, ht.2])
    (fun q hq hqB => by
      obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 hqB
      exact ⟨i, hi, hcorr q hq i hi hqi⟩)
    hXp ⟨_, Or.inr rfl⟩ hXk (by rw [hV]; exact hk) hXM
  refine ⟨C, hcol, hCp, hCk, subset_union_left.trans hXC, hhM ▸ hCM, fun i hi => ?_⟩
  rw [Set.disjoint_left]
  intro y hyC hyi
  rcases hCB ⟨hyC, mem_iUnion₂.2 ⟨i, hi, hyi⟩⟩ with hyY | rfl
  · exact Set.disjoint_left.1 (hYd i hi) hyY hyi
  · exact (hq₀pos i hi).ne' (hcorr q₀ hq₀M i hi hyi)

/-- **A point of the link ball off the facets** (the trace `C_σ` of Lemma 5 for `k = 0`, where
the link double set is empty). In the situation of `exists_linkBall_weber`, for all small `δ`,
`f(Λ_σ)` has a point outside the images of the facets `σ ∖ {i}`, `i ∈ σ ∖ ρ` (the preimage under
`oppProj` of a point of the open face `σ ∖ ρ`). -/
theorem exists_linkBall_point {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    (hf : WInv K f) {σ ρ : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hρσ : ρ ⊆ σ)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hσρ : (σ \ ρ).Nonempty) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ y ∈ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}, ∀ i ∈ σ \ ρ, y ∉ f '' face (σ.erase i) := by
  classical
  have hinjσ : InjOn f (face σ) := hf.2.1 σ hσK
  have hσL : face σ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hσK
  have hγσ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face σ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρσ⟩
  obtain ⟨δ₀, hδ₀, hfar⟩ := exists_tube_far hL₁.finite hfL hσL (isCompact_face σ).isClosed hγ Φ
    (fun x hx y hy h => hinjσ hx (hγσ hy) h) hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  have hfpl : TauCeti.IsPiecewiseAffineOn f (face σ) :=
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hσK)
  have hΛsurj := subset_image_oppProj_link hL₁ hfL hσK hρσ hinjσ hfpl.continuousOn hγ hγρ Φ
    hlam0 hlam1.le hδ (hfar δ hδ hδδ₀)
  obtain ⟨e₀, he₀⟩ := hσρ
  obtain ⟨w₀, hw₀⟩ := faceApexSet_nonempty (T := σ \ ρ) he₀
  obtain ⟨z, hz, hzq⟩ := hΛsurj (faceApex_mem he₀ hw₀).1
  refine ⟨f z, ⟨z, hz, rfl⟩, fun i hi ⟨x, hx, hxz⟩ => ?_⟩
  have hxz' : x = z := hinjσ (face_erase_subset σ i hx) hz.1 hxz
  subst hxz'
  have h0 := oppProj_apply_eq_zero (τ := σ) (γ := ρ)
    (zero_of_mem_face hx (Finset.notMem_erase i σ))
  rw [hzq] at h0
  exact ((faceApex_mem he₀ hw₀).2 i hi).ne' h0

end Weber

end TopComb.HW
