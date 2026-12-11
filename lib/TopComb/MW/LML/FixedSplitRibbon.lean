module

public import TopComb.MW.LML.FixedSplitDisk

@[expose] public section

/-!
# A division of the two-disk ribbon into marked ball pairs

The two halves cover one fixed neighborhood. Each carries its assigned disk
properly and has the same boundary face, which misses both disks.
-/

noncomputable section
open Set Metric Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-component ribbon split into marked proper ball pairs. The disk
parametrization on each side is the given wide ribbon at that pole. -/
structure DividedRibbon (n q : ℕ) (r : ℝ) (B : Set E) (f : (Fin 1 → ℝ) × (Fin q → ℝ) → E) where
  half : Bool → Set E
  disk : Bool → Set E
  param : ∀ b, PLEquiv (Cube q) (disk b)
  cover : half false ∪ half true = B
  proper : ∀ b, IsProperBallPair n q (half b) (disk b)
  face_ball : IsPLBallE (n-1) (half false ∩ half true)
  face_boundary : ∀ b, half false ∩ half true ⊆ plBoundary n (half b)
  face_off : ∀ b, Disjoint (half false ∩ half true) (disk b)
  param_eq : ∀ b (y : Cube q), (param b |>.toHomeomorph y : E) = f (ZeroSphere.pole b,r • y.val)

/-- A nonconstant cut places its entire level face on the boundary of each closed half. -/
theorem cutFace_subset_boundary {n : ℕ} {B : Set (Fin n → ℝ)} (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) {t : ℝ}
    (hB : IsPLBallE n (B ∩ {z | t ≤ ℓ z})) (hv : ∃ v, 0 < ℓ v) :
    B ∩ {z | ℓ z = t} ⊆ plBoundary n (B ∩ {z | t ≤ ℓ z}) := by
  intro x hx
  have hxv : ℓ x = t := hx.2
  have hc := hB.isCompactPolyhedron'.isClosed
  rw [plBoundary_eq_frontier_of_finrank (by simp) hB hc,hc.frontier_eq]
  refine ⟨⟨hx.1,hxv.ge⟩,?_⟩
  intro hxi
  obtain ⟨v,hv⟩ := hv
  let g (s : ℝ) := x - s • v
  have hg : Continuous g := continuous_const.sub (continuous_id.smul continuous_const)
  have hopen : IsOpen (g ⁻¹' interior (B ∩ {z | t ≤ ℓ z})) := isOpen_interior.preimage hg
  have hzero : 0 ∈ g ⁻¹' interior (B ∩ {z | t ≤ ℓ z}) := by simpa [g] using hxi
  obtain ⟨δ,hδ,hin⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hzero)
  have hh : δ/2 ∈ ball (0:ℝ) δ := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have bad := (interior_subset (hin hh : g (δ/2) ∈ interior (B ∩ {z | t ≤ ℓ z}))).2
  change t ≤ ℓ (x - (δ/2) • v) at bad
  rw [map_sub,map_smul,hxv,smul_eq_mul] at bad
  linarith [mul_pos (half_pos hδ) hv]

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}
  {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- Both marked proper meridians and their gluing face in the very same split collar. -/
theorem CollaredTube.dividedRibbon_of_split (C : CollaredTube T) (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ)
    (a : Fin nr → ℝ) (h : SplitBallAt C.ballSet ℓ a D.M)
    (hend : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (h₀ : ℓ (D.u (ZeroSphere.pole false)) < ℓ a) (h₁ : ℓ a < ℓ (D.u (ZeroSphere.pole true))) :
    Nonempty (DividedRibbon nr D.q' C.radius C.ballSet C.wide) := by
  let η (b : Bool) := if b then ℓ else -ℓ
  let H (b : Bool) := C.ballSet ∩ {z | η b a ≤ η b z}
  let F := C.ballSet ∩ {z | ℓ z = ℓ a}
  let θ (b : Bool) : CubeBd 1 := ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
  have left : H false = C.ballSet ∩ {z | ℓ z ≤ ℓ a} := by ext z; simp [H,η]
  have right : H true = C.ballSet ∩ {z | ℓ a ≤ ℓ z} := rfl
  have face (b : Bool) : C.ballSet ∩ {z | η b z = η b a} = F := by cases b <;> simp [F,η]
  have hH (b : Bool) : IsPLBallE nr (H b) := by
    cases b
    · exact left ▸ h.left_ball
    · exact right ▸ h.right_ball
  have hF : H false ∩ H true = F := by
    rw [left,right]
    ext z
    exact ⟨fun ⟨⟨hz,hs⟩,_,hs'⟩ => ⟨hz,le_antisymm hs hs'⟩,fun ⟨hz,he⟩ =>
      ⟨⟨hz,he.le⟩,hz,he.ge⟩⟩
  have hdir (b : Bool) : ∃ v, 0 < η b v := by
    have hw : 0 < ℓ (D.u (θ true) - a) := by rw [map_sub,sub_pos]; exact h₁
    cases b
    · exact ⟨-(D.u (θ true)-a),by simpa [η] using hw⟩
    · exact ⟨_,hw⟩
  have hcenter (b : Bool) : η b a < η b (C.wide ((θ b).val,0)) := by
    rw [C.wide_zero hend (θ b)]
    cases b
    · exact neg_lt_neg h₀
    · exact h₁
  choose M e hM hstrict hparam using fun b => C.exists_proper_halfMeridian (θ b) (η b) (hH b)
    (face b ▸ h.face_off) (hcenter b)
  refine ⟨⟨H,M,e,?_,hM,hF ▸ h.face_ball,?_,?_,hparam⟩⟩
  · rw [left,right]
    exact Subset.antisymm (union_subset inter_subset_left inter_subset_left) (fun z hz =>
      (le_total (ℓ z) (ℓ a)).elim (fun s => Or.inl ⟨hz,s⟩) (fun s => Or.inr ⟨hz,s⟩))
  · intro b
    rw [hF,← face b]
    exact cutFace_subset_boundary (η b) (hH b) (hdir b)
  · intro b
    rw [hF,← face b]
    exact disjoint_left.2 fun {z} hz hm => (hstrict b z hm).ne' hz.2

/-- Every admissible zero-dimensional core has a collar divided into two proper
disks, with their complete given parametrizations and their common free face. -/
theorem exists_dividedRibbon_zero (D : SurgeryData d ni nr 0)
    (hA : IsPiecewiseAffineOn A (CubeBd 1 ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd 1 ×ˢ Icc 0 1))
    (hend : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (hm : MapsTo A (CubeBd 1 ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) (hd : 3 ≤ ni+nr-d) :
    ∃ (T : ExtendedTube D A) (C : CollaredTube T.toParametrizedTube),
      Nonempty (DividedRibbon nr D.q' C.radius C.ballSet C.wide) := by
  obtain ⟨T,C,ℓ,a,h₀,h₁,h⟩ := exists_splitCollaredTube_zero D hA hi hend hm hd
  exact ⟨T,C,C.dividedRibbon_of_split ℓ a h hend h₀ h₁⟩

end TopComb.MW.LinearFrame.LML
