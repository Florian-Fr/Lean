module

public import TopComb.MW.LML.GeneralPositionCap

@[expose] public section

/-!
# Simultaneous triangulation of the collar rim

A chart covers a small cylinder at each rim point. Compactness gives one
common cylinder height, and subdivision makes each top simplex affine in a
single chart covering the whole prism below it.
-/

noncomputable section

open Set Metric Geometry TauCeti Topology

namespace TopComb.MW.LML

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => Fin n → ℝ

/-- The prescribed horizontal charts need only control the normal coordinate
in a neighborhood of their own center. -/
theorem exists_uniform_rim_triangulation {S : Set E} (hS : IsCompactPolyhedron S)
    {a b : ℝ} (hab : a < b) {U : S → E → ℝ → Prop} {f : S → E → F}
    (hf : ∀ x, IsPiecewiseAffineOn (f x) S)
    (hlocal : ∀ x : S, ∃ δ > 0, ∀ y ∈ S, dist y x ≤ δ → ∀ t ∈ Icc a b, t-a ≤ δ → U x y t) :
    ∃ (h : ℝ) (L : SimplicialComplex ℝ E), a < h ∧ h < b ∧ Triangulates L S ∧
      ∀ s ∈ L.faces, ∃ (x : S) (A : E →ᴬ[ℝ] F),
        EqOn (f x) A (convexHull ℝ (s : Set E)) ∧
        ∀ y ∈ convexHull ℝ (s : Set E), ∀ t ∈ Icc a h, U x y t := by
  classical
  choose δ hδ hU using hlocal
  obtain ⟨T,hT⟩ := hS.isCompact.elim_finite_subcover (fun x : S => ball (x:E) (δ x))
    (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y,hy⟩,mem_ball_self (hδ _)⟩)
  obtain ⟨θ,hθ,hsmall⟩ : ∃ θ > (0:ℝ), ∀ x ∈ T, θ ≤ δ x := by
    by_cases hne : T.Nonempty
    · exact ⟨T.inf' hne δ, (Finset.lt_inf'_iff hne).2 (fun x _ => hδ x),
        fun x hx => Finset.inf'_le δ hx⟩
    · exact ⟨1,zero_lt_one,fun x hx => (hne ⟨x,hx⟩).elim⟩
  let h := a + min θ ((b-a)/2)
  have hlt : a < h := lt_add_of_pos_right a (lt_min hθ (half_pos (sub_pos.2 hab)))
  have hbt : h < b := by dsimp [h]; linarith [min_le_right θ ((b-a)/2)]
  obtain ⟨K,hK,hKS⟩ := hS
  let B (x : T) := closedBall (x.1:E) (δ x)
  have hB (x : T) : IsConvexPolyhedron (B x) := isConvexPolyhedron_closedBall_pi _ (hδ _).le
  obtain ⟨L,hLK,hL,hface,haff⟩ := exists_isSubdivision_adapted hK hB (fun x : T => hf x)
  have hLS : L.space = S := hLK.1.trans hKS
  refine ⟨h,L,hlt,hbt,⟨hL,hLS⟩,?_⟩
  intro s hs
  have hsS : convexHull ℝ (s : Set E) ⊆ S := hLS ▸ L.convexHull_subset_space hs
  obtain ⟨y,hy⟩ := nonempty_intrinsicInterior_of_mem_faces hs
  obtain ⟨x,hxT,hyx⟩ := mem_iUnion₂.1 (hT (hsS (intrinsicInterior_subset hy)))
  let i : T := ⟨x,hxT⟩
  have hcov := hface s hs i ⟨y,hy,ball_subset_closedBall hyx⟩
  obtain ⟨A,hA⟩ := haff s hs hsS i
  refine ⟨x,A,hA,fun z hz t ht => hU x z (hsS hz) (mem_closedBall.1 (hcov hz)) t
    ⟨ht.1,ht.2.trans hbt.le⟩ ?_⟩
  have := hsmall x hxT
  have hle : h ≤ a + θ := by dsimp [h]; linarith [min_le_left θ ((b-a)/2)]
  linarith [ht.2]

end TopComb.MW.LML
