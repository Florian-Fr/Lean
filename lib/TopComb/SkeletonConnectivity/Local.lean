module

public import TopComb.SkeletonConnectivity.Colors

/-! # Transport through a vertex figure -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P A B : Set E} {r d k m : ℕ} {U : Set (Set E)} {x : E} {c : Set E → Prop}

/-- The vertex inherits the color of a surviving face through it. -/
def Paint (P : Set E) (r : ℕ) (U : Set (Set E)) (c : Set E → Prop) (x : E) : Prop :=
  ∃ A ∈ layer P r \ U, x ∈ A ∧ c A

/-- The induction statement for a fixed face rank and polytope dimension. -/
def AllJoined (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d k : ℕ) : Prop :=
  ∀ P : Set E, IsPolytope P → faceRank P = d+1 →
    ∀ U ⊆ layer P (k+1), U.ncard < bound d k → Joined P (k+1) U

variable [FiniteDimensional ℝ E]

theorem local_color (hP : IsPolytope P) (hd : faceRank P = d+2)
    (hu : U ⊆ layer P (k+2)) (hc : Coherent P (k+2) U c)
    (ih : AllJoined E d k) (hx : x ∈ P.extremePoints ℝ)
    (hs : (incident U x).ncard < bound d k)
    (ha : A ∈ layer P (k+2) \ U) (hxa : x ∈ A) :
    Paint P (k+2) U c x ↔ c A := by
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hx
  let f := fun B => B ∩ Q
  let T := f '' incident U x
  have hm {B} (hb : B ∈ layer P (k+2)) (hxB : x ∈ B) : f B ∈ layer Q (k+1) :=
    ⟨hQ.isFace_inter hb.1, Nat.succ.inj ((hQ.faceRank_inter hP hb.1 hxB).trans hb.2)⟩
  have ht : T ⊆ layer Q (k+1) := by
    rintro _ ⟨B, ⟨hb, hxB⟩, rfl⟩
    exact hm (hu hb) hxB
  have he {B F} (hb : B ∈ layer P (k+2)) (hxB : x ∈ B)
      (hf : F ∈ layer P (k+2)) (hxF : x ∈ F) (e : f B = f F) : B = F := by
    apply eq_of_rank hP hb.1 hf.1 _ (hf.2.trans hb.2.symm).le
    exact hQ.subset_of_inter_subset hP hb.1 hxB hf.1 hxF (e.subset.trans inter_subset_left)
  have hf {B} (hb : B ∈ layer P (k+2) \ U) (hxB : x ∈ B) : f B ∈ layer Q (k+1) \ T := by
    refine ⟨hm hb.1 hxB, ?_⟩
    rintro ⟨F, ⟨hF, hxF⟩, e⟩
    exact hb.2 (he (hu hF) hxF hb.1 hxB e ▸ hF)
  let g := fun J => ∃ B ∈ layer P (k+2) \ U, x ∈ B ∧ f B = J ∧ c B
  have step {J L} (hl : L ∈ layer Q (k+1) \ T)
      (hjl : Together Q (k+1) J L) : g J → g L := by
    rintro ⟨B, hb, hxB, rfl, hbc⟩
    obtain ⟨R, hr, hBR, hLR⟩ := hjl
    obtain ⟨H, hH, hxH, rfl⟩ := hQ.exists_isFace hP hr.1
    obtain ⟨F, hF, hxF, rfl⟩ := hQ.exists_isFace hP hl.1.1
    have hF' : F ∈ layer P (k+2) \ U :=
      ⟨⟨hF, by rw [← hQ.faceRank_inter hP hF hxF, hl.1.2]⟩,
        fun he => hl.2 ⟨F, ⟨he, hxF⟩, rfl⟩⟩
    refine ⟨F, hF', hxF, rfl, (hc B hb _ hF' ?_).mp hbc⟩
    exact ⟨H, ⟨hH, by rw [← hQ.faceRank_inter hP hH hxH, hr.2]⟩,
      hQ.subset_of_inter_subset hP hb.1.1 hxB hH hxH (hBR.trans inter_subset_left),
      hQ.subset_of_inter_subset hP hF hxF hH hxH (hLR.trans inter_subset_left)⟩
  have hg : Coherent Q (k+1) T g := by
    rintro J hj L hl ⟨R, hr, hJ, hL⟩
    exact ⟨step hl ⟨R, hr, hJ, hL⟩, step hj ⟨R, hr, hL, hJ⟩⟩
  have ht' : T.ncard < bound d k :=
    lt_of_le_of_lt (ncard_image_le ((layer_fin hP _).subset ((incident_sub U x).trans hu))) hs
  have hd' : faceRank Q = d+1 := Nat.succ.inj ((hQ.faceRank_add_one hP).trans hd)
  refine ⟨?_, fun h => ⟨A, ha, hxa, h⟩⟩
  rintro ⟨B, hb, hxB, hbc⟩
  have hj := ih Q (hQ.isPolytope hP) hd' T ht ht' g hg
  obtain ⟨F, hF, hxF, e, hfc⟩ := (hj _ (hf hb hxB) _ (hf ha hxa)).mp ⟨B, hb, hxB, rfl, hbc⟩
  exact he hF.1 hxF ha.1 hxa e ▸ hfc

/-- A connected set of vertices where the local induction applies. -/
theorem constant_paint (hP : IsPolytope P) (hd : faceRank P = d+2)
    (hu : U ⊆ layer P (k+2)) (hc : Coherent P (k+2) U c)
    (ih : AllJoined E d k) {T : Set (P.extremePoints ℝ)}
    (ht : ((graph P).induce T).Preconnected)
    (hs : ∀ v ∈ T, (incident U (v : E)).ncard < bound d k)
    (hb : ∀ v ∈ T, ∀ w ∈ T, (graph P).Adj v w → Bridge P (k+2) U v w)
    {v w : P.extremePoints ℝ} (hv : v ∈ T) (hw : w ∈ T) :
    Paint P (k+2) U c v ↔ Paint P (k+2) U c w := by
  refine constant_of_preconnected ht (fun v => Paint P (k+2) U c v) ?_ hv hw
  intro a ha b hbt hadj
  obtain ⟨A, hA, B, hB, haA, hbB, he⟩ := hb a ha b hbt hadj
  rw [local_color hP hd hu hc ih a.2 (hs a ha) hA haA,
    local_color hP hd hu hc ih b.2 (hs b hbt) hB hbB]
  exact hc A hA B hB he

end TopComb.SkeletonConnectivity
