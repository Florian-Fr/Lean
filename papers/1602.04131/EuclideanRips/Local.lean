module

public import EuclideanRips.Shadow
public import EuclideanRips.Apex
public import EuclideanRips.Tetrahedra

/-!
# Local properties of shadows

Section 4 of arXiv:1602.04131. For a finite set `X` in a real inner product space of dimension at
most `3` and a point `v`, every point of `S(X^v) ∩ S(X − v)` is joined by a path inside this set
to a point of `S(X_v)`, so the inclusion `S(X_v) ↪ S(X^v) ∩ S(X − v)` is surjective on path
components (Proposition 4.1, `proposition_4_1`; Remark 4.2, `remark_4_2`, is the planar case). If
`X_v = ∅`, then `S(X^v) ∩ S(X − v) = ∅` in every real normed space (Remark 4.3, `remark_4_3`).

The formal proof follows the printed one: Proposition 3.6 gives a triangle and a segment that meet
at a point `y` of `conv 𝒜 ∩ conv ℬ`, and the segment from `y` to an apex of the five vertices
(Proposition 3.2) stays in `S(X^v) ∩ S(X − v)`. In each case of the printed analysis the apex
itself lies in `X_v`, so it serves as the endpoint (`exists_joinedIn_linkPts`).
-/

@[expose] public section

noncomputable section

open Set

namespace EuclideanRips

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex hull of a face of a Rips complex at scale `1` lies in the open unit ball about
each of its points. -/
theorem convexHull_subset_ball_of_mem_Rips {X s : Finset E} (hs : s ∈ Rips X 1) {w : E}
    (hw : w ∈ s) : convexHull ℝ (s : Set E) ⊆ Metric.ball w 1 :=
  convexHull_min (fun x hx => Metric.mem_ball.2 (((mem_Rips_iff one_pos).1 hs).2.2 x hx w hw))
    (convex_ball w 1)

omit [NormedSpace ℝ E] in
/-- Adding a point adjacent to all points of a face gives a face. -/
theorem insert_mem_Rips {X s : Finset E} [DecidableEq E] (hs : s ∈ Rips X 1) {Z : E}
    (hZ : Z ∈ X) (hZs : ∀ x ∈ s, dist Z x < 1) : insert Z s ∈ Rips X 1 := by
  rw [mem_Rips_iff one_pos] at hs ⊢
  refine ⟨Finset.insert_nonempty _ _, Finset.insert_subset hZ hs.2.1, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
  · rw [h1, h2, dist_self]
    exact one_pos
  · rw [h1]
    exact hZs b h2
  · rw [h2, dist_comm]
    exact hZs a h1
  · exact hs.2.2 a h1 b h2

variable [DecidableEq E]

/-- The inclusion `S(X_v) ⊆ S(X^v) ∩ S(X − v)` of Proposition 4.1. -/
theorem shadow_linkPts_subset (X : Finset E) (v : E) :
    shadow (linkPts X v) 1 ⊆ shadow (starPts X v) 1 ∩ shadow (X.erase v) 1 := by
  rw [← starPts_inter_erase]
  exact shadow_inter_subset _ _ _

omit [NormedSpace ℝ E] in
/-- A face of `R(X^v)` without `v` is a face of `R(X_v)`. -/
theorem mem_Rips_linkPts_of_starPts {X s : Finset E} {v : E} (hs : s ∈ Rips (starPts X v) 1)
    (hv : v ∉ s) : s ∈ Rips (linkPts X v) 1 := by
  refine ⟨hs.1, fun x hx => ?_, hs.2.2⟩
  have := mem_starPts.1 (hs.2.1 hx)
  exact mem_linkPts.2 ⟨fun h => hv (h ▸ hx), this⟩

omit [NormedSpace ℝ E] in
/-- A face of `R(X − v)` in the open unit ball about `v` is a face of `R(X_v)`. -/
theorem mem_Rips_linkPts_of_erase {X s : Finset E} {v : E} (hs : s ∈ Rips (X.erase v) 1)
    (hnear : ∀ w ∈ s, dist w v < 1) : s ∈ Rips (linkPts X v) 1 := by
  refine ⟨hs.1, fun x hx => ?_, hs.2.2⟩
  have := Finset.mem_erase.1 (hs.2.1 hx)
  exact mem_linkPts.2 ⟨this.1, this.2, hnear x hx⟩

/-- Remark 4.3 of arXiv:1602.04131: if `X_v = ∅`, then `S(X^v) ∩ S(X − v) = ∅`, in every real
normed space. -/
theorem remark_4_3 {X : Finset E} {v : E} (h : linkPts X v = ∅) :
    shadow (starPts X v) 1 ∩ shadow (X.erase v) 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨hxA, hxB⟩ => ?_
  obtain ⟨𝒜, h𝒜, hx𝒜⟩ := mem_shadow.1 hxA
  obtain ⟨ℬ, hℬ, hxℬ⟩ := mem_shadow.1 hxB
  have hv : v ∈ 𝒜 := by
    by_contra hv
    have := mem_Rips_linkPts_of_starPts h𝒜 hv
    rw [h] at this
    obtain ⟨a, ha⟩ := this.1
    simpa using this.2.1 ha
  have h𝒜v : 𝒜 = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun y hy => ?_⟩
    by_contra hyv
    have hy := mem_starPts.1 (h𝒜.2.1 hy)
    have : y ∈ linkPts X v := mem_linkPts.2 ⟨hyv, hy⟩
    simp [h] at this
  rw [h𝒜v, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx𝒜
  subst hx𝒜
  obtain ⟨w, hw⟩ := hℬ.1
  have hwv : dist x w < 1 := convexHull_subset_ball_of_mem_Rips hℬ hw hxℬ
  have hw' := Finset.mem_erase.1 (hℬ.2.1 hw)
  have : w ∈ linkPts X x := mem_linkPts.2 ⟨hw'.1, hw'.2, by rwa [dist_comm]⟩
  simp [h] at this

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- The last step of the proof of Proposition 4.1 of arXiv:1602.04131: a point `y` in
`conv 𝒜₀ ∩ conv ℬ₀`, for faces `𝒜₀` of `R(X^v)` and `ℬ₀` of `R(X − v)` with an apex in
`𝒜₀ ∪ ℬ₀`, is joined inside `S(X^v) ∩ S(X − v)` to a point of `S(X_v)`: to `y` itself, or to the
apex along a segment. -/
theorem exists_joinedIn_linkPts {X 𝒜₀ ℬ₀ : Finset E} {v y : E}
    (h𝒜 : 𝒜₀ ∈ Rips (starPts X v) 1) (hℬ : ℬ₀ ∈ Rips (X.erase v) 1)
    (hy𝒜 : y ∈ convexHull ℝ (𝒜₀ : Set E)) (hyℬ : y ∈ convexHull ℝ (ℬ₀ : Set E))
    (hapex : ∃ Z, IsApex ((𝒜₀ : Set E) ∪ ℬ₀) Z) :
    ∃ z ∈ shadow (linkPts X v) 1,
      JoinedIn (shadow (starPts X v) 1 ∩ shadow (X.erase v) 1) y z := by
  set I := shadow (starPts X v) 1 ∩ shadow (X.erase v) 1
  have hyI : y ∈ I := ⟨convexHull_subset_shadow h𝒜 hy𝒜, convexHull_subset_shadow hℬ hyℬ⟩
  by_cases hv : v ∉ 𝒜₀
  · exact ⟨y, convexHull_subset_shadow (mem_Rips_linkPts_of_starPts h𝒜 hv) hy𝒜,
      JoinedIn.refl hyI⟩
  rw [not_not] at hv
  by_cases hfar : ∀ w ∈ ℬ₀, dist w v < 1
  · exact ⟨y, convexHull_subset_shadow (mem_Rips_linkPts_of_erase hℬ hfar) hyℬ,
      JoinedIn.refl hyI⟩
  simp only [not_forall, not_lt] at hfar
  obtain ⟨w, hw, hwv⟩ := hfar
  obtain ⟨Z, hZ, hZW⟩ := hapex
  have hZX : Z ∈ X := by
    rcases hZ with hZ | hZ
    · exact (mem_starPts.1 (h𝒜.2.1 hZ)).1
    · exact (Finset.mem_erase.1 (hℬ.2.1 hZ)).2
  have hZv : dist Z v < 1 := hZW v (Or.inl hv)
  have hZne : Z ≠ v := by
    rintro rfl
    have := hZW w (Or.inr hw)
    rw [dist_comm] at this
    linarith
  have h𝒜' : insert Z 𝒜₀ ∈ Rips (starPts X v) 1 :=
    insert_mem_Rips h𝒜 (mem_starPts.2 ⟨hZX, hZv⟩) fun x hx => hZW x (Or.inl hx)
  have hℬ' : insert Z ℬ₀ ∈ Rips (X.erase v) 1 :=
    insert_mem_Rips hℬ (Finset.mem_erase.2 ⟨hZne, hZX⟩) fun x hx => hZW x (Or.inr hx)
  have hseg : segment ℝ y Z ⊆ I := by
    refine subset_inter ?_ ?_
    · refine (Convex.segment_subset (convex_convexHull ℝ _) ?_ ?_).trans
        (convexHull_subset_shadow h𝒜')
      · exact convexHull_mono (by simp) hy𝒜
      · exact subset_convexHull ℝ _ (by simp)
    · refine (Convex.segment_subset (convex_convexHull ℝ _) ?_ ?_).trans
        (convexHull_subset_shadow hℬ')
      · exact convexHull_mono (by simp) hyℬ
      · exact subset_convexHull ℝ _ (by simp)
  refine ⟨Z, mem_shadow_of_mem (mem_linkPts.2 ⟨hZne, hZX, hZv⟩), ?_⟩
  exact (((convex_segment y Z).isPathConnected ⟨y, left_mem_segment ℝ y Z⟩).joinedIn y
    (left_mem_segment ℝ y Z) Z (right_mem_segment ℝ y Z)).mono hseg

/-- Proposition 4.1 of arXiv:1602.04131: for a finite set `X` in a real inner product space of
dimension at most `3` (in particular in `ℝ³`) and a point `v`, the inclusion
`S(X_v) ↪ S(X^v) ∩ S(X − v)` is `0`-connected: every point of `S(X^v) ∩ S(X − v)` is joined by a
path in `S(X^v) ∩ S(X − v)` to a point of `S(X_v)`. -/
theorem proposition_4_1 [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 3) (X : Finset E)
    (v : E) :
    ∀ x ∈ shadow (starPts X v) 1 ∩ shadow (X.erase v) 1, ∃ y ∈ shadow (linkPts X v) 1,
      JoinedIn (shadow (starPts X v) 1 ∩ shadow (X.erase v) 1) x y := by
  rintro x ⟨hxA, hxB⟩
  set I := shadow (starPts X v) 1 ∩ shadow (X.erase v) 1
  obtain ⟨𝒜, h𝒜, hx𝒜⟩ := mem_shadow.1 hxA
  obtain ⟨ℬ, hℬ, hxℬ⟩ := mem_shadow.1 hxB
  by_cases hv : v ∉ 𝒜
  · exact ⟨x, convexHull_subset_shadow (mem_Rips_linkPts_of_starPts h𝒜 hv) hx𝒜,
      JoinedIn.refl ⟨hxA, hxB⟩⟩
  rw [not_not] at hv
  by_cases hfar : ∀ w ∈ ℬ, dist w v < 1
  · exact ⟨x, convexHull_subset_shadow (mem_Rips_linkPts_of_erase hℬ hfar) hxℬ,
      JoinedIn.refl ⟨hxA, hxB⟩⟩
  simp only [not_forall, not_lt] at hfar
  obtain ⟨w, hw, hwv⟩ := hfar
  -- neither hull contains the other
  have hball : convexHull ℝ (𝒜 : Set E) ⊆ Metric.ball v 1 :=
    convexHull_subset_ball_of_mem_Rips h𝒜 hv
  have hn1 : ¬ convexHull ℝ (ℬ : Set E) ⊆ convexHull ℝ (𝒜 : Set E) := fun h => by
    have := hball (h (subset_convexHull ℝ _ hw))
    rw [Metric.mem_ball] at this
    linarith
  have hn2 : ¬ convexHull ℝ (𝒜 : Set E) ⊆ convexHull ℝ (ℬ : Set E) := fun h => by
    have := convexHull_subset_ball_of_mem_Rips hℬ hw (h (subset_convexHull ℝ _ hv))
    rw [Metric.mem_ball, dist_comm] at this
    linarith
  -- the segment from `x` to a point `y` in `conv 𝒜₀ ∩ conv ℬ₀`, then `exists_joinedIn_linkPts`
  have step : ∀ 𝒜₀ ⊆ 𝒜, ∀ ℬ₀ ⊆ ℬ, 𝒜₀.Nonempty → ℬ₀.Nonempty → ∀ y,
      y ∈ convexHull ℝ (𝒜₀ : Set E) → y ∈ convexHull ℝ (ℬ₀ : Set E) →
      (∃ Z, IsApex ((𝒜₀ : Set E) ∪ ℬ₀) Z) → ∃ z ∈ shadow (linkPts X v) 1, JoinedIn I x z := by
    intro 𝒜₀ h𝒜₀ ℬ₀ hℬ₀ h𝒜ne hℬne y hy𝒜 hyℬ hapex
    obtain ⟨z, hz, hyz⟩ := exists_joinedIn_linkPts (mem_Rips_of_subset h𝒜 h𝒜₀ h𝒜ne)
      (mem_Rips_of_subset hℬ hℬ₀ hℬne) hy𝒜 hyℬ hapex
    have hy𝒜' : y ∈ convexHull ℝ (𝒜 : Set E) := convexHull_mono (by exact_mod_cast h𝒜₀) hy𝒜
    have hyℬ' : y ∈ convexHull ℝ (ℬ : Set E) := convexHull_mono (by exact_mod_cast hℬ₀) hyℬ
    have hseg : segment ℝ x y ⊆ I := by
      refine subset_inter ?_ ?_
      · exact (Convex.segment_subset (convex_convexHull ℝ _) hx𝒜 hy𝒜').trans
          (convexHull_subset_shadow h𝒜)
      · exact (Convex.segment_subset (convex_convexHull ℝ _) hxℬ hyℬ').trans
          (convexHull_subset_shadow hℬ)
    refine ⟨z, hz, JoinedIn.trans ?_ hyz⟩
    exact (((convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩).joinedIn x
      (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)).mono hseg
  have hdist : ∀ {s : Finset E}, s ∈ Rips X 1 → ∀ a ∈ s, ∀ b ∈ s, dist a b < 1 :=
    fun hs => ((mem_Rips_iff one_pos).1 hs).2.2
  have h𝒜X : 𝒜 ∈ Rips X 1 :=
    Rips_mono (Finset.filter_subset _ _) 1 h𝒜
  have hℬX : ℬ ∈ Rips X 1 := Rips_mono (Finset.erase_subset _ _) 1 hℬ
  rcases convexHull_inter_cases hE (𝒜 := 𝒜) (ℬ := ℬ) ⟨x, hx𝒜, hxℬ⟩ with
    h | ⟨A, hA, B, hB, C, hC, P, hP, Q, hQ, y, hyABC, hyPQ⟩ |
      ⟨P, hP, Q, hQ, A, hA, B, hB, C, hC, y, hyPQ, hyABC⟩
  · exact (h.elim hn2 hn1).elim
  · obtain ⟨Z, hZ⟩ := proposition_3_2 (hdist h𝒜X A hA B hB) (hdist h𝒜X B hB C hC)
      (hdist h𝒜X C hC A hA) (hdist hℬX P hP Q hQ) ⟨y, hyPQ, hyABC⟩
    refine step {A, B, C} (by simp [Finset.insert_subset_iff, hA, hB, hC]) {P, Q}
      (by simp [Finset.insert_subset_iff, hP, hQ]) (by simp) (by simp) y (by simpa using hyABC)
      (by simpa using hyPQ) ⟨Z, ?_⟩
    convert hZ using 1
    ext
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_union, mem_insert_iff,
      mem_singleton_iff]
    tauto
  · obtain ⟨Z, hZ⟩ := proposition_3_2 (hdist hℬX A hA B hB) (hdist hℬX B hB C hC)
      (hdist hℬX C hC A hA) (hdist h𝒜X P hP Q hQ) ⟨y, hyPQ, hyABC⟩
    refine step {P, Q} (by simp [Finset.insert_subset_iff, hP, hQ]) {A, B, C}
      (by simp [Finset.insert_subset_iff, hA, hB, hC]) (by simp) (by simp) y (by simpa using hyPQ)
      (by simpa using hyABC) ⟨Z, ?_⟩
    convert hZ using 1
    ext
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_union, mem_insert_iff,
      mem_singleton_iff]
    tauto

/-- The map on path components induced by the inclusion `S(X_v) ⊆ S(X^v) ∩ S(X − v)`. -/
def linkInclusionZerothHomotopy (X : Finset E) (v : E) :
    ZerothHomotopy (shadow (linkPts X v) 1) →
      ZerothHomotopy ↥(shadow (starPts X v) 1 ∩ shadow (X.erase v) 1) :=
  Quotient.map (Set.inclusion (shadow_linkPts_subset X v))
    fun _ _ h => Joined.map h (continuous_inclusion (shadow_linkPts_subset X v))

/-- Proposition 4.1 of arXiv:1602.04131 in the form of the paper: the inclusion
`S(X_v) ↪ S(X^v) ∩ S(X − v)` is surjective on path components. -/
theorem proposition_4_1_zerothHomotopy [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 3)
    (X : Finset E) (v : E) : Function.Surjective (linkInclusionZerothHomotopy X v) := by
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, hxy⟩ := proposition_4_1 hE X v x hx
  refine ⟨Quotient.mk _ ⟨y, hy⟩, Quotient.sound ?_⟩
  exact (hxy.joined_subtype).symm

end Inner

/-- Remark 4.2 of arXiv:1602.04131: Proposition 4.1 for finite subsets of the plane. -/
theorem remark_4_2 (X : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    ∀ x ∈ shadow (starPts X v) 1 ∩ shadow (X.erase v) 1, ∃ y ∈ shadow (linkPts X v) 1,
      JoinedIn (shadow (starPts X v) 1 ∩ shadow (X.erase v) 1) x y :=
  proposition_4_1 (by simp) X v

end EuclideanRips
