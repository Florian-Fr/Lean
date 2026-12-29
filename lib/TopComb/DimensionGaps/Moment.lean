module

public import TopComb.DimensionGaps.Embedding
public import TopComb.Simplicial.Geometric

/-!
# Representing the face nerve on the moment curve

The convex hull of each face realizes the nerve. Two faces of size at most
`d + 1` use at most `2d + 2` points of the moment curve in dimension `2d + 1`,
so their hulls intersect in the hull of their common vertices.
-/

@[expose] public section
noncomputable section
namespace TopComb.Leray.DimensionGaps

open Finset Polytope TopComb.Simplicial

variable {V : Type*} [Finite V] {S : Set (Finset V)} {d : ℕ}

/-- The upper bound for the nerve representation in Theorem 1.1(a) of arXiv:0803.3520. -/
theorem hasRepresentation_faceNerve [Nonempty V]
    (hS : ∀ s ∈ S, #s ≤ d + 1) : HasRepresentation (faceNerve S) (2*d+1) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let t : V → ℝ := fun v => (e v : ℕ)
  let f : V → EuclideanSpace ℝ (Fin (2*d+1)) := fun v => momentPt _ (t v)
  have ht : Function.Injective t := fun v w h => e.injective (Fin.ext (by simpa [t] using h))
  have he : Function.Injective (momentPt (2*d+1)) := fun a b h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (2*d+1)) => v 0) h
  have hf : Function.Injective f := he.comp ht
  let C (s : Finset V) := convexHull ℝ (f '' (s : Set V))
  have hi (a b : Finset V) (ha : #a ≤ d+1) (hb : #b ≤ d+1) :
      C (a ∩ b) = C a ∩ C b := by
    let U : Finset ℝ := (a ∪ b).image t
    have hU : #U ≤ 2*d+1+1 :=
      card_image_le.trans ((card_union_le _ _).trans (by omega))
    have h := (affineIndependent_momentPt hU).range
    have hs : Set.range (fun u : U => momentPt (2*d+1) u.val) =
        (((a ∪ b).image f) : Set _) := by
      ext
      simp [U, f]
    rw [hs] at h
    have h' : AffineIndependent ℝ
        ((↑) : ↥((a ∪ b).image f) → EuclideanSpace ℝ (Fin (2*d+1))) := by convert h
    simpa [C, coe_image, coe_inter, Set.image_inter hf] using
      h'.convexHull_inter (image_subset_image (f := f) (subset_union_left (s₁ := a) (s₂ := b)))
        (image_subset_image subset_union_right)
  have small (M : Finset ↥S) (hM : M.Nonempty) (x)
      (hx : ∀ s ∈ M, x ∈ C s.val) :
      ∃ a : Finset V, #a ≤ d+1 ∧ x ∈ C a ∧ ∀ s ∈ M, a ⊆ s.val := by
    induction M using Finset.induction_on with
    | empty => simp at hM
    | @insert s M _ ih =>
      have hxs := hx s (mem_insert_self _ _)
      have hc := hS _ s.property
      rcases M.eq_empty_or_nonempty with rfl|hm
      · exact ⟨s.val, hc, hxs, by simp⟩
      obtain ⟨a, ha, hxa, hsub⟩ := ih hm (fun t ht => hx t (mem_insert_of_mem ht))
      refine ⟨s.val ∩ a, (card_le_card inter_subset_left).trans hc,
        by rw [hi _ _ hc ha]; exact ⟨hxs, hxa⟩, ?_⟩
      intro t h
      rcases mem_insert.mp h with rfl|h
      · exact inter_subset_left
      exact inter_subset_right.trans (hsub _ h)
  refine ⟨fun s => C s.val, fun _ => convex_convexHull _ _, ?_⟩
  ext M
  rw [faceNerve, mem_nerve, mem_nerve]
  constructor
  · rintro ⟨x, hx⟩
    rcases M.eq_empty_or_nonempty with rfl|hm
    · exact ⟨Classical.arbitrary V, by simp⟩
    obtain ⟨a, _, ha, hsub⟩ := small M hm x hx
    obtain ⟨i, h⟩ : a.Nonempty := by
      by_contra! hn
      simp [C, hn] at ha
    exact ⟨i, fun s hs => hsub s hs h⟩
  · rintro ⟨i, hi⟩
    exact ⟨f i, fun s hs => subset_convexHull ℝ _ (Set.mem_image_of_mem f (hi s hs))⟩

end TopComb.Leray.DimensionGaps
