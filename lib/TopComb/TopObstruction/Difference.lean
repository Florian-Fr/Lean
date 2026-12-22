module

public import TopComb.TopObstruction.Layer
public import TopComb.TopObstruction.Horn

@[expose] public section

/-!
# Changes of a boundary class on the facets of a simplex

For the obstruction argument of Theorem 6.3 of arXiv:1502.02975, the alternating relation
on the codimension-two skeleton also computes the effect of modifying a map on a single
facet. Cone the boundary to a vertex of that facet, then change the map on the facet
opposite the cone point. Exactly two terms of the relation can change. One records the
change of the boundary class and the other is the class of the two fillings glued along
their common boundary. Summing over the facets gives the difference formula.
-/

noncomputable section

open Convexity Finset

namespace TopComb.TopObstruction.Layer

variable {m k : ℕ} {Y A : Type} [TopologicalSpace Y]

theorem closed_support (s : Finset (Fin k)) :
    IsClosed {p : Layer m k | p.1.weights.support ⊆ s} := by
  have he : {p : Layer m k | p.1.weights.support ⊆ s} =
      ⋂ i ∈ (↑s : Set (Fin k))ᶜ, {p : Layer m k | p.1.weights i = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe]
    exact ⟨fun h i hi => by simpa using (mt (@h i) hi),
      fun h i hi => Classical.byContradiction fun h' => (Finsupp.mem_support_iff.mp hi) (h i h')⟩
  rw [he]
  exact isClosed_biInter fun i _ =>
    isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val)
      continuous_const

open Classical in
/-- Choose one of two maps independently on each maximal simplex. -/
def paint (f g : C(Layer m k, Y))
    (h : ∀ p : Layer m k, p.1.weights.support.card < m → g p = f p)
    (P : Finset (Fin k) → Prop) : C(Layer m k, Y) where
  toFun p := if P p.1.weights.support then g p else f p
  continuous_toFun := by
    let S := fun s : {s : Finset (Fin k) // s.card ≤ m} =>
      {p : Layer m k | p.1.weights.support ⊆ s.1}
    have hu : (Set.univ : Set (Layer m k)) = ⋃ s, S s :=
      (Set.eq_univ_of_forall (fun p => Set.mem_iUnion.mpr
        ⟨⟨p.1.weights.support, p.2⟩, Finset.Subset.refl _⟩)).symm
    rw [← continuousOn_univ, hu]
    refine (locallyFinite_of_finite S).continuousOn_iUnion (fun s => closed_support s.1)
      (fun s => ?_)
    have hc : Continuous ⇑(if P s.val then g else f) := by
      split <;> exact ContinuousMap.continuous _
    apply hc.continuousOn.congr
    intro p hp
    change p.1.weights.support ⊆ s.val at hp
    dsimp only
    by_cases he : p.1.weights.support = s.val
    · rw [he]
      split <;> rfl
    · have hl := (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hp, he⟩)).trans_le s.2
      split_ifs <;> simp [h p hl]

open Classical in
theorem paint_apply (f g : C(Layer m k, Y)) (h P) (p : Layer m k) :
    paint f g h P p = if P p.1.weights.support then g p else f p := rfl

/-- Collapse the cone point to the first vertex of its base. -/
def fold (m : ℕ) : C(Rim (m + 1), ObSimplex (m + 1)) :=
  ⟨fun p => p.1.map (0 : Fin (m + 1)).predAbove,
    (StdSimplex.continuous_map ℝ _).comp continuous_subtype_val⟩

theorem fold_facet (p : ObSimplex (m + 1)) : fold m (facet 0 p) = p := by
  change (p.map (0 : Fin (m + 2)).succAbove).map (0 : Fin (m + 1)).predAbove = p
  rw [← StdSimplex.map_comp, show (0 : Fin (m + 1)).predAbove ∘
      (0 : Fin (m + 2)).succAbove = id from funext (Fin.predAbove_succAbove 0),
    StdSimplex.map_id]

/-- The contribution of changing one filling. The two maps on the facet agree on its
boundary. On the other facets the old filling is pulled back along the collapse. -/
def Change (c : C(Rim (m + 1), Y) → A) (u v : C(ObSimplex (m + 1), Y)) (a : A) : Prop :=
  ∃ H : C(Rim (m + 1), Y), c H = a ∧
    (∀ p, H (facet 0 p) = v p) ∧
    ∀ p : Rim (m + 1), 0 ∈ p.val.weights.support → H p = u (fold m p)

/-- An arbitrary class is realized by changing the interior of a facet. -/
theorem exists_change [PathConnectedSpace Y] (c : C(Rim (m + 1), Y) → A)
    (hs : Function.Surjective c) (hh : ∀ f g, f.Homotopic g → c f = c g)
    (u : C(ObSimplex (m + 1), Y)) (a : A) :
    ∃ v, Change c u v a ∧
      ∀ p : ObSimplex (m + 1), p.weights.support.card ≤ m → v p = u p := by
  obtain ⟨f, rfl⟩ := hs a
  obtain ⟨H, hH, h⟩ := homotopic_agree_horn m f (u.comp (fold m))
  refine ⟨H.comp (facet 0), ⟨H, hh _ _ hH, fun _ => rfl, fun p hp => h p ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := (mem_rim_iff p.val).mp p.2
    exact ⟨i, fun h0 => (Finsupp.mem_support_iff.mp hp) (h0 ▸ hi), hi⟩
  · intro p hp
    obtain ⟨i, hi⟩ := (mem_rim_iff p).mp hp
    have hz : (facet 0 p).val.weights i.succ = 0 := by
      rw [← Finsupp.notMem_support_iff]
      change i.succ ∉ (p.map (0 : Fin (m + 2)).succAbove).weights.support
      simp [Fin.succAbove_zero, hi]
    rw [ContinuousMap.comp_apply, h _ ⟨_, Fin.succ_ne_zero i, hz⟩,
      ContinuousMap.comp_apply, fold_facet]

variable [AddCommGroup A]

/-- The relation on the codimension-two skeleton of a simplex. -/
def Relation (c : C(Rim k, Y) → A) : Prop :=
  ∀ F : C(Layer k (k + 2), Y),
    ∑ i : Fin (k + 2), (-1 : ℤ)^i.val • c (F.comp (push k i.succAbove)) = 0

private theorem relation_sub {c : C(Rim k, Y) → A} (hc : Relation c)
    (F G : C(Layer k (k + 2), Y)) (i : Fin (k + 1))
    (he : ∀ j : Fin (k + 1), j ≠ i →
      G.comp (push k j.succ.succAbove) = F.comp (push k j.succ.succAbove)) :
    c (G.comp (push k Fin.succ)) - c (F.comp (push k Fin.succ)) =
      (-1 : ℤ) ^ i.val • (c (G.comp (push k i.succ.succAbove)) -
        c (F.comp (push k i.succ.succAbove))) := by
  have aux (H : C(Layer k (k + 2), Y)) :
      c (H.comp (push k Fin.succ)) =
        ∑ j : Fin (k + 1), (-1 : ℤ)^j.val • c (H.comp (push k j.succ.succAbove)) := by
    have h := hc H
    rw [Fin.sum_univ_succ] at h
    simpa only [Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using h
  rw [aux, aux, ← sum_sub_distrib, sum_eq_single i]
  · rw [smul_sub]
  · intro j _ hj
    rw [he j hj, sub_self]
  · simp

/-- Send the cone vertex to the first vertex of facet `i`. -/
private def apex (i : Fin (m + 2)) : Fin (m + 3) → Fin (m + 2) :=
  Fin.cases (i.succAbove 0) id

private theorem apex_succ (i : Fin (m + 2)) (p : Rim (m + 1)) :
    push (m + 1) (apex i) (push (m + 1) Fin.succ p) = p := by
  apply Subtype.ext
  change (p.1.map Fin.succ).map (apex i) = p.1
  rw [← StdSimplex.map_comp, show apex i ∘ Fin.succ = id by funext j; simp [apex],
    StdSimplex.map_id]

private theorem apex_side (i : Fin (m + 2)) (p : Rim (m + 1)) :
    push (m + 1) (apex i) (push (m + 1) i.succ.succAbove p) = facet i (fold m p) := by
  apply Subtype.ext
  change (p.1.map i.succ.succAbove).map (apex i) =
    (p.1.map (0 : Fin (m + 1)).predAbove).map i.succAbove
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
  congr 1
  funext a
  cases a using Fin.cases with
  | zero => simp [apex]
  | succ a => simp [Fin.succ_succAbove_succ, apex]

private theorem facet_miss {k : ℕ} (i : Fin (k + 1)) (p : ObSimplex k) :
    i ∉ (facet i p).1.weights.support := by
  change i ∉ (p.map i.succAbove).weights.support
  rw [support_map]
  intro h
  obtain ⟨j, -, hj⟩ := mem_image.mp h
  exact Fin.succAbove_ne _ _ hj

/-- Changing one facet contributes the class of the change, with the incidence sign. -/
theorem change_one {c : C(Rim (m + 1), Y) → A} (hc : Relation c)
    (hz : ∀ u : C(ObSimplex (m + 1), Y), c (u.comp (fold m)) = 0)
    (f g : C(Rim (m + 1), Y)) (i : Fin (m + 2))
    (hl : ∀ p : Rim (m + 1), p.1.weights.support.card < m + 1 → g p = f p)
    (he : ∀ p : Rim (m + 1), ∀ j, j ≠ i → j ∉ p.1.weights.support → g p = f p)
    {a : A} (ha : Change c (f.comp (facet i)) (g.comp (facet i)) a) :
    c g - c f = (-1 : ℤ)^i.val • a := by
  classical
  let F := f.comp (push (m + 1) (apex i))
  let G := g.comp (push (m + 1) (apex i))
  have hfg : ∀ p : Layer (m + 1) (m + 3), p.1.weights.support.card < m + 1 → G p = F p :=
    fun p hp => hl _ (lt_of_le_of_lt (card_map p.1 (apex i)) hp)
  let B := paint F G hfg (fun s => 0 ∉ s)
  have hF : F.comp (push (m + 1) Fin.succ) = f := by
    ext p
    simp only [F, ContinuousMap.comp_apply, apex_succ]
  have hB : B.comp (push (m + 1) Fin.succ) = g := by
    ext p
    have hm : 0 ∉ (push (m + 1) Fin.succ p).1.weights.support := facet_miss 0 p.1
    simp only [B, ContinuousMap.comp_apply, paint_apply, ite_eq_left hm, G, apex_succ]
  have heq : ∀ j : Fin (m + 2), j ≠ i →
      B.comp (push (m + 1) j.succ.succAbove) = F.comp (push (m + 1) j.succ.succAbove) := by
    intro j hj
    ext p
    simp only [ContinuousMap.comp_apply, B, paint_apply]
    split
    · rename_i h
      let q := push (m + 1) j.succ.succAbove p
      have hmiss : j.succ ∉ q.1.weights.support := facet_miss j.succ p.val
      apply he _ _ hj
      change j ∉ (q.val.map (apex i)).weights.support
      rw [support_map]
      intro hmem
      obtain ⟨b, hb, hb'⟩ := mem_image.mp hmem
      cases b using Fin.cases with
      | zero => exact h hb
      | succ b =>
        have : b = j := by simpa [apex] using hb'
        exact hmiss (this ▸ hb)
    · rfl
  obtain ⟨H, hcH, hv, hu⟩ := ha
  have hs : F.comp (push (m + 1) i.succ.succAbove) = (f.comp (facet i)).comp (fold m) := by
    ext p
    simp only [F, ContinuousMap.comp_apply, apex_side]
  have ht : B.comp (push (m + 1) i.succ.succAbove) = H := by
    ext p
    simp only [B, ContinuousMap.comp_apply, paint_apply, F, G, apex_side]
    have hmm : 0 ∈ (push (m + 1) i.succ.succAbove p).1.weights.support ↔
        0 ∈ p.1.weights.support := by
      change 0 ∈ (p.1.map i.succ.succAbove).weights.support ↔ _
      rw [support_map]
      simp only [Finset.mem_image, Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)]
      simp
    by_cases hp : 0 ∈ p.1.weights.support
    · rw [ite_eq_right (not_not.mpr (hmm.mpr hp)), hu _ hp]
      rfl
    · rw [ite_eq_left (mt hmm.mp hp)]
      obtain ⟨b, rfl⟩ := exists_facet 0 p hp
      rw [hv, fold_facet]
      rfl
  have e := relation_sub hc F B i heq
  rwa [hF, hB, hs, ht, hcH, hz, sub_zero] at e

private theorem small_of_two_missing (p : Rim (m + 1)) {i j : Fin (m + 2)} (hne : i ≠ j)
    (hi : i ∉ p.val.weights.support) (hj : j ∉ p.val.weights.support) :
    p.val.weights.support.card < m + 1 := by
  have h := card_le_univ (insert i (insert j p.val.weights.support))
  rw [Fintype.card_fin, card_insert_of_notMem (by simp [hne, hi]), card_insert_of_notMem hj] at h
  omega

/-- **Difference formula** for the obstruction in Theorem 6.3 of arXiv:1502.02975.
If the maps agree on the codimension-two faces, the difference of their classes is
the alternating sum of the changes on the facets. -/
theorem difference {c : C(Rim (m + 1), Y) → A} (hc : Relation c)
    (hz : ∀ u : C(ObSimplex (m + 1), Y), c (u.comp (fold m)) = 0)
    (f g : C(Rim (m + 1), Y))
    (hl : ∀ p : Rim (m + 1), p.1.weights.support.card < m + 1 → g p = f p)
    (a : Fin (m + 2) → A)
    (ha : ∀ i, Change c (f.comp (facet i)) (g.comp (facet i)) (a i)) :
    c g - c f = ∑ i : Fin (m + 2), (-1 : ℤ)^i.val • a i := by
  classical
  let B (s : Finset (Fin (m + 2))) := paint f g hl (fun t => ∃ i ∈ s, i ∉ t)
  have hB (s : Finset (Fin (m + 2))) (p : Rim (m + 1)) (j : Fin (m + 2))
      (hj : j ∉ p.1.weights.support) : B s p = if j ∈ s then g p else f p := by
    simp only [B, paint_apply]
    by_cases hjs : j ∈ s
    · rw [ite_eq_left hjs, ite_eq_left (show ∃ i ∈ s, i ∉ p.val.weights.support from ⟨j, hjs, hj⟩)]
    rw [ite_eq_right hjs]
    split
    · rename_i h
      obtain ⟨i, his, hi⟩ := h
      exact hl p (small_of_two_missing p (fun e : i = j => hjs (e ▸ his)) hi hj)
    · rfl
  have htop : B univ = g := by
    ext p
    obtain ⟨j, hj⟩ := (mem_rim_iff p.val).mp p.2
    rw [hB _ p j (by simpa using hj), ite_eq_left (mem_univ _)]
  rw [← htop]
  suffices ∀ s, c (B s) - c f = ∑ i ∈ s, (-1 : ℤ)^i.val • a i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hb : B ∅ = f := ContinuousMap.ext fun p => by simp [B, paint_apply]
    rw [hb, sub_self, sum_empty]
  | @insert i s hi ih =>
    rw [sum_insert hi, ← ih, ← sub_add_sub_cancel (c (B (insert i s))) (c (B s)) (c f)]
    congr 1
    apply change_one hc hz
    · intro p hp
      simp [B, paint_apply, hl p hp]
    · intro p j hji hj
      rw [hB _ _ j hj, hB _ _ j hj]
      simp [hji]
    · have hs : (B s).comp (facet i) = f.comp (facet i) := by
        ext p
        rw [ContinuousMap.comp_apply, hB _ _ i (facet_miss i p), ite_eq_right hi]
        rfl
      have ht : (B (insert i s)).comp (facet i) = g.comp (facet i) := by
        ext p
        rw [ContinuousMap.comp_apply, hB _ _ i (facet_miss i p), ite_eq_left (mem_insert_self _ _)]
        rfl
      rw [hs, ht]
      exact ha i

end TopComb.TopObstruction.Layer
