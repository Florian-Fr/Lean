module

public import TopComb.BoundaryZigzag.Boundary
public import TopComb.BoundaryZigzag.Path

/-!
# The order of the boundary traversal

Starting with the last maximal point, prepend each meet and the preceding maximal
point. Prepend the bridge and then the lower zigzag in reverse order. This realizes
the poset in equation (8) of arXiv:2111.15058 as an alternating path.
-/

@[expose] public section

noncomputable section

namespace TopComb.BoundaryZigzag

namespace Interval

variable {I : Interval}

/-- The order of maximal points agrees with their horizontal order, as in
Remark 3.4(ii) of arXiv:2111.15058. -/
theorem upper_le_iff_x_le (a b : I.upper.Corner) :
    a ≤ b ↔ (OrderDual.ofDual a.val).val.1 ≤ (OrderDual.ofDual b.val).val.1 := by
  constructor
  · intro h
    exact Int.neg_le_neg_iff.mp (Grid.y_antitone (G := I.upper) h)
  · intro h
    show I.upper.x a.val ≤ I.upper.x b.val
    apply Int.neg_le_neg_iff.mpr
    by_contra! he'
    have e : OrderDual.ofDual a.val ≤ OrderDual.ofDual b.val := ⟨h, he'.le⟩
    exact he'.not_ge (a.minimal e).2

/-- The intervening point in the lower zigzag is the coordinatewise maximum,
equation (5) of arXiv:2111.15058. -/
theorem peak_sup (d : I.lower.Gap) :
    d.peak.val = d.left.val.val ⊔ d.right.val.val := by
  have hm := I.convex.out d.left.val.property d.peak.property
    (show d.left.val.val ⊔ d.right.val.val ∈ Set.Icc d.left.val.val d.peak.val from
      ⟨le_sup_left, sup_le d.left_le d.right_le⟩)
  exact le_antisymm (d.peak_le (p := ⟨_, hm⟩)
    (show d.left.val.val ≤ d.left.val.val ⊔ d.right.val.val from le_sup_left)
    (show d.right.val.val ≤ d.left.val.val ⊔ d.right.val.val from le_sup_right))
    (sup_le d.left_le d.right_le)

/-- The intervening point in the upper zigzag is the coordinatewise minimum,
equation (6) of arXiv:2111.15058. -/
theorem peak_inf (d : I.upper.Gap) :
    (OrderDual.ofDual d.peak).val =
      (OrderDual.ofDual d.left.val).val ⊓ (OrderDual.ofDual d.right.val).val := by
  let a := OrderDual.ofDual d.left.val
  let b := OrderDual.ofDual d.right.val
  let z := OrderDual.ofDual d.peak
  have hm : a.val ⊓ b.val ∈ I.carrier :=
    I.convex.out z.property a.property ⟨le_inf d.left_le d.right_le, inf_le_left⟩
  exact le_antisymm (le_inf d.left_le d.right_le) (d.peak_le
    (p := OrderDual.toDual (⟨_, hm⟩ : I.carrier))
    (show a.val ⊓ b.val ≤ a.val from inf_le_left)
    (show a.val ⊓ b.val ≤ b.val from inf_le_right))

end Interval

theorem Grid.Gap.left_injective
    {P : Type} [PartialOrder P] {G : Grid P} : Function.Injective (Grid.Gap.left (G := G)) := by
  intro d e h
  exact Grid.Gap.ext h (d.adjacent.unique_right (h.symm ▸ e.adjacent))

theorem Grid.Gap.right_injective
    {P : Type} [PartialOrder P] {G : Grid P} : Function.Injective (Grid.Gap.right (G := G)) := by
  intro d e h
  exact Grid.Gap.ext (d.adjacent.unique_left (h.symm ▸ e.adjacent)) h

variable {I : Interval}

namespace Vertex

/-- Upper part of the path starting at a specified maximal point. -/
def upperTail (a : I.upper.Corner) : Set (Vertex I) := {v | match v with
  | high b => a ≤ b
  | meet d => a ≤ d.left
  | _ => False}

/-- The upper part and the lower part through a specified minimal point. -/
def lowerHead (a : I.lower.Corner) : Set (Vertex I) := {v | match v with
  | low b => b ≤ a
  | join d => d.right ≤ a
  | _ => True}

theorem high_neighbors (a : I.upper.Corner) (p : Vertex I) (h : high a ≤ p ∨ p ≤ high a) :
    p = high a ∨ p = low I.lower.first ∨
      ∃ d : I.upper.Gap, p = meet d ∧ (a = d.left ∨ a = d.right) := by
  rcases h with h | h <;> cases h
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl, .inl rfl⟩)
  · exact .inr (.inr ⟨_, rfl, .inr rfl⟩)
  · exact .inr (.inl rfl)

theorem low_neighbors (a : I.lower.Corner) (p : Vertex I) (h : low a ≤ p ∨ p ≤ low a) :
    p = low a ∨ (a = I.lower.first ∧ p = high I.upper.first) ∨
      ∃ d : I.lower.Gap, p = join d ∧ (a = d.left ∨ a = d.right) := by
  rcases h with h | h <;> cases h
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl, .inl rfl⟩)
  · exact .inr (.inr ⟨_, rfl, .inr rfl⟩)
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inl rfl

theorem upperTail_step (d : I.upper.Gap) :
    upperTail d.left = insert (high d.left) (insert (meet d) (upperTail d.right)) := by
  ext v
  cases v <;> simp [upperTail]
  · exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm d.adjacent.ge_of_gt,
      fun h ↦ h.elim (fun e ↦ e.ge) (fun ht ↦ d.adjacent.le.trans ht)⟩
  · rw [← Grid.Gap.left_injective.eq_iff]
    exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm d.adjacent.ge_of_gt,
      fun h ↦ h.elim (fun e ↦ e.ge) (fun ht ↦ d.adjacent.le.trans ht)⟩

theorem lowerHead_step (d : I.lower.Gap) :
    lowerHead d.right = insert (low d.right) (insert (join d) (lowerHead d.left)) := by
  ext v
  cases v <;> simp [lowerHead]
  · exact ⟨fun h ↦ h.eq_or_lt.imp_right d.adjacent.le_of_lt,
      fun h ↦ h.elim (fun e ↦ e.le) (fun ht ↦ ht.trans d.adjacent.le)⟩
  · rw [← Grid.Gap.right_injective.eq_iff]
    exact ⟨fun h ↦ h.eq_or_lt.imp_right d.adjacent.le_of_lt,
      fun h ↦ h.elim (fun e ↦ e.le) (fun ht ↦ ht.trans d.adjacent.le)⟩

theorem upperTail_last (a : I.upper.Corner) (h : IsMax a) : upperTail a = {high a} := by
  ext v
  cases v <;> simp [upperTail]
  · exact ⟨fun h' ↦ h.eq_of_ge h', fun e ↦ e.ge⟩
  · rename_i d
    exact d.adjacent.lt.trans_le (le_of_not_gt fun h' ↦ h'.not_ge (h h'.le))

theorem lowerHead_first (I : Interval) :
    lowerHead I.lower.first = insert (low I.lower.first) (upperTail I.upper.first) := by
  ext v
  cases v <;> simp [upperTail, lowerHead]
  · exact ⟨fun h ↦ le_antisymm h (I.lower.first_le _), fun e ↦ e.le⟩
  · rename_i d
    exact (I.lower.first_le d.left).trans_lt d.adjacent.lt
  · exact I.upper.first_le _
  · exact I.upper.first_le _

theorem path_upper_step (d : I.upper.Gap) (h : Path (upperTail d.right) (high d.right)) :
    Path (upperTail d.left) (high d.left) := by
  have hn := d.adjacent.lt.not_ge
  have hp : Path (insert (meet d) (upperTail d.right)) (meet d) := by
    refine .cons h hn (.inl (Rel.highRight d)) ?_
    intro p hmem he
    rcases he with he | he <;> cases he
    · exact (hn hmem).elim
    · exact (hn hmem).elim
    · rfl
    · exact (hn hmem).elim
  rw [upperTail_step d]
  refine .cons hp ?_ (.inr (Rel.highLeft d)) ?_
  · simp [upperTail, hn]
  intro p hmem he
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact h
  rcases high_neighbors _ p he with rfl | rfl | ⟨e, rfl, h'⟩
  · exact (hn h).elim
  · exact False.elim h
  · change d.right ≤ e.left at h
    exact (hn (h.trans (h'.elim (fun t ↦ t.ge) fun t ↦ e.adjacent.le.trans t.ge))).elim

theorem path_lower_step (d : I.lower.Gap) (h : Path (lowerHead d.left) (low d.left)) :
    Path (lowerHead d.right) (low d.right) := by
  have hn := d.adjacent.lt.not_ge
  have hp : Path (insert (join d) (lowerHead d.left)) (join d) := by
    refine .cons h hn (.inr (Rel.lowLeft d)) ?_
    intro p hmem he
    rcases he with he | he <;> cases he
    · exact (hn hmem).elim
    · exact (hn hmem).elim
    · rfl
    · exact (hn hmem).elim
  rw [lowerHead_step d]
  refine .cons hp ?_ (.inl (Rel.lowRight d)) ?_
  · simp [lowerHead, hn]
  intro p hmem he
  rcases Set.mem_insert_iff.mp hmem with h | h
  · exact h
  rcases low_neighbors _ p he with rfl | ⟨he, _⟩ | ⟨e, rfl, h'⟩
  · exact (hn h).elim
  · exact (hn (he.le.trans (I.lower.first_le _))).elim
  · change e.right ≤ d.left at h
    exact (hn ((h'.elim (fun t ↦ t.le.trans e.adjacent.le) fun t ↦ t.le).trans h)).elim

theorem path_upper (a : I.upper.Corner) : Path (upperTail a) (high a) := by
  induction a using (wellFounded_gt (α := I.upper.Corner)).induction with
  | h a ih =>
    by_cases hm : IsMax a
    · rw [upperTail_last a hm]
      exact .single _
    obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedLT hm
    exact path_upper_step ⟨a, b, hb⟩ (ih b hb.lt)

theorem path_lower (a : I.lower.Corner) : Path (lowerHead a) (low a) := by
  induction a using (wellFounded_lt (α := I.lower.Corner)).induction with
  | h a ih =>
    by_cases hm : IsMin a
    · have e : a = I.lower.first := (hm.eq_of_le (I.lower.first_le a)).symm
      subst a
      rw [lowerHead_first]
      refine .cons (path_upper _) (fun h ↦ h) (.inl Rel.bridge) ?_
      intro p hp he
      rcases low_neighbors _ p he with rfl | ⟨_, rfl⟩ | ⟨d, rfl, _⟩
      · exact False.elim hp
      · rfl
      · exact False.elim hp
    obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedGT hm
    exact path_lower_step ⟨b, a, hb⟩ (ih b hb.lt)

/-- The boundary cap has the path shape of Definition 3.7 of arXiv:2111.15058. -/
theorem exists_path (I : Interval) : ∃ a : Vertex I, Path Set.univ a := by
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a : I.lower.Corner ↦ a)
  have he : lowerHead a = Set.univ := by
    ext v
    cases v <;> simp [lowerHead, ha]
  exact ⟨low a, he ▸ path_lower a⟩

end Vertex

end TopComb.BoundaryZigzag
