module

public import TopComb.GraphBraid.PatternCubes
public import TopComb.GraphConfiguration.IntervalCircle

/-!
# Subdivision of the edges of a graph

If every edge of a set `S` of edges of a graph is divided at its midpoint, then the realization
does not change up to homeomorphism. If all edges are divided, the new graph has no loops. If one
edge is divided, the new graph has one more vertex of degree two; so vertices of degree two can be
added and removed.

## Main definitions

* `TopComb.Multigraph.subdivide`: the graph with the edges in `S` divided.
* `TopComb.Multigraph.subdivideHomeomorph`: **the realizations of a graph and of its subdivision
  are homeomorphic.**

## Main results

* `TopComb.Multigraph.hasNoLoops_subdivide_univ`: if all edges are divided, there are no loops.
* `TopComb.Multigraph.degree_subdivide_inl`, `TopComb.Multigraph.degree_subdivide_inr`: the old
  vertices keep their degrees, and the new vertices have degree two.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb.InverseBundle

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-- **The subdivision of a graph.** Every edge in `S` is divided at its midpoint into two edges. The
new edge `(e, false)` leads from the first end of `e` to the midpoint, and `(e, true)` leads from
the midpoint to the second end of `e`. -/
def subdivide (Γ : Multigraph V E) (S : Set E) :
    Multigraph (V ⊕ S) ((Sᶜ : Set E) ⊕ S × Bool) where
  ends
    | .inl e, b => .inl (Γ.ends e b)
    | .inr (e, false), false => .inl (Γ.ends e false)
    | .inr (e, false), true => .inr e
    | .inr (e, true), false => .inr e
    | .inr (e, true), true => .inl (Γ.ends e true)

variable {Γ : Multigraph V E} {S : Set E}

theorem hasNoLoops_subdivide_univ (Γ : Multigraph V E) : (Γ.subdivide univ).HasNoLoops := by
  rintro (⟨e, he⟩ | ⟨e, _ | _⟩)
  · exact absurd (mem_univ e) he
  · simp [subdivide]
  · simp [subdivide]

/-- A graph without loops has no loops after a subdivision. -/
theorem HasNoLoops.subdivide (hΓ : Γ.HasNoLoops) (S : Set E) : (Γ.subdivide S).HasNoLoops := by
  rintro (⟨e, he⟩ | ⟨e, _ | _⟩)
  · simpa [Multigraph.subdivide] using hΓ e
  · simp [Multigraph.subdivide]
  · simp [Multigraph.subdivide]

variable (Γ S) in
/-- The points of the subdivision as points of the graph. -/
def ofSubdivide : (Γ.subdivide S).Realization → Γ.Realization
  | .vertex (.inl v) => .vertex v
  | .vertex (.inr e) => Γ.char e (1 / 2)
  | .edge (.inl e) t => Γ.char e t
  | .edge (.inr (e, false)) t => Γ.char e (t / 2)
  | .edge (.inr (e, true)) t => Γ.char e ((1 + t) / 2)

theorem ofSubdivide_char_inl (e : (Sᶜ : Set E)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.ofSubdivide S ((Γ.subdivide S).char (.inl e) t) = Γ.char e t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, char_zero]; rfl
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [char_one, char_one]; rfl
  rw [char_of_mem ⟨h0, h1⟩]; rfl

theorem ofSubdivide_char_false (e : S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.ofSubdivide S ((Γ.subdivide S).char (.inr (e, false)) t) = Γ.char e (t / 2) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, zero_div, char_zero]; rfl
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [char_one]; rfl
  rw [char_of_mem ⟨h0, h1⟩]; rfl

theorem ofSubdivide_char_true (e : S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.ofSubdivide S ((Γ.subdivide S).char (.inr (e, true)) t) = Γ.char e ((1 + t) / 2) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, add_zero]; rfl
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [char_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, char_one]; rfl
  rw [char_of_mem ⟨h0, h1⟩]; rfl

theorem continuous_ofSubdivide : Continuous (Γ.ofSubdivide S) := by
  refine continuous_of_continuousOn (g := fun
    | .inl e, t => Γ.char e t
    | .inr (e, false), t => Γ.char e (t / 2)
    | .inr (e, true), t => Γ.char e ((1 + t) / 2)) ?_ ?_
  · rintro (e | ⟨e, _ | _⟩)
    · exact (continuous_char _).continuousOn
    · exact ((continuous_char _).comp (by fun_prop)).continuousOn
    · exact ((continuous_char _).comp (by fun_prop)).continuousOn
  · rintro (e | ⟨e, _ | _⟩) t ht
    exacts [ofSubdivide_char_inl e ht, ofSubdivide_char_false e ht, ofSubdivide_char_true e ht]

open scoped Classical in
variable (Γ S) in
/-- The point with parameter `t` of the edge `e` as a point of the subdivision. -/
def subdivideChar (e : E) (t : ℝ) : (Γ.subdivide S).Realization :=
  if h : e ∈ S then
    if t ≤ 1 / 2 then (Γ.subdivide S).char (.inr (⟨e, h⟩, false)) (2 * t)
      else (Γ.subdivide S).char (.inr (⟨e, h⟩, true)) (2 * t - 1)
  else (Γ.subdivide S).char (.inl ⟨e, h⟩) t

theorem continuous_subdivideChar (e : E) : Continuous (Γ.subdivideChar S e) := by
  unfold subdivideChar
  split_ifs with h
  · refine Continuous.if_le ((continuous_char _).comp (by fun_prop))
      ((continuous_char _).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    change t = 1 / 2 at ht
    subst ht
    rw [mul_one_div_cancel two_ne_zero, sub_self, char_one, char_zero]
    rfl
  · exact continuous_char _

theorem subdivideChar_zero (e : E) :
    Γ.subdivideChar S e 0 = .vertex (.inl (Γ.ends e false)) := by
  unfold subdivideChar
  split_ifs with h h'
  · rw [mul_zero, char_zero]; rfl
  · norm_num at h'
  · rw [char_zero]; rfl

theorem subdivideChar_one (e : E) :
    Γ.subdivideChar S e 1 = .vertex (.inl (Γ.ends e true)) := by
  unfold subdivideChar
  split_ifs with h h'
  · norm_num at h'
  · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, char_one]; rfl
  · rw [char_one]; rfl

variable (Γ S) in
/-- The points of the graph as points of the subdivision. -/
def toSubdivide : Γ.Realization → (Γ.subdivide S).Realization
  | .vertex v => .vertex (.inl v)
  | .edge e t => Γ.subdivideChar S e t

theorem toSubdivide_char (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.toSubdivide S (Γ.char e t) = Γ.subdivideChar S e t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, subdivideChar_zero]; rfl
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [char_one, subdivideChar_one]; rfl
  rw [char_of_mem ⟨h0, h1⟩]; rfl

theorem ofSubdivide_subdivideChar (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.ofSubdivide S (Γ.subdivideChar S e t) = Γ.char e t := by
  unfold subdivideChar
  split_ifs with h h'
  · rw [ofSubdivide_char_false _ ⟨by linarith [ht.1], by linarith⟩]
    congr 1; ring
  · rw [ofSubdivide_char_true _ ⟨by linarith, by linarith [ht.2]⟩]
    congr 1; ring
  · exact ofSubdivide_char_inl _ ht

variable (Γ S) in
/-- **The realization of a subdivision is homeomorphic to the realization of the graph.** -/
def subdivideHomeomorph : (Γ.subdivide S).Realization ≃ₜ Γ.Realization where
  toFun := Γ.ofSubdivide S
  invFun := Γ.toSubdivide S
  left_inv x := by
    have hI : ∀ t : Ioo (0 : ℝ) 1, (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => Ioo_subset_Icc_self t.2
    rcases x with (v | e) | ⟨e | ⟨e, _ | _⟩, t⟩
    · rfl
    · change Γ.toSubdivide S (Γ.char e (1 / 2)) = _
      rw [toSubdivide_char _ ⟨by norm_num, by norm_num⟩, subdivideChar, dite_eq_left e.2,
        ite_eq_left le_rfl, mul_one_div_cancel two_ne_zero, char_one]
      rfl
    · change Γ.toSubdivide S (Γ.char e t) = _
      rw [toSubdivide_char _ (hI t), subdivideChar, dite_eq_right e.2, edge_eq_char]
    · change Γ.toSubdivide S (Γ.char e (t / 2)) = _
      have h := t.2
      rw [toSubdivide_char _ ⟨by linarith [h.1], by linarith [h.2]⟩, subdivideChar,
        dite_eq_left e.2, ite_eq_left (by linarith [h.2]), mul_div_cancel₀ _ two_ne_zero,
        edge_eq_char]
    · change Γ.toSubdivide S (Γ.char e ((1 + t) / 2)) = _
      have h := t.2
      rw [toSubdivide_char _ ⟨by linarith [h.1], by linarith [h.2]⟩, subdivideChar,
        dite_eq_left e.2, ite_eq_right (by linarith [h.1]), mul_div_cancel₀ _ two_ne_zero,
        add_sub_cancel_left, edge_eq_char]
  right_inv x := by
    rcases x with v | ⟨e, t⟩
    · rfl
    · change Γ.ofSubdivide S (Γ.subdivideChar S e t) = _
      rw [ofSubdivide_subdivideChar _ (Ioo_subset_Icc_self t.2), edge_eq_char]
  continuous_toFun := continuous_ofSubdivide
  continuous_invFun := continuous_of_continuousOn
    (fun e => (continuous_subdivideChar e).continuousOn) fun e _ ht => toSubdivide_char e ht

/-! ### Degrees -/

/-- The old vertices of a subdivision keep their degrees. -/
theorem degree_subdivide_inl (Γ : Multigraph V E) (S : Set E) (v : V) :
    (Γ.subdivide S).degree (.inl v) = Γ.degree v := by
  classical
  refine Nat.card_congr
    { toFun := fun h => ⟨(match h.1 with
        | (.inl e, b) => (e.1, b)
        | (.inr (e, c), _) => (e.1, c)), ?_⟩
      invFun := fun h => if hS : h.1.1 ∈ S then ⟨(.inr (⟨h.1.1, hS⟩, h.1.2), h.1.2), ?_⟩
        else ⟨(.inl ⟨h.1.1, hS⟩, h.1.2), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨⟨e | ⟨e, _ | _⟩, _ | _⟩, h⟩ := h <;> cases h <;> rfl
  · obtain ⟨⟨e, _ | _⟩, h⟩ := h <;> simpa [subdivide] using h
  · obtain ⟨⟨e, _ | _⟩, h⟩ := h <;> simpa [subdivide] using h
  · rintro ⟨⟨⟨e, he⟩ | ⟨⟨e, he⟩, _ | _⟩, _ | _⟩, h⟩
    · simp [show e ∉ S from he]
    · simp [show e ∉ S from he]
    · simp [he]
    · cases h
    · cases h
    · simp [he]
  · rintro ⟨⟨e, b⟩, h⟩
    by_cases he : e ∈ S <;> simp [he]

/-- The new vertices of a subdivision have degree two. -/
theorem degree_subdivide_inr (Γ : Multigraph V E) (S : Set E) (e : S) :
    (Γ.subdivide S).degree (.inr e) = 2 := by
  refine (Nat.card_congr (β := Bool)
    { toFun := fun h => h.1.2
      invFun := fun b => ⟨(.inr (e, !b), b), by cases b <;> rfl⟩
      left_inv := ?_
      right_inv := fun _ => rfl }).trans (by simp)
  rintro ⟨⟨e' | ⟨e', _ | _⟩, _ | _⟩, h⟩ <;> cases h <;> rfl

/-! ### Configuration spaces of homeomorphic spaces -/

/-- A homeomorphism of spaces is compatible with the permutations of the points. -/
theorem configurationCongr_smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : OrderedConfiguration X n) :
    configurationCongr e n (σ • x) = σ • configurationCongr e n x := rfl

/-- A homeomorphism induces a homeomorphism of the spaces of unordered points. -/
def unorderedConfigurationCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration X n) ≃ₜ
      orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Y n) where
  toFun := Quotient.map (configurationCongr e n) (by
    rintro _ x ⟨σ, rfl⟩; exact ⟨σ, (configurationCongr_smul e σ x).symm⟩)
  invFun := Quotient.map (configurationCongr e.symm n) (by
    rintro _ x ⟨σ, rfl⟩; exact ⟨σ, (configurationCongr_smul e.symm σ x).symm⟩)
  left_inv := by
    rintro ⟨x⟩; exact congrArg (Quotient.mk _) ((configurationCongr e n).symm_apply_apply x)
  right_inv := by
    rintro ⟨x⟩; exact congrArg (Quotient.mk _) ((configurationCongr e n).apply_symm_apply x)
  continuous_toFun := (configurationCongr e n).continuous.quotient_map' _
  continuous_invFun := (configurationCongr e.symm n).continuous.quotient_map' _

end TopComb.Multigraph
