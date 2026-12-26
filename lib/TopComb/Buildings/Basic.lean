module

public import TopComb.CoxeterComplex.Parabolic
public import TopComb.CoxeterComplex.ChamberComplex

/-!
# Buildings as sets with a Weyl distance

Let `(W, S)` be a Coxeter system, `cs : CoxeterSystem M W` with `S = {s i | i ∈ B}`. A building of
type `(W, S)` is a set `C` of chambers with a function `δ : C × C → W`, the Weyl distance, that
behaves like the relative position of two chambers in a Coxeter complex. This description of
buildings goes back to J. Tits; the axioms are those in the book of P. Abramenko and K. S. Brown.
Neither `W` nor the set of the chambers has to be finite.

* `TopComb.Building cs C`: buildings of type `cs` with the set `C` of chambers. The Weyl distance is
  `TopComb.Building.dist`.
* `TopComb.Building.dist_comm`: `δ(d, c) = δ(c, d)⁻¹`.
* `TopComb.Building.length_dist_triangle`: the lengths of the Weyl distances satisfy the triangle
  inequality; if equality holds, then the Weyl distances multiply
  (`TopComb.Building.dist_eq_mul_of_length`), and conversely
  (`TopComb.Building.dist_eq_mul_of_length_mul`).
* `TopComb.Building.residue b J`: the equivalence relation `δ(c, d) ∈ W_J`. Its classes are the
  residues of type `J`. Two chambers are equivalent if and only if they are equivalent for
  `B \ {i}` for all `i ∉ J` (`TopComb.Building.residue_iff_forall`).
* `TopComb.Building.complex`: the simplicial complex of the building. Its vertices of type `i` are
  the residues of type `B \ {i}`, and its facets are the chambers
  (`TopComb.Building.facet_injective`).
* `TopComb.Building.WeakLE c₀ c d`: there is a minimal gallery from `c₀` to `d` through `c`. This
  is a partial order on the chambers, the weak order with least element `c₀`
  (`TopComb.Building.weakOrder`).
* `TopComb.Building.weakLE_of_disjoint`: a chamber `c` is the least element of its residue of type
  `J` if no element of `J` is a descent of `δ(c₀, c)`.

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008, Chapter 5.
* J. Tits, *Buildings of spherical type and finite BN-pairs*, Lecture Notes in Mathematics 386,
  Springer, 1974.
-/

@[expose] public section

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- **Buildings.** A building of type `cs` with the set `C` of chambers is a function
`dist : C → C → W`, the **Weyl distance**, with these properties:

* `dist c d = 1` if and only if `c = d`;
* if `dist c' c = s i`, then `dist c' d` is one of the elements `s i * dist c d` and `dist c d`; it
  is the first of them if `s i * dist c d` is longer than `dist c d`;
* for all `c`, `d` and `i` there is `c'` with `dist c' c = s i` and `dist c' d = s i * dist c d`.

See P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Chapter 5. -/
structure Building (cs : CoxeterSystem M W) (C : Type*) where
  /-- The Weyl distance of two chambers. -/
  dist : C → C → W
  dist_eq_one_iff : ∀ {c d : C}, dist c d = 1 ↔ c = d
  dist_eq_or : ∀ {c c' d : C} {i : B}, dist c' c = cs.simple i →
    dist c' d = cs.simple i * dist c d ∨ dist c' d = dist c d
  dist_of_lt : ∀ {c c' d : C} {i : B}, dist c' c = cs.simple i →
    cs.length (dist c d) < cs.length (cs.simple i * dist c d) → dist c' d = cs.simple i * dist c d
  exists_dist : ∀ (c d : C) (i : B), ∃ c', dist c' c = cs.simple i ∧
    dist c' d = cs.simple i * dist c d

namespace Building

variable {cs : CoxeterSystem M W} {C : Type*} (b : Building cs C)

/-! ### The Weyl distance -/

@[simp] theorem dist_self (c : C) : b.dist c c = 1 := b.dist_eq_one_iff.mpr rfl

/-- The first step of a minimal gallery: a left descent of `δ(c, d)` gives a chamber `c'` adjacent
to `c` that is closer to `d`. -/
theorem exists_dist_symm (c d : C) (i : B) : ∃ c', b.dist c' c = cs.simple i ∧
    b.dist c c' = cs.simple i ∧ b.dist c' d = cs.simple i * b.dist c d := by
  obtain ⟨c', h₁, h₂⟩ := b.exists_dist c d i
  refine ⟨c', h₁, ?_, h₂⟩
  rcases b.dist_eq_or (d := c') h₁ with h | h
  · rw [b.dist_self, eq_comm, mul_eq_one_iff_inv_eq, cs.inv_simple] at h
    exact h.symm
  · rw [b.dist_self, eq_comm, b.dist_eq_one_iff] at h
    rw [h, b.dist_self] at h₁
    exact (cs.simple_ne_one i h₁.symm).elim

/-- **Induction along minimal galleries**, at the first chamber: if a property of `c` holds for
`c = d` and passes from `c'` to an adjacent chamber `c` with
`ℓ(δ(c, d)) = ℓ(δ(c', d)) + 1`, then it holds for all chambers. -/
theorem induction_left (d : C) {p : C → Prop} (h₁ : p d)
    (h₂ : ∀ c c' i, b.dist c c' = cs.simple i → b.dist c' c = cs.simple i →
      b.dist c d = cs.simple i * b.dist c' d →
      cs.length (b.dist c d) = cs.length (b.dist c' d) + 1 → p c' → p c) (c : C) : p c := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length (b.dist c d) = n := ⟨_, rfl⟩
  induction n generalizing c with
  | zero => exact b.dist_eq_one_iff.mp (cs.length_eq_zero_iff.mp hn) ▸ h₁
  | succ n ih =>
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := b.dist c d) fun h => by simp [h] at hn
    obtain ⟨c', e₁, e₂, e₃⟩ := b.exists_dist_symm c d i
    have hl : cs.length (b.dist c' d) + 1 = cs.length (b.dist c d) := by
      rw [e₃]
      exact cs.isLeftDescent_iff.mp hi
    exact h₂ c c' i e₂ e₁ (by rw [e₃, cs.simple_mul_simple_cancel_left]) hl.symm
      (ih c' (by omega))

/-- **Galleries can be joined**: if the lengths of `δ(c, d)` and `δ(d, e)` add in the product, then
`δ(c, e) = δ(c, d) δ(d, e)`. -/
theorem dist_eq_mul_of_length_mul {c d e : C}
    (h : cs.length (b.dist c d * b.dist d e) = cs.length (b.dist c d) + cs.length (b.dist d e)) :
    b.dist c e = b.dist c d * b.dist d e := by
  induction c using b.induction_left d with
  | h₁ => simp
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    rw [e₃, mul_assoc] at h ⊢
    have h₁ := cs.length_simple_mul (b.dist c' d * b.dist d e) i
    have h₂ := cs.length_mul_le (b.dist c' d) (b.dist d e)
    rw [← e₃, hl] at h
    have ih := ih (by omega)
    rw [← ih] at h h₂ ⊢
    exact b.dist_of_lt e₁ (by omega)

/-- **The Weyl distance is symmetric** up to inversion: `δ(d, c) = δ(c, d)⁻¹`. -/
theorem dist_comm (c d : C) : b.dist d c = (b.dist c d)⁻¹ := by
  induction c using b.induction_left d with
  | h₁ => simp
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    have hd : (b.dist c d)⁻¹ = b.dist d c' * b.dist c' c := by
      rw [e₃, mul_inv_rev, cs.inv_simple, ih, e₂]
    rw [hd]
    refine b.dist_eq_mul_of_length_mul ?_
    rw [← hd, cs.length_inv, ih, cs.length_inv, e₂, cs.length_simple, hl]

/-- The axiom on adjacent chambers for the second argument. -/
theorem dist_eq_or_right {c d d' : C} {i : B} (h : b.dist d d' = cs.simple i) :
    b.dist c d' = b.dist c d * cs.simple i ∨ b.dist c d' = b.dist c d := by
  have h' : b.dist d' d = cs.simple i := by rw [b.dist_comm, h, cs.inv_simple]
  rw [b.dist_comm d' c, b.dist_comm d c]
  exact (b.dist_eq_or (d := c) h').imp (fun e => by rw [e, mul_inv_rev, cs.inv_simple])
    fun e => by rw [e]

/-- The axiom on the existence of adjacent chambers for the second argument. -/
theorem exists_dist_right (c d : C) (i : B) : ∃ d', b.dist d d' = cs.simple i ∧
    b.dist c d' = b.dist c d * cs.simple i := by
  obtain ⟨d', -, h₂, h₃⟩ := b.exists_dist_symm d c i
  refine ⟨d', h₂, ?_⟩
  rw [b.dist_comm d' c, h₃, mul_inv_rev, cs.inv_simple, ← b.dist_comm]

/-- **The triangle inequality** for the length of the Weyl distance. -/
theorem length_dist_triangle (c d e : C) :
    cs.length (b.dist c e) ≤ cs.length (b.dist c d) + cs.length (b.dist d e) := by
  induction c using b.induction_left d with
  | h₁ => simp
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    rcases b.dist_eq_or (d := e) e₁ with h | h
    · have := cs.length_simple_mul (b.dist c' e) i
      rw [h]
      omega
    · rw [h]
      omega

/-- If equality holds in the triangle inequality, then the Weyl distances multiply. -/
theorem dist_eq_mul_of_length {c d e : C}
    (h : cs.length (b.dist c e) = cs.length (b.dist c d) + cs.length (b.dist d e)) :
    b.dist c e = b.dist c d * b.dist d e := by
  induction c using b.induction_left d with
  | h₁ => simp
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    have ht := b.length_dist_triangle c' d e
    rcases b.dist_eq_or (d := e) e₁ with h' | h'
    · have := cs.length_simple_mul (b.dist c' e) i
      rw [h'] at h
      rw [h', ih (by omega), e₃, mul_assoc]
    · rw [h'] at h
      omega

/-! ### Residues -/

/-- If `δ(c, d)` and `δ(d, e)` are in `W_J`, then `δ(c, e)` is in `W_J`. -/
theorem dist_mem_parabolic_trans {J : Set B} {c d e : C} (h₁ : b.dist c d ∈ cs.parabolic J)
    (h₂ : b.dist d e ∈ cs.parabolic J) : b.dist c e ∈ cs.parabolic J := by
  induction c using b.induction_left d with
  | h₁ => exact h₂
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    have hi : cs.simple i ∈ cs.parabolic J := by
      refine cs.simple_mem_parabolic_of_isLeftDescent h₁ (cs.isLeftDescent_iff.mpr ?_)
      rw [hl, e₃, cs.simple_mul_simple_cancel_left]
    have h := ih (by
      rw [e₃] at h₁
      exact (Subgroup.mul_mem_cancel_left _ hi).mp h₁)
    rcases b.dist_eq_or (d := e) e₁ with h' | h'
    · exact h' ▸ mul_mem hi h
    · exact h' ▸ h

/-- **Residues.** Two chambers are in the same residue of type `J` if their Weyl distance is in the
standard parabolic subgroup `W_J`. -/
def residue (J : Set B) : Setoid C where
  r c d := b.dist c d ∈ cs.parabolic J
  iseqv := {
    refl := fun c => by rw [b.dist_self]; exact one_mem _
    symm := fun {c d} h => by rw [b.dist_comm c d]; exact inv_mem h
    trans := b.dist_mem_parabolic_trans }

theorem residue_iff {J : Set B} {c d : C} :
    b.residue J c d ↔ b.dist c d ∈ cs.parabolic J := Iff.rfl

/-- The residue of type `J` is the intersection of the residues of type `B \ {i}` for `i ∉ J`. -/
theorem residue_iff_forall {J : Set B} {c d : C} :
    b.residue J c d ↔ ∀ i ∉ J, b.residue {i}ᶜ c d := mem_parabolic_iff_forall_notMem cs

theorem residue_empty_iff {c d : C} : b.residue ∅ c d ↔ c = d := by
  rw [residue_iff, cs.parabolic_empty, Subgroup.mem_bot, b.dist_eq_one_iff]

/-- Different chambers in a residue of rank one have the Weyl distance `s i`. -/
theorem residue_singleton_iff {i : B} {c d : C} :
    b.residue {i} c d ↔ c = d ∨ b.dist c d = cs.simple i := by
  rw [residue_iff, ← b.dist_eq_one_iff]
  constructor
  · intro h
    obtain ⟨ω, hω, hi, hw⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic h
    match ω, hω, hi, hw with
    | [], _, _, hw => exact Or.inl (hw ▸ cs.wordProd_nil)
    | [j], _, hi, hw =>
      obtain rfl : j = i := hi j (by simp)
      exact Or.inr (hw ▸ cs.wordProd_singleton j)
    | j :: k :: ω, hω, hi, _ =>
      obtain rfl : j = i := hi j (by simp)
      obtain rfl : k = j := hi k (by simp)
      exact (List.isChain_cons_cons.mp hω.isChain_ne).1.irrefl.elim
  · rintro (h | h)
    · rw [h]
      exact one_mem _
    · rw [h]
      exact cs.simple_mem_parabolic rfl

/-! ### The simplicial complex of a building -/

/-- The simplicial complex of a building of type `(W, S)`. The vertices of type `i` are the residues
of type `B \ {i}`. Vertices span a simplex if and only if these residues have a common chamber. -/
def complex : AbstractSimplicialComplex (ChamberSystem.Vertex fun i => b.residue {i}ᶜ) :=
  ChamberSystem.complex fun i => b.residue {i}ᶜ

/-- The face of the chamber `c` with the set `I` of types. It corresponds to the residue of `c` of
type `B \ I`. -/
abbrev face (c : C) (I : Finset B) : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ) :=
  ChamberSystem.face (fun i => b.residue {i}ᶜ) c I

/-- **The faces of a building are its residues**, with the reverse inclusion: the face of `c` of
type `I` is contained in the face of `d` of type `J` if and only if `I ⊆ J` and `c`, `d` are in the
same residue of type `B \ I`. -/
theorem face_subset_face_iff {c d : C} {I J : Finset B} :
    b.face c I ⊆ b.face d J ↔ I ⊆ J ∧ b.residue (I : Set B)ᶜ c d := by
  rw [ChamberSystem.face_subset_face_iff, residue_iff_forall]
  exact and_congr_right fun _ => forall_congr' fun i => by simp

section Fintype

variable [Fintype B]

/-- The facet of a chamber. -/
abbrev facet (c : C) : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ) :=
  b.face c Finset.univ

/-- **The facets of the complex of a building are the chambers.** -/
theorem facet_injective : Function.Injective b.facet := fun c d h => by
  have := (b.face_subset_face_iff.mp h.subset).2
  rwa [Finset.coe_univ, Set.compl_univ, residue_empty_iff] at this

/-- The faces of the facet of `c` in the facet of `d`: the vertex of type `i` is shared if and only
if `δ(c, d) ∈ W_{B \ {i}}`. -/
theorem vertexAt_mem_facet_iff {c d : C} {i : B} :
    ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) c i ∈ b.facet d ↔ b.residue {i}ᶜ c d := by
  simp

end Fintype

/-! ### The weak order -/

/-- **The weak order** of the chambers with least element `c₀`: `c ≤ d` if there is a minimal
gallery from `c₀` to `d` that passes through `c`, that is, if
`ℓ(δ(c₀, d)) = ℓ(δ(c₀, c)) + ℓ(δ(c, d))`. -/
def WeakLE (c₀ c d : C) : Prop :=
  cs.length (b.dist c₀ d) = cs.length (b.dist c₀ c) + cs.length (b.dist c d)

variable {b} in
theorem WeakLE.length_le {c₀ c d : C} (h : b.WeakLE c₀ c d) :
    cs.length (b.dist c₀ c) ≤ cs.length (b.dist c₀ d) := by
  rw [h]
  exact Nat.le_add_right _ _

/-- The weak order is a partial order. The chamber `c₀` is its least element. -/
@[implicit_reducible]
def weakOrder (c₀ : C) : PartialOrder C where
  le := b.WeakLE c₀
  le_refl c := by simp [WeakLE]
  le_trans c d e h₁ h₂ := by
    have h₃ := b.length_dist_triangle c d e
    have h₄ := b.length_dist_triangle c₀ c e
    simp only [WeakLE] at *
    omega
  le_antisymm c d h₁ h₂ := by
    simp only [WeakLE] at *
    exact b.dist_eq_one_iff.mp (cs.length_eq_zero_iff.mp (by omega))

theorem weakLE_bot (c₀ c : C) : b.WeakLE c₀ c₀ c := by simp [WeakLE]

/-- A descent `i` of `δ(c₀, c)` gives a chamber below `c` in the residue of rank one of type `i`. -/
theorem exists_weakLE_of_mem_descentSet {c₀ c : C} {i : B}
    (hi : i ∈ descentSet cs (b.dist c₀ c)) : ∃ c', b.dist c c' = cs.simple i ∧
      b.dist c₀ c' = b.dist c₀ c * cs.simple i ∧ b.WeakLE c₀ c' c ∧
        cs.length (b.dist c₀ c') + 1 = cs.length (b.dist c₀ c) := by
  obtain ⟨c', h₁, h₂⟩ := b.exists_dist_right c₀ c i
  have h₃ : cs.length (b.dist c₀ c') + 1 = cs.length (b.dist c₀ c) := by
    rw [h₂]
    exact cs.isRightDescent_iff.mp hi
  refine ⟨c', h₁, h₂, ?_, h₃⟩
  rw [WeakLE, b.dist_comm c c', h₁, cs.length_inv, cs.length_simple, h₃]

/-- **The first chamber of a residue.** If no element of `J` is a descent of `δ(c₀, c)`, then `c` is
the least element of its residue of type `J` in the weak order with least element `c₀`. -/
theorem weakLE_of_disjoint {c₀ c d : C} {J : Set B}
    (hJ : Disjoint (descentSet cs (b.dist c₀ c)) J) (h : b.residue J c d) : b.WeakLE c₀ c d := by
  have hl := cs.length_mul_of_isMinimalCosetRep ((isMinimalCosetRep_iff_disjoint cs).mpr hJ) h
  rw [WeakLE, b.dist_eq_mul_of_length_mul hl, hl]

end Building

end TopComb
