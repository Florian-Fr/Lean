module

public import TopComb.CoxeterComplex.Basic

/-!
# Apartments and retractions

Let `b` be a building of type `(W, S)` with the set `C` of chambers.

* `TopComb.Building.IsApartment`: a map `a : W → C` with `δ(a u, a v) = u⁻¹ v` for all `u`, `v` is a
  parametrized **apartment**. It is sufficient to know this for `v = u s i`
  (`TopComb.Building.isApartment_of_adj`).
* `TopComb.Building.existsUnique_between`: if the lengths of `u` and `v` add in the product and
  `δ(c, d) = u v`, there is a unique chamber `e` with `δ(c, e) = u` and `δ(e, d) = v`.
* `TopComb.Building.exists_isApartment_of_opposite`: for finite `W` two opposite chambers determine
  an apartment.
* `TopComb.Building.exists_isApartment_of_isometry`: **isometries of subsets of `W` into the
  building extend to apartments**.
* `TopComb.Building.exists_isApartment`: **every two chambers are contained in a common apartment.**
* `TopComb.Building.inv_mul_dist_mem_parabolic`: the map `δ(c, ·) : C → W`, the **retraction** of
  the building with center `c`, maps chambers in a residue of type `J` to elements of a coset of
  `W_J`.
* `TopComb.Building.retraction`, `TopComb.Building.apartmentMap`: the simplicial maps between the
  complex of the building and the Coxeter complex; for an apartment that contains `c` the retraction
  is a left inverse of the inclusion
  (`TopComb.Building.retraction_comp_apartmentMap`). In particular the Coxeter complex is a retract
  of the complex of a building (`TopComb.Building.exists_retract`).

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008, Chapters 4
  and 5.
-/

@[expose] public section

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

namespace Building

variable {cs : CoxeterSystem M W} {C : Type*} (b : Building cs C)

/-! ### Chambers between two chambers -/

/-- The chamber of a residue of rank one that is closer to `d` is unique. -/
theorem eq_of_dist_eq {c c₁ c₂ d : C} {i : B} (h₁ : b.dist c c₁ = cs.simple i)
    (h₂ : b.dist c c₂ = cs.simple i) (h : b.dist c₁ d = b.dist c₂ d)
    (hlt : cs.length (b.dist c₁ d) < cs.length (cs.simple i * b.dist c₁ d)) : c₁ = c₂ := by
  have h₃ : b.residue {i} c₁ c₂ :=
    (b.residue {i}).trans ((b.residue {i}).symm (b.residue_singleton_iff.mpr (.inr h₁)))
      (b.residue_singleton_iff.mpr (.inr h₂))
  refine (b.residue_singleton_iff.mp h₃).resolve_right fun h₄ => ?_
  have h₅ := b.dist_of_lt (d := d) h₄ (h ▸ hlt)
  rw [← h] at h₅
  rw [← h₅] at hlt
  exact lt_irrefl _ hlt

/-- **Chambers between two chambers**: if the lengths of `u` and `v` add in the product and
`δ(c, d) = u v`, there is a unique chamber `e` with `δ(c, e) = u` and `δ(e, d) = v`. -/
theorem existsUnique_between {c d : C} {u v : W} (h : b.dist c d = u * v)
    (hl : cs.length (u * v) = cs.length u + cs.length v) :
    ∃! e, b.dist c e = u ∧ b.dist e d = v := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length u = n := ⟨_, rfl⟩
  induction n generalizing c u with
  | zero =>
    obtain rfl := cs.length_eq_zero_iff.mp hn
    rw [one_mul] at h
    exact ⟨c, ⟨b.dist_self c, h⟩, fun e he => (b.dist_eq_one_iff.mp he.1).symm⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := u) fun h => by simp [h] at hn
    have hi := cs.isLeftDescent_iff.mp hi
    have hl₁ := cs.length_simple_mul (u * v) i
    have hl₂ := cs.length_mul_le (cs.simple i * u) v
    rw [mul_assoc] at hl₂
    obtain ⟨c₁, -, h₁, h₂⟩ := b.exists_dist_symm c d i
    rw [h, ← mul_assoc] at h₂
    obtain ⟨e, ⟨he₁, he₂⟩, huniq⟩ := ih h₂ (by rw [mul_assoc]; omega) (by omega)
    refine ⟨e, ⟨?_, he₂⟩, fun e' he' => huniq e' ⟨?_, he'.2⟩⟩
    · have := b.dist_eq_mul_of_length_mul (c := c) (d := c₁) (e := e) (by
        rw [h₁, he₁, cs.simple_mul_simple_cancel_left, cs.length_simple]
        omega)
      rwa [h₁, he₁, cs.simple_mul_simple_cancel_left] at this
    · obtain ⟨c₂, -, h₃, h₄⟩ := b.exists_dist_symm c e' i
      rw [he'.1] at h₄
      have h₅ : b.dist c₂ d = cs.simple i * u * v := by
        have := b.dist_eq_mul_of_length_mul (c := c₂) (d := e') (e := d) (by
          rw [h₄, he'.2, mul_assoc]
          omega)
        rwa [h₄, he'.2] at this
      obtain rfl := b.eq_of_dist_eq (d := d) h₁ h₃ (h₂.trans h₅.symm) (by
        rw [h₂, mul_assoc, cs.simple_mul_simple_cancel_left]
        omega)
      exact h₄

/-! ### Apartments -/

/-- **Apartments.** A map `a : W → C` parametrizes an apartment of the building if
`δ(a u, a v) = u⁻¹ v` for all `u` and `v`. -/
def IsApartment (a : W → C) : Prop := ∀ u v, b.dist (a u) (a v) = u⁻¹ * v

variable {b}

theorem IsApartment.injective {a : W → C} (ha : b.IsApartment a) : Function.Injective a :=
  fun u v h => by
    have := ha u v
    rw [h, b.dist_self] at this
    exact inv_mul_eq_one.mp this.symm

/-- A map that preserves the adjacency of chambers parametrizes an apartment. -/
theorem isApartment_of_adj {a : W → C}
    (h : ∀ u i, b.dist (a u) (a (u * cs.simple i)) = cs.simple i) : b.IsApartment a := by
  have key (u w : W) : b.dist (a u) (a (u * w)) = w := by
    obtain ⟨n, hn⟩ : ∃ n, cs.length w = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      by_cases hw : w = 1
      · rw [hw, mul_one, b.dist_self]
      · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
        have hi := cs.isRightDescent_iff.mp hi
        have h₁ := ih _ (by omega) (w * cs.simple i) rfl
        have h₂ := h (u * (w * cs.simple i)) i
        have e : w * cs.simple i * cs.simple i = w := by
          rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        rw [mul_assoc, e] at h₂
        have h₃ := b.dist_eq_mul_of_length_mul (c := a u) (d := a (u * (w * cs.simple i)))
          (e := a (u * w)) (by
            rw [h₁, h₂, e, cs.length_simple]
            omega)
        rwa [h₁, h₂, e] at h₃
  exact fun u v => by
    have := key u (u⁻¹ * v)
    rwa [mul_inv_cancel_left] at this

variable (b)

/-- Two opposite chambers `c` and `c'` determine an apartment: the chamber `a w` is the one with
`δ(c, a w) = w` and `δ(a w, c') = w⁻¹ w₀`. -/
theorem exists_isApartment_of_opposite {w₀ : W} (hw : cs.IsLongest w₀) {c c' : C}
    (h : b.dist c c' = w₀) :
    ∃ a, b.IsApartment a ∧ ∀ e w, a w = e ↔ b.dist c e = w ∧ b.dist e c' = w⁻¹ * w₀ := by
  have hlen (w : W) : cs.length (w * (w⁻¹ * w₀)) = cs.length w + cs.length (w⁻¹ * w₀) := by
    have := hw.length_mul_add_length w⁻¹
    rw [cs.length_inv] at this
    rw [mul_inv_cancel_left]
    omega
  choose a ha huniq using fun w => b.existsUnique_between (c := c) (d := c') (u := w)
    (v := w⁻¹ * w₀) (by rw [h, mul_inv_cancel_left]) (hlen w)
  refine ⟨a, isApartment_of_adj fun u i => ?_, fun e w => ⟨fun h => h ▸ ha w,
    fun h => (huniq w e h).symm⟩⟩
  have key {u : W} (hu : cs.length (u * cs.simple i) = cs.length u + 1) :
      b.dist (a u) (a (u * cs.simple i)) = cs.simple i := by
    obtain ⟨e, -, h₁, h₂⟩ := b.exists_dist_symm (a u) c' i
    have h₃ := b.dist_eq_mul_of_length_mul (c := c) (d := a u) (e := e) (by
      rw [(ha u).1, h₁, hu, cs.length_simple])
    rw [(ha u).1, h₁] at h₃
    obtain rfl := huniq (u * cs.simple i) e ⟨h₃, by
      rw [h₂, (ha u).2, mul_inv_rev, cs.inv_simple, mul_assoc]⟩
    exact h₁
  rcases cs.length_mul_simple u i with hu | hu
  · exact key hu
  · have e : u * cs.simple i * cs.simple i = u := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    have := key (u := u * cs.simple i) (by rw [e]; omega)
    rw [e] at this
    rw [b.dist_comm, this, cs.inv_simple]

/-! ### The extension of isometries -/

/-- **Walls in a Coxeter group.** If `s i` is not a left descent of `p` but a left descent of
`p w`, then every gallery from `p` to `p w` crosses the wall of `s i`, and `s i p` is closer to
`p w` than `p`. -/
theorem _root_.TopComb.Coxeter.length_inv_mul_simple_mul_lt (cs : CoxeterSystem M W) {i : B}
    {p w : W} (hp : ¬ cs.IsLeftDescent p i) (hpw : cs.IsLeftDescent (p * w) i) :
    cs.length (p⁻¹ * (cs.simple i * (p * w))) < cs.length w := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length w = n := ⟨_, rfl⟩
  induction n generalizing p w with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn, mul_one] at hpw
    exact (hp hpw).elim
  | succ n ih =>
    obtain ⟨j, hj⟩ := cs.exists_leftDescent_of_ne_one (w := w) fun h => by simp [h] at hn
    have hj := cs.isLeftDescent_iff.mp hj
    by_cases h : cs.IsLeftDescent (p * cs.simple j) i
    · have e : cs.simple i * p = p * cs.simple j := by
        have h₁ := cs.not_isLeftDescent_iff.mp hp
        have h₂ := cs.isLeftDescent_iff.mp h
        have h₃ := cs.length_mul_simple p j
        have h₄ := cs.length_mul_simple (cs.simple i * p) j
        rw [mul_assoc] at h₄
        exact cs.simple_mul_eq_mul_simple_of_length_eq (by rw [mul_assoc]; omega) (by omega)
      rw [← mul_assoc (cs.simple i), e, mul_assoc, inv_mul_cancel_left]
      omega
    · have h₁ := ih (p := p * cs.simple j) (w := cs.simple j * w) h
        (by rwa [mul_assoc, cs.simple_mul_simple_cancel_left]) (by omega)
      have e : p⁻¹ * (cs.simple i * (p * w)) = cs.simple j * ((p * cs.simple j)⁻¹ *
          (cs.simple i * (p * cs.simple j * (cs.simple j * w)))) := by
        rw [mul_assoc p, cs.simple_mul_simple_cancel_left, mul_inv_rev, cs.inv_simple, mul_assoc,
          cs.simple_mul_simple_cancel_left]
      have h₂ := cs.length_simple_mul ((p * cs.simple j)⁻¹ *
          (cs.simple i * (p * cs.simple j * (cs.simple j * w)))) j
      rw [e]
      omega

/-- The retraction with center `c` does not increase distances. -/
theorem length_inv_mul_dist_le (c d e : C) :
    cs.length ((b.dist c d)⁻¹ * b.dist c e) ≤ cs.length (b.dist d e) := by
  induction d using b.induction_left e with
  | h₁ => simp
  | h₂ d d' i e₁ e₂ e₃ hl ih =>
    rcases b.dist_eq_or_right (c := c) e₁ with h₁ | h₁
    · rw [h₁, mul_inv_rev, cs.inv_simple, mul_assoc] at ih
      have := cs.length_simple_mul ((b.dist c d)⁻¹ * b.dist c e) i
      omega
    · rw [h₁] at ih
      omega

/-- **The extension step.** Let `D` be a set of pairs of an element of `W` and a chamber such that
`δ(c, d) = v⁻¹ w` for all pairs `(v, c)` and `(w, d)` in `D`, and let `(w, c)` be in `D`. Then for
every `i` there is a chamber `c'` such that the pair `(w s i, c')` has this property with all pairs
in `D`. -/
theorem exists_extension_step {D : Set (W × C)}
    (hD : ∀ p ∈ D, ∀ q ∈ D, b.dist p.2 q.2 = p.1⁻¹ * q.1) {w : W} {c : C} (hc : (w, c) ∈ D)
    (i : B) : ∃ c', ∀ p ∈ D, b.dist c' p.2 = (w * cs.simple i)⁻¹ * p.1 := by
  have e (x : W) : (w * cs.simple i)⁻¹ * x = cs.simple i * (w⁻¹ * x) := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc]
  by_cases h : ∃ q ∈ D, cs.IsLeftDescent (w⁻¹ * q.1) i
  · obtain ⟨q, hq, hqi⟩ := h
    obtain ⟨c', h₁, -, h₂⟩ := b.exists_dist_symm c q.2 i
    rw [hD _ hc _ hq] at h₂
    refine ⟨c', fun p hp => ?_⟩
    rw [e]
    have h₃ := hD _ hc _ hp
    by_cases hpi : cs.IsLeftDescent (w⁻¹ * p.1) i
    · refine ((b.dist_eq_or (d := p.2) h₁).imp_right fun h₄ => ?_).elim
        (fun h => h.trans (congrArg _ h₃)) id
      exfalso
      -- the retraction with center `c'` would increase the distance of the two chambers
      have h₅ := b.length_inv_mul_dist_le c' q.2 p.2
      rw [h₂, h₄, h₃, hD _ hq _ hp] at h₅
      have h₆ := length_inv_mul_simple_mul_lt cs (i := i)
        (p := cs.simple i * (w⁻¹ * q.1)) (w := (cs.simple i * (w⁻¹ * q.1))⁻¹ * (w⁻¹ * p.1))
        (by
          rw [cs.not_isLeftDescent_iff, cs.simple_mul_simple_cancel_left]
          exact (cs.isLeftDescent_iff.mp hqi).symm)
        (by rwa [mul_inv_cancel_left])
      rw [mul_inv_cancel_left] at h₆
      refine absurd (h₆.trans_le h₅) (not_lt.mpr (le_of_eq (congrArg _ ?_)))
      simp [mul_assoc]
    · have := b.dist_of_lt (d := p.2) h₁ (by
        rw [h₃, cs.not_isLeftDescent_iff.mp hpi]
        exact Nat.lt_succ_self _)
      rw [this, h₃]
  · push Not at h
    obtain ⟨c', h₁, -, -⟩ := b.exists_dist_symm c c i
    refine ⟨c', fun p hp => ?_⟩
    have h₃ := hD _ hc _ hp
    have := b.dist_of_lt (d := p.2) h₁ (by
      rw [h₃, cs.not_isLeftDescent_iff.mp (h p hp)]
      exact Nat.lt_succ_self _)
    rw [this, h₃, e]

/-- **Isometries extend to apartments.** Let `D` be a nonempty set of pairs of an element of `W` and
a chamber such that `δ(c, d) = v⁻¹ w` for all pairs `(v, c)` and `(w, d)` in `D`. Then there is an
apartment `a` with `a w = d` for all pairs `(w, d)` in `D`. See P. Abramenko and K. S. Brown,
*Buildings: Theory and Applications*, Chapter 5. -/
theorem exists_isApartment_of_isometry {D : Set (W × C)} (hne : D.Nonempty)
    (hD : ∀ p ∈ D, ∀ q ∈ D, b.dist p.2 q.2 = p.1⁻¹ * q.1) :
    ∃ a, b.IsApartment a ∧ ∀ p ∈ D, a p.1 = p.2 := by
  obtain ⟨E, hDE, hE⟩ := zorn_subset_nonempty
    {E : Set (W × C) | ∀ p ∈ E, ∀ q ∈ E, b.dist p.2 q.2 = p.1⁻¹ * q.1} (fun Q hQ hch _ =>
      ⟨⋃₀ Q, fun p hp q hq => by
        obtain ⟨X, hX, hp⟩ := hp
        obtain ⟨Y, hY, hq⟩ := hq
        rcases hch.total hX hY with h | h
        · exact hQ hY p (h hp) q hq
        · exact hQ hX p hp q (h hq), fun _ => Set.subset_sUnion_of_mem⟩) D hD
  have hE₁ : ∀ p ∈ E, ∀ q ∈ E, b.dist p.2 q.2 = p.1⁻¹ * q.1 := hE.prop
  have hstep (w : W) (c : C) (hc : (w, c) ∈ E) (i : B) : ∃ c', (w * cs.simple i, c') ∈ E := by
    obtain ⟨c', hc'⟩ := b.exists_extension_step hE₁ hc i
    refine ⟨c', hE.le_of_ge (y := insert (w * cs.simple i, c') E) ?_ (Set.subset_insert _ _)
      (Set.mem_insert _ _)⟩
    rintro p (rfl | hp) q (rfl | hq)
    · simp
    · exact hc' q hq
    · rw [b.dist_comm, hc' p hp, mul_inv_rev, inv_inv]
    · exact hE₁ p hp q hq
  have hall (w : W) : ∃ c, (w, c) ∈ E := by
    obtain ⟨⟨v, d⟩, hv⟩ := hne
    have (x : W) : ∃ c, (v * x, c) ∈ E := by
      induction x using cs.simple_induction_right with
      | one => exact ⟨d, by simpa using hDE hv⟩
      | mul_simple_right x i ih =>
        obtain ⟨c, hc⟩ := ih
        rw [← mul_assoc]
        exact hstep _ c hc i
    simpa using this (v⁻¹ * w)
  choose a ha using hall
  refine ⟨a, fun u v => hE₁ _ (ha u) _ (ha v), fun p hp => b.dist_eq_one_iff.mp ?_⟩
  have := hE₁ _ (ha p.1) _ (hDE hp)
  rwa [inv_mul_cancel] at this

/-- **Every two chambers of a building are contained in a common apartment.** -/
theorem exists_isApartment (c d : C) :
    ∃ a, b.IsApartment a ∧ a 1 = c ∧ a (b.dist c d) = d := by
  obtain ⟨a, ha, h⟩ := b.exists_isApartment_of_isometry (D := {(1, c), (b.dist c d, d)})
    (Set.insert_nonempty _ _) (by
      rintro p (rfl | rfl) q (rfl | rfl)
      · simp
      · simp
      · simp [b.dist_comm c d]
      · simp)
  exact ⟨a, ha, h _ (Set.mem_insert _ _), h _ (Set.mem_insert_of_mem _ rfl)⟩

/-! ### Retractions -/

/-- The retraction with center `c` maps the chambers of a residue of type `J` to elements of a coset
of the standard parabolic subgroup `W_J`. -/
theorem inv_mul_dist_mem_parabolic {J : Set B} {c d e : C} (h : b.dist d e ∈ cs.parabolic J) :
    (b.dist c d)⁻¹ * b.dist c e ∈ cs.parabolic J := by
  induction d using b.induction_left e with
  | h₁ => simp
  | h₂ d d' i e₁ e₂ e₃ hl ih =>
    have hs : cs.simple i ∈ cs.parabolic J := by
      refine cs.simple_mem_parabolic_of_isLeftDescent h (cs.isLeftDescent_iff.mpr ?_)
      rw [hl, e₃, cs.simple_mul_simple_cancel_left]
    have h' := ih (by
      rw [e₃] at h
      exact (Subgroup.mul_mem_cancel_left _ hs).mp h)
    rcases b.dist_eq_or_right (c := c) e₁ with h₁ | h₁
    · rw [h₁, mul_inv_rev, cs.inv_simple, mul_assoc] at h'
      exact (Subgroup.mul_mem_cancel_left _ hs).mp h'
    · rwa [h₁] at h'

section Maps

variable [DecidableEq (CosetVertex fun i => cs.parabolic {i}ᶜ)]
  [DecidableEq (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)]

/-- **The retraction of a building onto the Coxeter complex** with center `c`. It maps the vertex of
type `i` of the chamber `d` to the vertex of type `i` of `δ(c, d)`. -/
def retraction (c : C) :
    PreAbstractSimplicialComplex.SimplicialMap b.complex.toPreAbstractSimplicialComplex
      (coxeterComplex cs).toPreAbstractSimplicialComplex :=
  ChamberSystem.chamberMap (b.dist c) fun _ _ _ h =>
    QuotientGroup.leftRel_apply.mpr (b.inv_mul_dist_mem_parabolic h)

variable {b} in
/-- The inclusion of an apartment into the building as a simplicial map from the Coxeter complex. -/
def apartmentMap {a : W → C} (ha : b.IsApartment a) :
    PreAbstractSimplicialComplex.SimplicialMap (coxeterComplex cs).toPreAbstractSimplicialComplex
      b.complex.toPreAbstractSimplicialComplex :=
  ChamberSystem.chamberMap a fun _ u v h => by
    rw [residue_iff, ha]
    exact QuotientGroup.leftRel_apply.mp h

variable {b} in
/-- **The retraction is a left inverse of the inclusion** of an apartment that contains the
center. -/
theorem retraction_comp_apartmentMap {a : W → C} (ha : b.IsApartment a)
    (v : CosetVertex fun i => cs.parabolic {i}ᶜ) : b.retraction (a 1) (apartmentMap ha v) = v := by
  obtain ⟨w, hw⟩ := ChamberSystem.exists_eq_vertexAt v
  rw [hw]
  refine (ChamberSystem.vertexAt_eq_vertexAt_iff (r := fun i =>
    QuotientGroup.leftRel (cs.parabolic {i}ᶜ)) (c := b.dist (a 1) (a w)) (d := w)).mpr ⟨rfl, ?_⟩
  rw [ha, inv_one, one_mul]

/-- **The Coxeter complex is a retract of a building**: for every chamber `c` there is
a continuous map from the polyhedron of the Coxeter complex to the polyhedron of the building with
the retraction with center `c` as a left inverse. -/
theorem exists_retract (c : C) :
    ∃ f : C((coxeterComplex cs).Realization, b.complex.Realization),
      (b.retraction c).realizationMap.comp f = ContinuousMap.id _ := by
  obtain ⟨a, ha, rfl, -⟩ := b.exists_isApartment c c
  refine ⟨(apartmentMap ha).realizationMap, ContinuousMap.ext fun x => Subtype.ext ?_⟩
  rw [ContinuousMap.comp_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
    show ⇑(b.retraction (a 1)) ∘ ⇑(apartmentMap ha) = id from
      funext (retraction_comp_apartmentMap ha), Finsupp.mapDomain_id, ContinuousMap.id_apply]

end Maps

end Building

end TopComb
