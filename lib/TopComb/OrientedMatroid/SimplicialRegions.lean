module

public import TopComb.Arrangement.Deligne.SimplicialArrangement
public import TopComb.OrientedMatroid.SimplicialCones

/-!
# Simplicial regions of an arrangement and their walls

Let `l i` be a finite family of linear forms on a vector space over an ordered field, and let the
sign vector `σ` describe a region of the arrangement of the hyperplanes `ker (l i)`.

* `AffineArrangement.IsSimplicialRegion l σ`: the region is a simplicial cone; it is the set of the
  points at which some linearly independent forms of the family have given signs. An arrangement is
  simplicial if and only if all its regions are, see `AffineArrangement.isSimplicial_iff`.
* `AffineArrangement.IsWall l σ g`: a facet of the region lies in the hyperplane of `l g`.
* `AffineArrangement.IsSimplicialCone.isSimplicialRegion`: the simplicial cones of the arrangement
  of full dimension belong to simplicial regions, and
  `AffineArrangement.IsSimplicialCone.isWall_iff` gives their walls.
* `AffineArrangement.mem_iff_isWall`: if the hyperplanes are different, then the forms that define a
  simplicial region are its walls.
* `AffineArrangement.isSimplicialRegion_iff_exists_basis`: a region of an essential arrangement is
  simplicial if and only if it consists of the positive combinations of the vectors of a basis.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.3.
-/

@[expose] public section

open Module Set

namespace TopComb.AffineArrangement

section Defs

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- The region with the sign vector `σ` is **simplicial**: it is the set of the points at which the
forms of a linearly independent subfamily have the signs given by `σ`. -/
def IsSimplicialRegion (l : ι → V →ₗ[K] K) (σ : ι → SignType) : Prop :=
  σ ∈ regions (centralForms l) ∧ ∃ J : Set ι, LinearIndepOn K l J ∧
    ∀ y, (∀ j ∈ J, SignType.sign (l j y) = σ j) → ∀ i, SignType.sign (l i y) = σ i

/-- The hyperplane of the form `l g` is a **wall** of the region with the sign vector `σ`: it
contains a point that lies on no other hyperplane of the arrangement and on the same side of the
other hyperplanes as the region. -/
def IsWall (l : ι → V →ₗ[K] K) (σ : ι → SignType) (g : ι) : Prop :=
  ∃ y, l g y = 0 ∧ ∀ i, l i ∉ Submodule.span K {l g} → SignType.sign (l i y) = σ i

/-- A family of vectors is **simple** if no vector is zero and no two vectors are parallel. -/
def IsSimpleFamily (K : Type*) {ι W : Type*} [Field K] [AddCommGroup W] [Module K W] (v : ι → W) :
    Prop := ∀ i, v i ≠ 0 ∧ ∀ j, j ≠ i → v j ∉ Submodule.span K {v i}

end Defs

variable {ι κ K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {l : ι → V →ₗ[K] K} {b : κ → V} {σ : ι → SignType} {g : ι}

/-- An arrangement is simplicial if and only if all its regions are simplicial. -/
theorem isSimplicial_iff :
    IsSimplicial l ↔ ∀ σ ∈ regions (centralForms l), IsSimplicialRegion l σ := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h x hx⟩
  · exact fun h x hx => (h _ ⟨x, hx, rfl⟩).2

theorem ne_zero_of_mem_regions (h : σ ∈ regions (centralForms l)) (i : ι) : σ i ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact fun h' => hx i (sign_eq_zero_iff.1 h')

omit [LinearOrder K] in
/-- Two forms that agree up to a factor on a basis. -/
theorem mem_span_singleton_of_forall [Fintype κ] {f h : V →ₗ[K] K}
    (hb : ∀ x : V, ∃ c : κ → K, x = ∑ k, c k • b k) {k : κ} (hh : h (b k) ≠ 0)
    (hh' : ∀ m, m ≠ k → h (b m) = 0) (hf : ∀ m, m ≠ k → f (b m) = 0) :
    f ∈ Submodule.span K {h} := by
  classical
  refine Submodule.mem_span_singleton.2 ⟨f (b k) / h (b k), LinearMap.ext fun x => ?_⟩
  obtain ⟨c, rfl⟩ := hb x
  rw [LinearMap.smul_apply, map_sum, map_sum,
    Finset.sum_eq_single k (fun m _ hm => by rw [map_smul, hh' m hm, smul_zero])
      (fun h' => absurd (Finset.mem_univ k) h'),
    Finset.sum_eq_single k (fun m _ hm => by rw [map_smul, hf m hm, smul_zero])
      (fun h' => absurd (Finset.mem_univ k) h')]
  simp only [map_smul, smul_eq_mul]
  field_simp

variable [IsStrictOrderedRing K]

theorem neg_mem_regions (h : σ ∈ regions (centralForms l)) : -σ ∈ regions (centralForms l) := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨-x, fun i => ?_, funext fun i => ?_⟩
  · have := hx i
    simpa using this
  · simp [Left.sign_neg]

/-- The region opposite to a simplicial region is simplicial. -/
theorem IsSimplicialRegion.neg (h : IsSimplicialRegion l σ) : IsSimplicialRegion l (-σ) := by
  obtain ⟨h1, J, hJ, h2⟩ := h
  refine ⟨neg_mem_regions h1, J, hJ, fun y hy i => ?_⟩
  have := h2 (-y) (fun j hj => by
    rw [map_neg, Left.sign_neg, hy j hj, Pi.neg_apply, neg_neg]) i
  rw [map_neg, Left.sign_neg] at this
  rw [Pi.neg_apply, ← this, neg_neg]

/-- Opposite regions have the same walls. -/
theorem IsWall.neg (h : IsWall l σ g) : IsWall l (-σ) g := by
  obtain ⟨y, h0, hy⟩ := h
  exact ⟨-y, by rw [map_neg, h0, neg_zero], fun i hi => by
    rw [map_neg, Left.sign_neg, hy i hi, Pi.neg_apply]⟩

theorem isWall_neg_iff : IsWall l (-σ) g ↔ IsWall l σ g :=
  ⟨fun h => neg_neg σ ▸ h.neg, IsWall.neg⟩

/-! ### Regions of simplicial cones -/

section Cones

variable [Fintype κ]

/-- The sign vector of the interior of a simplicial cone. -/
noncomputable def coneSigns (l : ι → V →ₗ[K] K) (b : κ → V) : ι → SignType :=
  fun i => SignType.sign (l i (∑ k, b k))

omit [IsStrictOrderedRing K] in
/-- A form of the family is not zero on some vector of a cone of full dimension. -/
theorem exists_apply_ne_zero (hb : ∀ x : V, ∃ c : κ → K, x = ∑ k, c k • b k) {f : V →ₗ[K] K}
    (hf : f ≠ 0) : ∃ k, f (b k) ≠ 0 := by
  by_contra! h
  refine hf (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := hb x
  simp [h]

/-- The sign of a form at a positive combination of the vectors of a simplicial cone. -/
theorem IsSimplicialCone.sign_sum (h : IsSimplicialCone l b) {c : κ → K} (hc : ∀ k, 0 < c k)
    {i : ι} (hi : ∃ k, l i (b k) ≠ 0) :
    SignType.sign (l i (∑ k, c k • b k)) = SignType.sign (l i (∑ k, b k)) := by
  obtain ⟨k, hk⟩ := hi
  have key : ∀ c : κ → K, (∀ k, 0 < c k) → ((∀ k, 0 ≤ l i (b k)) → 0 < l i (∑ k, c k • b k)) ∧
      ((∀ k, l i (b k) ≤ 0) → l i (∑ k, c k • b k) < 0) := by
    intro c hc
    simp only [map_sum, map_smul, smul_eq_mul]
    exact ⟨fun h => Finset.sum_pos' (fun k _ => mul_nonneg (hc k).le (h k))
        ⟨k, Finset.mem_univ k, mul_pos (hc k) ((h k).lt_of_ne' hk)⟩,
      fun h => Finset.sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hc k).le (h k))
        ⟨k, Finset.mem_univ k, mul_neg_of_pos_of_neg (hc k) ((h k).lt_of_ne hk)⟩⟩
  have h1 := key (fun _ => 1) fun _ => one_pos
  simp only [one_smul] at h1
  rcases h.sign i with h2 | h2
  · rw [sign_pos ((key c hc).1 h2), sign_pos (h1.1 h2)]
  · rw [sign_neg ((key c hc).2 h2), sign_neg (h1.2 h2)]

variable [FiniteDimensional K V]

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] in
theorem apply_sum_of_wall {f : V →ₗ[K] K} {k : κ} (h0 : ∀ m, m ≠ k → f (b m) = 0) (c : κ → K) :
    f (∑ m, c m • b m) = c k * f (b k) := by
  rw [map_sum, Finset.sum_eq_single k (fun m _ hm => by rw [map_smul, h0 m hm, smul_zero])
    (fun h' => absurd (Finset.mem_univ k) h'), map_smul, smul_eq_mul]

/-- A point with the signs of the interior of a simplicial cone at the walls `w k` is a positive
combination of the vectors of the cone. -/
theorem IsSimplicialCone.exists_pos (h : IsSimplicialCone l b) (hκ : Fintype.card κ = finrank K V)
    {w : κ → ι} (hw : ∀ k, l (w k) (b k) ≠ 0) (hw0 : ∀ k m, m ≠ k → l (w k) (b m) = 0) {y : V}
    (hy : ∀ k, SignType.sign (l (w k) y) = coneSigns l b (w k)) :
    ∃ c : κ → K, (∀ k, 0 < c k) ∧ y = ∑ k, c k • b k := by
  obtain ⟨c, rfl⟩ := h.exists_eq_sum hκ y
  refine ⟨c, fun k => ?_, rfl⟩
  have h1 := hy k
  have h3 := apply_sum_of_wall (hw0 k) fun _ => (1 : K)
  simp only [one_smul, one_mul] at h3
  rw [coneSigns, apply_sum_of_wall (hw0 k), h3, sign_mul] at h1
  have hi := hw k
  rcases lt_trichotomy (c k) 0 with h4 | h4 | h4
  · rw [sign_neg h4, neg_one_mul] at h1
    rcases hi.lt_or_gt with h5 | h5
    · rw [sign_neg h5] at h1
      exact absurd h1 (by decide)
    · rw [sign_pos h5] at h1
      exact absurd h1 (by decide)
  · rw [h4, sign_zero, zero_mul, eq_comm, sign_eq_zero_iff] at h1
    exact absurd h1 hi
  · exact h4

omit [FiniteDimensional K V] in
theorem IsSimplicialCone.apply_sum_ne_zero (h : IsSimplicialCone l b) {i : ι}
    (hi : ∃ k, l i (b k) ≠ 0) : l i (∑ k, b k) ≠ 0 := by
  obtain ⟨k, hk⟩ := hi
  intro h0
  refine hk ?_
  rw [map_sum] at h0
  rcases h.sign i with h1 | h1
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h1 k).1 h0 k (Finset.mem_univ k)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ => h1 k).1 h0 k (Finset.mem_univ k)

/-- **The region of a simplicial cone** of full dimension is simplicial. -/
theorem IsSimplicialCone.isSimplicialRegion (h : IsSimplicialCone l b)
    (hκ : Fintype.card κ = finrank K V) (hl : ∀ i, l i ≠ 0) :
    IsSimplicialRegion l (coneSigns l b) := by
  classical
  have hb := h.exists_eq_sum hκ
  choose w hw hw0 using h.wall
  refine ⟨⟨_, fun i => h.apply_sum_ne_zero (exists_apply_ne_zero hb (hl i)), rfl⟩, range w, ?_,
    fun y hy i => ?_⟩
  · have hinj : Function.Injective w := fun k m hkm => by
      by_contra hne
      exact hw k (hkm ▸ hw0 m k hne)
    rw [linearIndepOn_range_iff hinj, linearIndependent_iff']
    intro s c hc k hk
    have h1 := LinearMap.congr_fun hc (b k)
    rw [LinearMap.sum_apply, Finset.sum_eq_single k (fun m _ hm => by
      rw [LinearMap.smul_apply, Function.comp_apply, hw0 m k hm.symm, smul_zero])
      (fun h' => absurd hk h'), LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hw k)
  · obtain ⟨c, hc, rfl⟩ := h.exists_pos hκ hw hw0 fun k => hy _ (mem_range_self k)
    exact h.sign_sum hc (exists_apply_ne_zero hb (hl i))

/-- **The walls of the region of a simplicial cone**: the hyperplanes that contain all the vectors
of the cone except one. -/
theorem IsSimplicialCone.isWall_iff (h : IsSimplicialCone l b) (hκ : Fintype.card κ = finrank K V)
    (hl : ∀ i, l i ≠ 0) : IsWall l (coneSigns l b) g ↔ ∃ k, ∀ m, m ≠ k → l g (b m) = 0 := by
  classical
  have hb := h.exists_eq_sum hκ
  constructor
  · rintro ⟨y, h0, hy⟩
    by_contra! hcon
    choose w hw hw0 using h.wall
    obtain ⟨c, hc, rfl⟩ := h.exists_pos hκ hw hw0 (y := y) fun k => hy _ fun h' => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h'
      obtain ⟨m, hm, h1⟩ := hcon k
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        exact hl _ ha.symm
      have h2 := hw0 k m hm
      rw [← ha, LinearMap.smul_apply, smul_eq_mul] at h2
      exact h1 ((mul_eq_zero.1 h2).resolve_left ha0)
    have h1 := h.sign_sum hc (exists_apply_ne_zero hb (hl g))
    rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact h.apply_sum_ne_zero (exists_apply_ne_zero hb (hl g)) h1
  · rintro ⟨k, hk⟩
    have hgk : l g (b k) ≠ 0 := fun h' => by
      obtain ⟨m, hm⟩ := exists_apply_ne_zero hb (hl g)
      exact hm (if hmk : m = k then hmk ▸ h' else hk m hmk)
    refine ⟨∑ m, (if m = k then (0 : K) else 1) • b m, ?_, fun i hi => ?_⟩
    · rw [apply_sum_of_wall hk, ite_eq_left rfl, zero_mul]
    · obtain ⟨m, hmk, hm⟩ : ∃ m, m ≠ k ∧ l i (b m) ≠ 0 := by
        by_contra! h'
        exact hi (mem_span_singleton_of_forall hb hgk hk h')
      have h1 : ∀ j ∈ Finset.univ, 0 ≤ (if j = k then (0 : K) else 1) := fun j _ => by
        split_ifs
        exacts [le_rfl, zero_le_one]
      have h2 : (if m = k then (0 : K) else 1) = 1 := ite_eq_right hmk
      rw [coneSigns]
      have h3 : l i (∑ j, (if j = k then (0 : K) else 1) • b j) =
          ∑ j, (if j = k then (0 : K) else 1) * l i (b j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      have h5 : l i (∑ j, b j) = ∑ j, l i (b j) := map_sum _ _ _
      rcases h.sign i with h4 | h4
      · rw [h3, h5, sign_pos, sign_pos]
        · exact Finset.sum_pos' (fun j _ => h4 j) ⟨m, Finset.mem_univ m, (h4 m).lt_of_ne' hm⟩
        · exact Finset.sum_pos' (fun j hj => mul_nonneg (h1 j hj) (h4 j))
            ⟨m, Finset.mem_univ m, by rw [h2, one_mul]; exact (h4 m).lt_of_ne' hm⟩
      · rw [h3, h5, sign_neg, sign_neg]
        · exact Finset.sum_neg' (fun j _ => h4 j) ⟨m, Finset.mem_univ m, (h4 m).lt_of_ne hm⟩
        · exact Finset.sum_neg' (fun j hj => mul_nonpos_of_nonneg_of_nonpos (h1 j hj) (h4 j))
            ⟨m, Finset.mem_univ m, by rw [h2, one_mul]; exact (h4 m).lt_of_ne hm⟩

end Cones

/-! ### The walls of a simplicial region -/

section Walls

variable {J : Set ι}

omit [IsStrictOrderedRing K] in
/-- The forms of a region that is determined by its signs at the forms `l j`, `j ∈ J`, vanish where
these forms vanish. -/
theorem eq_zero_of_forall (h : σ ∈ regions (centralForms l))
    (hJ : ∀ y, (∀ j ∈ J, SignType.sign (l j y) = σ j) → ∀ i, SignType.sign (l i y) = σ i) {z : V}
    (hz : ∀ j ∈ J, l j z = 0) (i : ι) : l i z = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  by_contra hi
  have h1 := hJ (x - (l i x / l i z) • z) (fun j hj => by
    rw [map_sub, map_smul, hz j hj, smul_zero, sub_zero]
    rfl) i
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self, sign_zero, eq_comm,
    sign_eq_zero_iff] at h1
  exact hx i h1

/-- **The forms that define a simplicial region are its walls**, if the hyperplanes are
different. -/
theorem mem_iff_isWall [Finite ι] (hs : IsSimpleFamily K l) (h : σ ∈ regions (centralForms l))
    (hli : LinearIndepOn K l J)
    (hJ : ∀ y, (∀ j ∈ J, SignType.sign (l j y) = σ j) → ∀ i, SignType.sign (l i y) = σ i) :
    g ∈ J ↔ IsWall l σ g := by
  classical
  have hσ := ne_zero_of_mem_regions h
  constructor
  · intro hg
    have := Fintype.ofFinite J
    obtain ⟨x, hx, rfl⟩ := id h
    obtain ⟨u, hu⟩ := exists_dual_vectors hli (Pi.single ⟨g, hg⟩ 1)
    have hug : l g u = 1 := by simpa using hu ⟨g, hg⟩
    have huj : ∀ j ∈ J, j ≠ g → l j u = 0 := fun j hj hjg => by
      have := hu ⟨j, hj⟩
      rwa [Pi.single_eq_of_ne fun h => hjg (congrArg Subtype.val h)] at this
    have h0 : l g (x - l g x • u) = 0 := by
      rw [map_sub, map_smul, hug, smul_eq_mul, mul_one, sub_self]
    refine ⟨x - l g x • u, h0, fun i hi => ?_⟩
    -- the points `x - l g x • u + t • l g x • u` for `t > 0` lie in the region
    have h1 : ∀ t : K, 0 < t →
        SignType.sign (l i (x - l g x • u) + t * (l g x * l i u)) = SignType.sign (l i x) := by
      intro t ht
      have := hJ (x - l g x • u + (t * l g x) • u) (fun j hj => by
        by_cases hjg : j = g
        · subst hjg
          rw [map_add, h0, zero_add, map_smul, hug, smul_eq_mul, mul_one, sign_mul, sign_pos ht,
            one_mul]
          rfl
        · rw [map_add, map_sub, map_smul, map_smul, huj j hj hjg, smul_zero, smul_zero, sub_zero,
            add_zero]
          rfl) i
      rw [map_add, map_smul, smul_eq_mul, mul_assoc] at this
      exact this
    -- the form `l i` is not zero at the point of the wall
    have hne : l i (x - l g x • u) ≠ 0 := by
      intro hi0
      let b : J → V →ₗ[K] K := fun j => (SignType.sign (l j x) : K) • l j
      have hsx : ∀ (a c : K), a ≠ 0 → (0 < (SignType.sign a : K) * c ↔
          SignType.sign c = SignType.sign a) := by
        intro a c ha
        rcases ha.lt_or_gt with h | h
        · rw [sign_neg h, SignType.coe_neg_one, neg_one_mul, neg_pos, sign_eq_neg_one_iff]
        · rw [sign_pos h, SignType.coe_one, one_mul, sign_eq_one_iff]
      have hcoe : ∀ a : K, a ≠ 0 → (SignType.sign a : K) ≠ 0 := by
        intro a ha
        rcases ha.lt_or_gt with h | h
        · rw [sign_neg h, SignType.coe_neg_one]
          exact neg_ne_zero.2 one_ne_zero
        · rw [sign_pos h, SignType.coe_one]
          exact one_ne_zero
      have hbli : LinearIndependent K b := by
        have := hli.linearIndependent.units_smul
          (w := fun j : J => Units.mk0 _ (hcoe _ (hx j)))
        exact this
      obtain ⟨c, hc, hci⟩ := exists_nonneg_combination hbli
        (f := (SignType.sign (l i x) : K) • l i) fun y hy =>
          (hsx _ _ (hx i)).2 (hJ y (fun j hj => (hsx _ _ (hx j)).1 (hy ⟨j, hj⟩)) i)
      have h2 : ∀ j : J, j ≠ ⟨g, hg⟩ → c j = 0 := by
        have h3 := hci (x - l g x • u)
        rw [LinearMap.smul_apply, hi0, smul_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg] at h3
        · intro j hj
          have hjg : (j : ι) ≠ g := fun h => hj (Subtype.ext h)
          refine (mul_eq_zero.1 (h3 j (Finset.mem_univ j))).resolve_right ?_
          rw [LinearMap.smul_apply, map_sub, map_smul, huj j j.2 hjg, smul_zero, sub_zero]
          exact smul_ne_zero (hcoe _ (hx j)) (hx j)
        · intro j _
          refine mul_nonneg (hc j) ?_
          by_cases hjg : (j : ι) = g
          · rw [LinearMap.smul_apply, show l j = l g by rw [hjg], h0, smul_zero]
          · rw [LinearMap.smul_apply, map_sub, map_smul, huj j j.2 hjg, smul_zero, sub_zero]
            exact ((hsx _ _ (hx j)).2 rfl).le
      refine hi (Submodule.mem_span_singleton.2
        ⟨(SignType.sign (l i x) : K)⁻¹ * (c ⟨g, hg⟩ * (SignType.sign (l g x) : K)),
          LinearMap.ext fun y => ?_⟩)
      have h3 := hci y
      rw [Finset.sum_eq_single ⟨g, hg⟩ (fun j _ hj => by rw [h2 j hj, zero_mul])
        (fun h' => absurd (Finset.mem_univ _) h'), LinearMap.smul_apply, smul_eq_mul] at h3
      have h4 : (b ⟨g, hg⟩) y = (SignType.sign (l g x) : K) * l g y := rfl
      rw [h4] at h3
      rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← h3]
      exact inv_mul_cancel_left₀ (hcoe _ (hx i)) _
    obtain ⟨ε, hε, h2⟩ := exists_pos_sign_add hne (l g x * l i u)
    rw [← h2 ε (abs_of_pos hε).le, h1 ε hε]
    rfl
  · rintro ⟨y, h0, hy⟩
    by_contra hg
    have h1 := hJ y (fun j hj => hy j ((hs g).2 j fun h => hg (h ▸ hj))) g
    rw [h0, sign_zero] at h1
    exact hσ g h1.symm

end Walls

/-! ### Simplicial regions are cones over bases -/

section Bases

/-- **Simplicial regions are simplicial cones.** In an arrangement whose hyperplanes have only the
origin in common, a region is simplicial if and only if it is the set of all positive combinations
of the vectors of some basis of the space. -/
theorem isSimplicialRegion_iff_exists_basis [FiniteDimensional K V] (hl : HasTrivialKernel l)
    (h0 : ∀ i, l i ≠ 0) (hσ : σ ∈ regions (centralForms l)) :
    IsSimplicialRegion l σ ↔ ∃ b : Basis (Fin (finrank K V)) K V,
      ∀ x, (∀ i, SignType.sign (l i x) = σ i) ↔ ∀ k, 0 < b.repr x k := by
  classical
  constructor
  · rintro ⟨-, J, hJ, h⟩
    have hfin : Finite J := hJ.finite
    have := Fintype.ofFinite J
    have hσ0 : ∀ i, (σ i : K) * σ i = 1 := fun i => by
      rcases SignType.trichotomy (σ i) with h1 | h1 | h1
      · rw [h1]
        norm_num
      · exact absurd h1 (ne_zero_of_mem_regions hσ i)
      · rw [h1]
        norm_num
    let f : V →ₗ[K] J → K := LinearMap.pi fun j : J => (σ j : K) • l j
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine hl x (eq_zero_of_forall hσ h fun j hj => ?_)
      have h1 : (σ j : K) * l j x = 0 := congrFun hx ⟨j, hj⟩
      linear_combination (σ j : K) * h1 - l j x * hσ0 j
    have hsurj : Function.Surjective f := fun c => by
      obtain ⟨x, hx⟩ := exists_dual_vectors hJ fun j => (σ j : K) * c j
      refine ⟨x, funext fun j => ?_⟩
      have h1 : l j x = (σ j : K) * c j := hx j
      change (σ j : K) * l j x = c j
      rw [h1]
      linear_combination c j * hσ0 j
    let b := Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)
    have hcard : Fintype.card J = finrank K V := (finrank_eq_card_basis b).symm
    let e : J ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq hcard
    refine ⟨b.reindex e, fun x => ?_⟩
    have h1 : ∀ j : J, b.repr x j = (σ j : K) * l j x := fun j => rfl
    have h2 : ∀ j : J, 0 < (σ j : K) * l j x ↔ SignType.sign (l j x) = σ j := fun j => by
      rcases SignType.trichotomy (σ j) with h3 | h3 | h3
      · rw [h3, SignType.coe_neg_one, neg_one_mul, neg_pos, sign_eq_neg_one_iff]
      · exact absurd h3 (ne_zero_of_mem_regions hσ j)
      · rw [h3, SignType.coe_one, one_mul, sign_eq_one_iff]
    constructor
    · intro hx k
      rw [Basis.repr_reindex_apply, h1, h2]
      exact hx _
    · refine fun hx => h x fun j hj => (h2 ⟨j, hj⟩).1 ?_
      have h3 := hx (e ⟨j, hj⟩)
      rwa [Basis.repr_reindex_apply, Equiv.symm_apply_apply, h1] at h3
  · rintro ⟨b, hb⟩
    have hpos : ∀ c : Fin (finrank K V) → K, (∀ k, 0 < c k) → ∀ i,
        SignType.sign (l i (∑ k, c k • b k)) = σ i := fun c hc =>
      (hb _).2 fun k => by rw [b.repr_sum_self]; exact hc k
    have hsum : ∀ i, SignType.sign (l i (∑ k, b k)) = σ i := fun i => by
      simpa using hpos (fun _ => 1) (fun _ => zero_lt_one) i
    have key : ∀ i m, 0 ≤ (σ i : K) * l i (b m) := by
      intro i m
      by_contra! hneg
      have h1 : ∀ c : Fin (finrank K V) → K, (∀ k, 0 < c k) →
          0 < (σ i : K) * l i (∑ k, c k • b k) := fun c hc => by
        have h2 := hpos c hc i
        rcases SignType.trichotomy (σ i) with h3 | h3 | h3
        · rw [h3, sign_eq_neg_one_iff] at h2
          rw [h3, SignType.coe_neg_one, neg_one_mul, neg_pos]
          exact h2
        · exact absurd h3 (ne_zero_of_mem_regions hσ i)
        · rw [h3, sign_eq_one_iff] at h2
          rwa [h3, SignType.coe_one, one_mul]
      set u := (σ i : K) * l i (∑ k, b k) with hu
      have hu0 : 0 < u := by
        have h2 := h1 (fun _ => 1) fun _ => zero_lt_one
        simp only [one_smul] at h2
        exact h2
      set w := (σ i : K) * l i (b m) with hw
      have ht : 0 < u / -w := div_pos hu0 (neg_pos.2 hneg)
      have h3 := h1 (fun k => 1 + if k = m then u / -w else 0) fun k => by
        split_ifs
        · linarith
        · linarith [zero_lt_one (α := K)]
      have h4 : ∑ k, (1 + if k = m then u / -w else 0) • b k = ∑ k, b k + (u / -w) • b m := by
        simp only [add_smul, one_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h4, map_add, map_smul, smul_eq_mul, mul_add, ← hu, mul_left_comm, ← hw, div_neg,
        neg_mul, div_mul_cancel₀ _ hneg.ne, add_neg_cancel] at h3
      exact h3.false
    have hcone : IsSimplicialCone l b := by
      refine ⟨fun i => ?_, fun k => ?_⟩
      · rcases SignType.trichotomy (σ i) with h3 | h3 | h3
        · exact Or.inr fun k => by simpa [h3] using key i k
        · exact absurd h3 (ne_zero_of_mem_regions hσ i)
        · exact Or.inl fun k => by simpa [h3] using key i k
      · -- the point on the facet opposite to `b k` does not lie in the region
        have h1 : ¬∀ i, SignType.sign (l i (∑ m, (if m = k then (0 : K) else 1) • b m)) = σ i :=
          fun h => by
            have h2 := (hb _).1 h k
            rw [b.repr_sum_self, ite_eq_left rfl] at h2
            exact h2.false
        push Not at h1
        obtain ⟨i, hi⟩ := h1
        have h2 : (σ i : K) * l i (∑ m, (if m = k then (0 : K) else 1) • b m) =
            ∑ m, (if m = k then (0 : K) else 1) * ((σ i : K) * l i (b m)) := by
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
        have hterm : ∀ m ∈ Finset.univ, 0 ≤ (if m = k then (0 : K) else 1) *
            ((σ i : K) * l i (b m)) := fun m _ => mul_nonneg (by split_ifs <;> simp) (key i m)
        have h3 : ∑ m, (if m = k then (0 : K) else 1) * ((σ i : K) * l i (b m)) = 0 := by
          by_contra hne
          have h4 := (Finset.sum_nonneg hterm).lt_of_ne' hne
          rw [← h2] at h4
          refine hi ?_
          rcases SignType.trichotomy (σ i) with h5 | h5 | h5
          · rw [h5, SignType.coe_neg_one, neg_one_mul, neg_pos] at h4
            rw [h5, sign_eq_neg_one_iff]
            exact h4
          · exact absurd h5 (ne_zero_of_mem_regions hσ i)
          · rw [h5, SignType.coe_one, one_mul] at h4
            rw [h5, sign_eq_one_iff]
            exact h4
        have hσi : (σ i : K) ≠ 0 := fun h5 => by
          rcases SignType.trichotomy (σ i) with h6 | h6 | h6
          · norm_num [h6] at h5
          · exact ne_zero_of_mem_regions hσ i h6
          · norm_num [h6] at h5
        have h4 : ∀ m, m ≠ k → l i (b m) = 0 := fun m hm => by
          have h5 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h3 m (Finset.mem_univ m)
          rw [ite_eq_right hm, one_mul] at h5
          exact (mul_eq_zero.1 h5).resolve_left hσi
        refine ⟨i, fun h5 => h0 i (b.ext fun m => ?_), h4⟩
        by_cases hm : m = k
        · rw [hm, h5, LinearMap.zero_apply]
        · rw [h4 m hm, LinearMap.zero_apply]
    have h1 := hcone.isSimplicialRegion (Fintype.card_fin _) h0
    rwa [show coneSigns l b = σ from funext hsum] at h1

end Bases

end TopComb.AffineArrangement
