module

public import TopComb.AdditiveInvariant.PointedClassesLie.BoundedComplexes

/-!
# Mapping telescopes and dominated `G`-spaces

For a `G`-map `g : E → E` the mapping torus is the homotopy coequalizer of the identity and `g`.

* `HoCoeq.torus_comp`: the mapping tori of `v u` and `u v` are homotopy equivalent, for `G`-maps
  `u : E → E'` and `v : E' → E`.
* `HoCoeq.gHomotopyEquivalent_shift`: the mapping torus of the shift `(n, x) ↦ (n + 1, x)` of
  `ℕ × X` is homotopy equivalent to `X`.
* `IsBoundedlyDominated.exists_gHomotopyEquivalent`: a `G`-space which is dominated by a
  finite-dimensional `G`-complex with finitely many orbit types has the `G`-homotopy type of such a
  complex, the mapping telescope of `i r : K → K`. The dimension increases by at most one.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval NNReal

namespace TopComb

universe u v

/-- The inclusion of the `n`-th copy of `X` in the disjoint union of countably many copies. -/
theorem continuous_natCopy {X : Type*} [TopologicalSpace X] (n : ℕ) :
    Continuous fun x : X ↦ (⟨n, x⟩ : Σ _ : ℕ, X) := @continuous_sigmaMk ℕ (fun _ ↦ X) _ n

namespace HoCoeq

variable {G : Type v} [Group G] {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [MulAction G E] [MulAction G E']

/-- The self-map of the mapping torus of `g` induced by `g` is homotopic to the identity. -/
theorem isGHomotopic_torus (g : GMap G E E) {φ : C(HoCoeq GMap.id g, HoCoeq GMap.id g)}
    (he : ∀ x, φ ((base GMap.id g).1 x) = (base GMap.id g).1 (g.1 x))
    (hc : ∀ t x, φ (cyl GMap.id g (t, x)) = cyl GMap.id g (t, g.1 x)) :
    IsGHomotopic G φ (ContinuousMap.id _) := by
  let c : I × (I × E) → HoCoeq GMap.id g := fun p ↦
    if (p.1 : ℝ) + p.2.1 ≤ 1 then cyl GMap.id g (toI (p.1 + p.2.1), p.2.2)
      else cyl GMap.id g (toI (p.1 + p.2.1 - 1), g.1 p.2.2)
  have h1 (u t : I) (x : E) (h : 1 ≤ (u : ℝ) + t) :
      c (u, (t, x)) = cyl GMap.id g (toI (u + t - 1), g.1 x) := by
    rcases h.eq_or_lt with h | h
    · refine (ite_eq_left h.symm.le).trans ?_
      rw [← h, toI_of_one_le le_rfl, toI_of_le_zero (by norm_num), cyl_one, cyl_zero]
      rfl
    · exact ite_eq_right h.not_ge
  have hcc : Continuous c := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    rintro ⟨u, t, x⟩ (h : (u : ℝ) + t = 1)
    change cyl GMap.id g (toI (u + t), x) = cyl GMap.id g (toI (u + t - 1), g.1 x)
    rw [h, toI_of_one_le le_rfl, toI_of_le_zero (by norm_num), cyl_one, cyl_zero]
    rfl
  refine IsGHomotopic.symm (isGHomotopic (fun p ↦ cyl GMap.id g p) c (by fun_prop) hcc
    (fun u x ↦ ?_) (fun u x ↦ ?_) (cyl_smul _ _) (fun h u t x ↦ ?_) (fun x ↦ ?_) (fun p ↦ ?_)
    (fun x ↦ ?_) fun p ↦ ?_)
  · refine (ite_eq_left (by simpa using u.2.2)).trans ?_
    simp
    rfl
  · rw [h1 u 1 x (by simpa using u.2.1)]
    simp
  · simp only [c, g.2]
    split_ifs <;> rfl
  · exact (cyl_zero _ _ x).symm
  · obtain ⟨t, x⟩ := p
    refine Eq.symm ((ite_eq_left (by simpa using t.2.2)).trans ?_)
    simp
  · rw [he, cyl_one]
  · obtain ⟨t, x⟩ := p
    rw [hc, h1 1 t x (by simpa using t.2.1)]
    simp

/-- The mapping tori of `v u` and of `u v` are homotopy equivalent. -/
theorem torus_comp (u : GMap G E E') (v : GMap G E' E) :
    GHomotopyEquivalent G (HoCoeq GMap.id (v.comp u)) (HoCoeq GMap.id (u.comp v)) := by
  have key {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [MulAction G E]
      [MulAction G E'] (u : GMap G E E') (v : GMap G E' E) :
      ∃ F : GMap G (HoCoeq GMap.id (v.comp u)) (HoCoeq GMap.id (u.comp v)),
        (∀ x, F.1 ((base _ _).1 x) = (base _ _).1 (u.1 x)) ∧
        ∀ t x, F.1 (cyl _ _ (t, x)) = cyl _ _ (t, u.1 x) := by
    obtain ⟨F, h1, h2⟩ := exists_map (f₀ := GMap.id) (f₁ := v.comp u)
      ((base GMap.id (u.comp v)).comp u) (fun p ↦ cyl GMap.id (u.comp v) (p.1, u.1 p.2))
      (by fun_prop) (fun x ↦ cyl_zero _ _ _) (fun x ↦ cyl_one _ _ _)
      (fun g t x ↦ by simp only [u.2]; rfl)
    exact ⟨F, h1, fun t x ↦ h2 (t, x)⟩
  obtain ⟨U, hU, hU'⟩ := key u v
  obtain ⟨V, hV, hV'⟩ := key v u
  refine ⟨U, V, isGHomotopic_torus _ (fun x ↦ ?_) fun t x ↦ ?_,
    isGHomotopic_torus _ (fun x ↦ ?_) fun t x ↦ ?_⟩
  · exact (congrArg V.1 (hU x)).trans (hV _)
  · exact (congrArg V.1 (hU' t x)).trans (hV' t _)
  · exact (congrArg U.1 (hV x)).trans (hU _)
  · exact (congrArg U.1 (hV' t x)).trans (hU' t _)

/-! ### The shift -/

variable (G) (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- The shift `(n, x) ↦ (n + 1, x)` of the disjoint union of countably many copies of `X`. -/
def shift : GMap G (Σ _ : ℕ, X) (Σ _ : ℕ, X) :=
  ⟨⟨fun p ↦ ⟨p.1 + 1, p.2⟩, continuous_sigma fun n ↦ continuous_natCopy (n + 1)⟩, fun _ _ ↦ rfl⟩

/-- The point `(s, x)` of the telescope `[0, ∞) × X`. -/
def shiftPoint (p : ℝ≥0 × X) : HoCoeq (GMap.id (G := G)) (shift G X) :=
  cyl _ _ (toI (p.1 - (⌊p.1⌋₊ : ℝ)), ⟨⌊p.1⌋₊, p.2⟩)

variable {X}

/-- The formula for the shifted points on the interval from `n` to `n + 1`. -/
theorem shiftPoint_eq {n : ℕ} {s : ℝ≥0} (h : (n : ℝ≥0) ≤ s) (h' : s ≤ n + 1) (x : X) :
    shiftPoint G X (s, x) = cyl _ _ (toI (s - (n : ℝ)), ⟨n, x⟩) := by
  rcases h'.eq_or_lt with rfl | h'
  · have h1 : ⌊(n : ℝ≥0) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
    simp only [shiftPoint, h1]
    rw [toI_of_le_zero (by push_cast; simp), toI_of_one_le (by push_cast; simp), cyl_zero, cyl_one]
    rfl
  · have h1 : ⌊s⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨h, h'⟩
    simp only [shiftPoint, h1]

/-- The shift of the points is continuous. -/
theorem continuous_shiftPoint : Continuous (shiftPoint G X) := by
  have hl : LocallyFinite fun n : ℕ ↦ {p : ℝ≥0 × X | (n : ℝ≥0) ≤ p.1 ∧ p.1 ≤ n + 1} := by
    intro p
    obtain ⟨m, hm⟩ := exists_nat_gt p.1
    refine ⟨{q | q.1 < m}, (isOpen_lt continuous_fst continuous_const).mem_nhds hm,
      (finite_lt_nat m).subset ?_⟩
    rintro n ⟨q, ⟨h1, -⟩, h2⟩
    exact_mod_cast h1.trans_lt h2
  refine hl.continuous (eq_univ_of_forall fun p ↦ mem_iUnion.2
    ⟨⌊p.1⌋₊, Nat.floor_le zero_le, (Nat.lt_floor_add_one _).le⟩)
    (fun n ↦ (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)) fun n ↦ ?_
  have hs : Continuous fun x : X ↦ (⟨n, x⟩ : Σ _ : ℕ, X) := continuous_natCopy n
  refine ContinuousOn.congr (f := fun p ↦ cyl _ _ (toI (p.1 - (n : ℝ)), ⟨n, p.2⟩))
    ((continuous_cyl _ _).comp (Continuous.prodMk (by fun_prop)
      (hs.comp continuous_snd))).continuousOn ?_
  rintro ⟨s, x⟩ ⟨h, h'⟩
  exact shiftPoint_eq G h h' x

/-- The shift of the points is equivariant. -/
theorem shiftPoint_smul (g : G) (s : ℝ≥0) (x : X) :
    shiftPoint G X (s, g • x) = g • shiftPoint G X (s, x) := rfl

/-- The time `(1 - u) (n + t)` in the contraction of `[0, ∞)`. -/
def contractTime (u t : I) (n : ℕ) : ℝ≥0 := ⟨σ u, (σ u).2.1⟩ * (n + ⟨t, t.2.1⟩)

/-- The time function of the contraction is continuous. -/
theorem continuous_contractTime (n : ℕ) :
    Continuous fun p : I × I ↦ contractTime p.1 p.2 n :=
  Continuous.mul (Continuous.subtype_mk (by fun_prop) _)
    (continuous_const.add (Continuous.subtype_mk (by fun_prop) _))

/-- The time functions on neighbouring intervals agree at the common end. -/
theorem contractTime_one (u : I) (n : ℕ) : contractTime u 1 n = contractTime u 0 (n + 1) :=
  NNReal.eq (show (1 - (u : ℝ)) * ((n : ℝ) + 1) = (1 - u) * (((n + 1 : ℕ) : ℝ) + 0) by
    push_cast; ring)

/-- At the parameter `0` the time function on the interval of `n` is `n + t`. -/
theorem contractTime_zero (t : I) (n : ℕ) : contractTime 0 t n = n + ⟨t, t.2.1⟩ :=
  NNReal.eq (show (1 - (0 : ℝ)) * ((n : ℝ) + t) = n + t by ring)

/-- At the parameter `0` the time function has the value `n` at the beginning of the interval of
`n`. -/
theorem contractTime_zero_zero (n : ℕ) : contractTime 0 0 n = n :=
  NNReal.eq (show (1 - (0 : ℝ)) * ((n : ℝ) + 0) = n by ring)

/-- The time function at the parameter `1` vanishes. -/
theorem contractTime_one_left (t : I) (n : ℕ) : contractTime 1 t n = 0 :=
  NNReal.eq (show (1 - (1 : ℝ)) * ((n : ℝ) + t) = 0 by ring)

/-- At the parameter `0` the points of the telescope are not moved. -/
theorem shiftPoint_contractTime_zero (t : I) (n : ℕ) (x : X) :
    shiftPoint G X (contractTime 0 t n, x) = cyl _ _ (t, ⟨n, x⟩) := by
  have h : ((contractTime 0 t n : ℝ≥0) : ℝ) = n + t := by
    rw [contractTime_zero]
    rfl
  rw [shiftPoint_eq G (n := n) (NNReal.coe_le_coe.1 (by rw [h]; simpa using t.2.1))
    (NNReal.coe_le_coe.1 (by rw [h]; simpa using t.2.2)) x, h, add_sub_cancel_left, toI_coe]

attribute [local irreducible] contractTime shiftPoint

variable (X)

/-- The mapping torus of the shift of `ℕ × X` is homotopy equivalent to `X`. -/
theorem gHomotopyEquivalent_shift :
    GHomotopyEquivalent G X (HoCoeq (GMap.id (G := G)) (shift G X)) := by
  let pr : GMap G (Σ _ : ℕ, X) X := ⟨⟨fun p ↦ p.2, continuous_sigma fun _ ↦ continuous_id⟩,
    fun _ _ ↦ rfl⟩
  obtain ⟨P, hP, hP'⟩ := exists_map (f₀ := GMap.id (G := G)) (f₁ := shift G X) pr
    (fun p ↦ pr.1 p.2) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  let s₀ : GMap G X (Σ _ : ℕ, X) := ⟨⟨fun x ↦ ⟨0, x⟩, continuous_natCopy 0⟩, fun _ _ ↦ rfl⟩
  have hb (n : ℕ) (x : X) : shiftPoint G X (n, x) = (base _ _).1 ⟨n, x⟩ := by
    rw [shiftPoint_eq G le_rfl (by simp) x, toI_of_le_zero (by simp), cyl_zero]
    rfl
  have hG (g : G) (s : ℝ≥0) (x : X) : shiftPoint G X (s, g • x) = g • shiftPoint G X (s, x) :=
    shiftPoint_smul G g s x
  refine ⟨(base _ _).comp s₀, P, ⟨ContinuousMap.snd, fun _ _ _ ↦ rfl, fun x ↦ (hP ⟨0, x⟩).symm,
    fun _ ↦ rfl⟩, ?_⟩
  have he : Continuous fun p : I × (Σ _ : ℕ, X) ↦
      shiftPoint G X (contractTime p.1 0 p.2.1, p.2.2) :=
    continuous_prod_sigma_iff.2 fun n ↦ (continuous_shiftPoint G).comp
      (((continuous_contractTime n).comp
        (by fun_prop : Continuous fun p : I × X ↦ (p.1, (0 : I)))).prodMk continuous_snd)
  have hc : Continuous fun p : I × (I × Σ _ : ℕ, X) ↦
      shiftPoint G X (contractTime p.1 p.2.1 p.2.2.1, p.2.2.2) := by
    have h : Continuous fun p : (I × I) × (Σ _ : ℕ, X) ↦
        shiftPoint G X (contractTime p.1.1 p.1.2 p.2.1, p.2.2) :=
      continuous_prod_sigma_iff.2 fun n ↦ (continuous_shiftPoint G).comp
        (((continuous_contractTime n).comp continuous_fst).prodMk continuous_snd)
    exact h.comp (by fun_prop : Continuous fun p : I × (I × Σ _ : ℕ, X) ↦ ((p.1, p.2.1), p.2.2))
  have h₀ (u : I) (x : Σ _ : ℕ, X) : shiftPoint G X (contractTime u 0 x.1, x.2) =
      shiftPoint G X (contractTime u 0 ((GMap.id (G := G)).1 x).1, x.2) := rfl
  have h₁ (u : I) (x : Σ _ : ℕ, X) : shiftPoint G X (contractTime u 1 x.1, x.2) =
      shiftPoint G X (contractTime u 0 (x.1 + 1), x.2) := by rw [contractTime_one]
  refine IsGHomotopic.symm (isGHomotopic
    (fun p : I × (Σ _ : ℕ, X) ↦ shiftPoint G X (contractTime p.1 0 p.2.1, p.2.2))
    (fun p : I × (I × Σ _ : ℕ, X) ↦ shiftPoint G X (contractTime p.1 p.2.1 p.2.2.1, p.2.2.2))
    he hc h₀ h₁ (fun g u x ↦ hG g (contractTime u 0 x.1) x.2)
    (fun g u t x ↦ hG g (contractTime u t x.1) x.2) (fun x ↦ ?_) (fun p ↦ ?_) (fun x ↦ ?_)
      fun p ↦ ?_)
  · obtain ⟨n, x⟩ := x
    change _ = shiftPoint G X (contractTime 0 0 n, x)
    rw [contractTime_zero_zero]
    exact (hb n x).symm
  · obtain ⟨t, n, x⟩ := p
    change cyl _ _ (t, (⟨n, x⟩ : Σ _ : ℕ, X)) = shiftPoint G X (contractTime 0 t n, x)
    exact (shiftPoint_contractTime_zero G t n x).symm
  · change (base _ _).1 (s₀.1 (P.1 _)) = shiftPoint G X (contractTime 1 0 x.1, x.2)
    rw [hP, contractTime_one_left]
    exact (hb 0 x.2).symm.trans (by rw [Nat.cast_zero])
  · change (base _ _).1 (s₀.1 (P.1 _)) = shiftPoint G X (contractTime 1 p.1 p.2.1, p.2.2)
    rw [hP', contractTime_one_left]
    exact (hb 0 p.2.2).symm.trans (by rw [Nat.cast_zero])

end HoCoeq

/-! ### Dominated spaces -/

/-- **Dominated spaces.** Let `G` be a locally compact group. A `G`-space which is dominated by a
finite-dimensional `G`-complex with finitely many orbit types has the `G`-homotopy type of a
finite-dimensional `G`-complex with finitely many orbit types. -/
theorem IsBoundedlyDominated.exists_gHomotopyEquivalent {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]
    (h : IsBoundedlyDominated G X) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E), IsBoundedGComplex G E ∧
      GHomotopyEquivalent G X E := by
  obtain ⟨K, _, _, hK, i, r, F, hFG, hF0, hF1⟩ := h
  let u : GMap G (Σ _ : ℕ, K) (Σ _ : ℕ, X) := ⟨⟨fun p ↦ ⟨p.1, r.1 p.2⟩,
    continuous_sigma fun n ↦ (continuous_natCopy n).comp r.1.continuous⟩,
    fun g p ↦ congrArg (Sigma.mk p.1) (r.2 g p.2)⟩
  let v : GMap G (Σ _ : ℕ, X) (Σ _ : ℕ, K) := ⟨⟨fun p ↦ ⟨p.1 + 1, i.1 p.2⟩,
    continuous_sigma fun n ↦ (continuous_natCopy (n + 1)).comp i.1.continuous⟩,
    fun g p ↦ congrArg (Sigma.mk (p.1 + 1)) (i.2 g p.2)⟩
  have h1 : IsGHomotopic G (u.comp v).1 (HoCoeq.shift G X).1 :=
    ⟨⟨fun p ↦ ⟨p.2.1 + 1, F (p.1, p.2.2)⟩, continuous_prod_sigma_iff.2 fun n ↦
      (continuous_natCopy (n + 1)).comp F.continuous⟩,
      fun g t p ↦ congrArg (Sigma.mk (p.1 + 1)) (hFG g t p.2),
      fun p ↦ congrArg (Sigma.mk (p.1 + 1)) (hF0 p.2),
      fun p ↦ congrArg (Sigma.mk (p.1 + 1)) (hF1 p.2)⟩
  have hS : IsBoundedGComplex G (Σ _ : ℕ, K) :=
    IsBoundedGComplex.sigma (C := Unit) (fun _ ↦ hK) fun _ ↦ ()
  obtain ⟨g₀, g₁, h₀, h₁, hC⟩ := hS.hoCoeq hS GMap.id (v.comp u)
  exact ⟨_, _, _, hC, (((HoCoeq.gHomotopyEquivalent_shift G X).trans
    (HoCoeq.gHomotopyEquivalent_of_homotopic (.refl _) h1).symm).trans
      (HoCoeq.torus_comp u v).symm).trans (HoCoeq.gHomotopyEquivalent_of_homotopic h₀ h₁)⟩

end TopComb
