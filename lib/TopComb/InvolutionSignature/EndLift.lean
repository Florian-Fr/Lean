module

public import TopComb.InvolutionSignature.EndCochains

@[expose] public section

/-!
# The isomorphism between the classes of an open set and the relative classes of the end

Let `L` be an open subset of `M` and `R₀ < R₁ < R`. A class `x ∈ Hʲ(L; k)`, `j ≥ 1`, is represented
by a cochain `ξ` of `M` that is a cocycle on `L`, and the coboundary of the product of `ξ` with the
function that is `1` below `R₁` and zero elsewhere represents a class of `M × (R₀, ∞)` relative to
the lower set of the end. This gives the isomorphism `TopComb.InvolutionSignature.endLift`.

* `TopComb.InvolutionSignature.exists_slide`: a cochain that is a cocycle on a set of the end that
  contains with a point the segment to the level `r` is, up to a coboundary, the pull-back of its
  restriction to this level;
* `TopComb.InvolutionSignature.IsEndLift`: the relation between the classes, by cochains;
* `TopComb.InvolutionSignature.endLift`: the isomorphism.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Opposite Simplicial
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M] {L : Set M} {R₀ R₁ R : ℝ}
  {j n : ℕ}

theorem coboundary_sub {X : TopCat.{0}} (φ ψ : Sing X n → k) :
    coboundary (φ - ψ) = coboundary φ - coboundary ψ := by
  ext σ
  simp [coboundary, smul_sub, Finset.sum_sub_distrib]

/-- The section of the end at the level `r`. -/
def levelMap (M : Type) [TopologicalSpace M] (r : Ioi R₀) : C(M, M × Ioi R₀) :=
  ⟨fun m ↦ (m, r), by fun_prop⟩

/-- The projection of the end to the level `r`. -/
abbrev levelProj (M : Type) [TopologicalSpace M] (r : Ioi R₀) : C(M × Ioi R₀, M × Ioi R₀) :=
  (levelMap M r).comp (endProj M R₀)

/-- The deformation of the end to the level `r`. -/
def slide (M : Type) [TopologicalSpace M] (r : Ioi R₀) :
    C(unitInterval × (M × Ioi R₀), M × Ioi R₀) where
  toFun p := (p.2.1, ⟨(1 - (p.1 : ℝ)) * p.2.2 + p.1 * r, by
    have h₁ : R₀ < p.2.2 := p.2.2.2
    have h₂ : R₀ < r := r.2
    have h₃ := p.1.2.1
    have h₄ := p.1.2.2
    rw [mem_Ioi]
    rcases h₃.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (sub_pos.2 h₂), mul_nonneg (sub_nonneg.2 h₄) (sub_pos.2 h₁).le]⟩)
  continuous_toFun := by fun_prop

/-- **Deformation to a level**: let the set `A` of the end contain with a point the segment to the
level `r`. A cochain that is a cocycle on `A` is on `A`, up to a coboundary, the pull-back of its
restriction to the level `r`. -/
theorem exists_slide (r : Ioi R₀) {A : Set (M × Ioi R₀)}
    (hA : ∀ (t : unitInterval), ∀ z ∈ A, slide M r (t, z) ∈ A)
    {α : Sing (TopCat.of (M × Ioi R₀)) (j + 1) → k}
    (hα : ∀ σ, Inside A σ → coboundary α σ = 0) :
    ∃ β : Sing (TopCat.of (M × Ioi R₀)) j → k, (∀ σ, ¬ Inside A σ → β σ = 0) ∧
      ∀ σ, Inside A σ →
        α σ - α (push (TopCat.ofHom (levelProj M r)) σ) = coboundary β σ := by
  have hs (z) : slide M r (1, z) = levelProj M r z :=
    Prod.ext rfl (Subtype.ext (by simp [slide, levelProj, levelMap]))
  let g : C(A, A) := ⟨fun z ↦ ⟨levelProj M r z, hs z ▸ hA 1 z z.2⟩, by fun_prop⟩
  let H : (ContinuousMap.id A).Homotopy g :=
    { toFun := fun p ↦ ⟨slide M r (p.1, p.2), hA p.1 _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [slide])))
      map_one_left := fun z ↦ Subtype.ext (hs z) }
  have hc : IsCocycle fun σ : Sing (TopCat.of A) (j + 1) ↦
      α (push (inclusionOf (X := TopCat.of (M × Ioi R₀)) A) σ) := fun σ ↦
    (coboundary_push _ α σ).trans (hα _ (inside_push σ))
  obtain ⟨a, ha⟩ := hc.exists_represents (k := k) (M := ModuleCat.of k k)
  have h₁ : absPull g (j + 1) a = a :=
    (LinearMap.congr_fun (absPull_eq_of_homotopy (k := k) H (j + 1)) a).symm.trans
      (absPull_id (j + 1) a)
  have h₂ := ha.push (TopCat.ofHom g)
  obtain ⟨β, hβ⟩ : ∃ β, coboundary β = _ := (h₁ ▸ h₂ : Represents _ a).isCoboundary_sub ha
  refine ⟨extendZero (inclusionOf (X := TopCat.of (M × Ioi R₀)) A) β, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · exact extendZero_of_ne _ _ _ fun τ hτ ↦ hσ (hτ ▸ inside_push τ)
  · obtain ⟨τ, rfl⟩ := hσ.exists_push
    exact ((coboundary_extendZero β τ).trans (congrFun hβ τ)).symm

/-- **The relation between the classes of `L` and the relative classes of the end.** -/
def IsEndLift (L : Set M) (R₁ R : ℝ) (x : AbsH k L j)
    (v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1)) : Prop :=
  ∃ ξ : Sing (TopCat.of M) j → k,
    Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of L)
      (fun σ ↦ ξ (push (inclusionOf (X := TopCat.of M) L) σ)) x ∧
    RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (M × Ioi R₀))
      (coboundary (cutOff R₀ R₁ ξ)) v

theorem cocycle_of_represents {ξ : Sing (TopCat.of M) j → k} {x : AbsH k L j}
    (h : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of L)
      (fun σ ↦ ξ (push (inclusionOf (X := TopCat.of M) L) σ)) x) (σ) (hσ : Inside L σ) :
    coboundary ξ σ = 0 := by
  obtain ⟨τ, rfl⟩ := hσ.exists_push
  exact (coboundary_push _ ξ τ).symm.trans (h.isCocycle τ)

theorem exists_isEndLift (h₁ : R₁ < R) (x : AbsH k L j) :
    ∃ v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1), IsEndLift L R₁ R x v := by
  obtain ⟨φ, hφ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of L) x
  have hξ : (fun σ ↦ extendZero (inclusionOf (X := TopCat.of M) L) φ
      (push (inclusionOf (X := TopCat.of M) L) σ)) = φ := funext (extendZero_inclusionOf φ)
  have h := hφ
  rw [← hξ] at h
  have hc : IsCocycle (coboundary (cutOff R₀ R₁
      (extendZero (inclusionOf (X := TopCat.of M) L) φ))) := fun σ ↦
    congrFun (coboundary_coboundary _) σ
  obtain ⟨v, hv⟩ := hc.exists_relRepresents (k := k) (M := ModuleCat.of k k)
    (vanishesOn_coboundary_cutOff (R := R) h₁ (cocycle_of_represents h))
  exact ⟨v, _, h, hv⟩

theorem IsEndLift.add {x x' : AbsH k L j}
    {v v' : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1)} (h : IsEndLift L R₁ R x v)
    (h' : IsEndLift L R₁ R x' v') : IsEndLift L R₁ R (x + x') (v + v') := by
  obtain ⟨ξ, hx, hv⟩ := h
  obtain ⟨η, hx', hv'⟩ := h'
  refine ⟨ξ + η, hx.add hx', ?_⟩
  rw [cutOff_add, coboundary_add]
  exact hv.add hv'

theorem coboundary_smul' {X : TopCat.{0}} (c : k) (φ : Sing X n → k) :
    coboundary (c • φ) = c • coboundary φ := by
  ext σ
  simp only [coboundary, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

theorem IsEndLift.smul (c : k) {x : AbsH k L j}
    {v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1)} (h : IsEndLift L R₁ R x v) :
    IsEndLift L R₁ R (c • x) (c • v) := by
  obtain ⟨ξ, hx, hv⟩ := h
  refine ⟨c • ξ, hx.smul c, ?_⟩
  rw [cutOff_smul, coboundary_smul']
  exact hv.smul c

theorem not_inside_of_above (h₁ : R₁ < R) {σ : Sing (TopCat.of (M × Ioi R₀)) n}
    (h : Inside (above M R₀ R) σ) : ¬ Inside (below M R₀ R₁ ∩ endProj M R₀ ⁻¹' L) σ := fun h' ↦ by
  have t : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
  exact lt_asymm h₁ ((h t).trans (h' t).1)

/-- The lift of zero is zero. -/
theorem IsEndLift.eq_zero (h₁ : R₁ < R) {x : AbsH k L (j + 1)}
    {v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)} (h : IsEndLift L R₁ R x v)
    (hx : x = 0) : v = 0 := by
  obtain ⟨ξ, hξ, hv⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, coboundary β = _ := hξ.eq_zero_iff.1 hx
  refine hv.eq_zero_iff.2 ⟨cutOff R₀ R₁ ξ - coboundary (cutOff R₀ R₁
    (extendZero (inclusionOf (X := TopCat.of M) L) β)), ?_, ?_⟩
  · refine vanishesOn_endLow h₁ (fun σ hb hL ↦ ?_) fun σ ha ↦ ?_
    · refine sub_eq_zero.2 ((cutOff_below ξ hb).trans
        (Eq.trans ?_ (coboundary_cutOff_below _ hb).symm))
      obtain ⟨τ, hτ⟩ := hL.exists_push
      rw [← hτ]
      exact ((coboundary_extendZero β τ).trans (congrFun hβ τ)).symm
    · exact sub_eq_zero.2 ((cutOff_above h₁ ξ ha).trans (coboundary_cutOff_above h₁ _ ha).symm)
  · rw [coboundary_sub, coboundary_coboundary, sub_zero]

/-- A cochain of the end that is a cocycle and vanishes above `R` is a coboundary. -/
theorem exists_coboundary_of_above {μ : Sing (TopCat.of (M × Ioi R₀)) (j + 1) → k}
    (hμ : ∀ σ, coboundary μ σ = 0) (ha : ∀ σ, Inside (above M R₀ R) σ → μ σ = 0) :
    ∃ β, coboundary β = μ := by
  obtain ⟨r, hr⟩ := exists_gt (max R₀ R)
  have hr' : R < r := (le_max_right _ _).trans_lt hr
  obtain ⟨β, -, hβ⟩ := exists_slide (M := M) (R₀ := R₀) (A := univ) (α := μ)
    ⟨r, (le_max_left _ _).trans_lt hr⟩ (fun _ _ _ ↦ mem_univ _) fun σ _ ↦ hμ σ
  refine ⟨β, funext fun σ ↦ (hβ σ fun _ ↦ mem_univ _).symm.trans ?_⟩
  have h : μ (push (TopCat.ofHom (levelProj M ⟨r, (le_max_left _ _).trans_lt hr⟩)) σ) = 0 :=
    ha _ fun _ ↦ hr'
  exact (congrArg (μ σ - ·) h).trans (sub_zero _)

/-- A class whose lift is zero is zero. -/
theorem IsEndLift.eq_zero_of_lift (h₀ : R₀ < R₁) (h₁ : R₁ < R) {x : AbsH k L (j + 1)}
    {v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)} (h : IsEndLift L R₁ R x v)
    (hv₀ : v = 0) : x = 0 := by
  obtain ⟨ξ, hξ, hv⟩ := h
  obtain ⟨γ, hγ, hγ'⟩ := hv.eq_zero_iff.1 hv₀
  have hγ := (vanishesOn_iff (A := endLow R₀ L R₁ R) γ).1 hγ
  obtain ⟨β, hβ⟩ := exists_coboundary_of_above (R := R) (μ := cutOff R₀ R₁ ξ - γ)
    (fun σ ↦ by rw [coboundary_sub, hγ', sub_self]; rfl)
    fun σ ha ↦ (congrArg₂ (· - ·) (cutOff_above h₁ ξ ha) (hγ σ fun t ↦ Or.inr (ha t))).trans
      (sub_zero (0 : k))
  obtain ⟨r, hr₀, hr₁⟩ := exists_between h₀
  let s : TopCat.of M ⟶ TopCat.of (M × Ioi R₀) := TopCat.ofHom (levelMap M ⟨r, hr₀⟩)
  refine hξ.eq_zero_iff.2 ⟨fun τ ↦ β (push s (push (inclusionOf (X := TopCat.of M) L) τ)),
    funext fun τ ↦ ?_⟩
  refine ((coboundary_push _ (fun τ ↦ β (push s τ)) τ).trans (coboundary_push s β _)).trans ?_
  have h₂ : cutOff R₀ R₁ ξ (push s (push (inclusionOf (X := TopCat.of M) L) τ)) =
      ξ (push (inclusionOf (X := TopCat.of M) L) τ) := cutOff_below ξ fun _ ↦ hr₁
  have h₃ := hγ (push s (push (inclusionOf (X := TopCat.of M) L) τ)) fun t ↦
    Or.inl ⟨inside_push τ t, hr₁⟩
  refine (congrFun hβ _).trans ((congrArg₂ (· - ·) h₂ h₃).trans (sub_zero _))

/-- **Every relative class of the end is a lift.** -/
theorem exists_isEndLift_of_lift (h₀ : R₀ < R₁) (h₁ : R₁ < R)
    (v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)) :
    ∃ x : AbsH k L (j + 1), IsEndLift L R₁ R x v := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k)
    (X := TopCat.of (M × Ioi R₀)) v
  have hφ₀ := (vanishesOn_iff (A := endLow R₀ L R₁ R) φ).1 hφ.vanishesOn
  have hφa (σ) (h : Inside (above M R₀ R) σ) : φ σ = 0 := hφ₀ σ fun t ↦ Or.inr (h t)
  obtain ⟨α₀, hα₀⟩ := exists_coboundary_of_above hφ.isCocycle hφa
  have hmono (a b c : ℝ) (t : unitInterval) (ha : c < a) (hb : c < b) :
      c < (1 - (t : ℝ)) * a + t * b := by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 t.2.2) (sub_pos.2 ha).le]
  obtain ⟨r, hr₀, hr⟩ : ∃ r, R₀ < r ∧ R < r := by
    obtain ⟨r, hr⟩ := exists_gt (max R₀ R)
    exact ⟨r, (le_max_left _ _).trans_lt hr, (le_max_right _ _).trans_lt hr⟩
  obtain ⟨β₁, -, hβ₁⟩ := exists_slide (M := M) (A := above M R₀ R) (α := α₀) ⟨r, hr₀⟩
    (fun t z hz ↦ hmono _ _ _ t hz hr) fun σ hσ ↦ (congrFun hα₀ σ).trans (hφa σ hσ)
  let p := TopCat.ofHom (levelProj M ⟨r, hr₀⟩)
  let α₁ := α₀ - (fun σ ↦ α₀ (push p σ)) - coboundary β₁
  have hα₁ : coboundary α₁ = φ := by
    funext σ
    rw [coboundary_sub, coboundary_coboundary, sub_zero, coboundary_sub, hα₀]
    refine (congrArg (φ σ - ·) ((coboundary_push p α₀ σ).trans ?_)).trans (sub_zero _)
    exact (congrFun hα₀ _).trans (hφa _ fun _ ↦ hr)
  have hα₁a (σ) (h : Inside (above M R₀ R) σ) : α₁ σ = 0 := sub_eq_zero.2 (hβ₁ σ h)
  obtain ⟨s, hs₀, hs₁⟩ := exists_between h₀
  have hA (σ) (h : Inside (below M R₀ R₁ ∩ endProj M R₀ ⁻¹' L) σ) : φ σ = 0 :=
    hφ₀ σ fun t ↦ Or.inl ⟨(h t).2, (h t).1⟩
  obtain ⟨β₂, hβ₂', hβ₂⟩ := exists_slide (M := M) (A := below M R₀ R₁ ∩ endProj M R₀ ⁻¹' L)
    (α := α₁) ⟨s, hs₀⟩ (fun t z hz ↦ ⟨neg_lt_neg_iff.1 ((hmono _ _ _ t (neg_lt_neg hz.1)
      (neg_lt_neg hs₁)).trans_eq (by simp only [slide, ContinuousMap.coe_mk]; ring)), hz.2⟩)
    fun σ hσ ↦ (congrFun hα₁ σ).trans (hA σ hσ)
  let i : TopCat.of M ⟶ TopCat.of (M × Ioi R₀) := TopCat.ofHom (levelMap M ⟨s, hs₀⟩)
  let ξ : Sing (TopCat.of M) (j + 1) → k := fun σ ↦ α₁ (push i σ)
  have hξ (σ) (h : Inside L σ) : coboundary ξ σ = 0 :=
    (coboundary_push i α₁ σ).trans ((congrFun hα₁ _).trans (hA _ fun t ↦ ⟨hs₁, h t⟩))
  have hc : IsCocycle fun σ : Sing (TopCat.of L) (j + 1) ↦
      ξ (push (inclusionOf (X := TopCat.of M) L) σ) := fun σ ↦
    (coboundary_push _ ξ σ).trans (hξ _ (inside_push σ))
  obtain ⟨x, hx⟩ := hc.exists_represents (k := k) (M := ModuleCat.of k k)
  refine ⟨x, ξ, hx, ?_⟩
  have hc' : IsCocycle (coboundary (cutOff R₀ R₁ ξ)) := fun σ ↦
    congrFun (coboundary_coboundary _) σ
  obtain ⟨w, hw⟩ := hc'.exists_relRepresents (k := k) (M := ModuleCat.of k k)
    (vanishesOn_coboundary_cutOff (R := R) h₁ hξ)
  suffices v = w by rwa [this]
  have h₂ := hφ.add (hw.smul (-1))
  refine sub_eq_zero.1 (Eq.trans (by rw [neg_one_smul, sub_eq_add_neg]) (h₂.eq_zero_iff.2
    ⟨α₁ - coboundary β₂ - cutOff R₀ R₁ ξ, ?_, ?_⟩))
  · refine vanishesOn_endLow h₁ (fun σ hb hL ↦ ?_) fun σ ha ↦ ?_
    · have h₃ := hβ₂ σ fun t ↦ ⟨hb t, hL t⟩
      refine sub_eq_zero.2 (Eq.trans ?_ (cutOff_below ξ hb).symm)
      exact (congrArg (α₁ σ - ·) h₃.symm).trans (sub_sub_cancel _ _)
    · refine sub_eq_zero.2 (Eq.trans ?_ (cutOff_above h₁ ξ ha).symm)
      refine (congrArg₂ (· - ·) (hα₁a σ ha) (coboundary_eq_zero (S := above M R₀ R)
        (fun τ hτ ↦ hβ₂' τ (not_inside_of_above h₁ hτ)) ha)).trans (sub_zero (0 : k))
  · rw [coboundary_sub, coboundary_sub, coboundary_coboundary, sub_zero, hα₁, sub_eq_add_neg,
      neg_one_smul]

theorem IsEndLift.unique (h₁ : R₁ < R) {x : AbsH k L (j + 1)}
    {v v' : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)} (h : IsEndLift L R₁ R x v)
    (h' : IsEndLift L R₁ R x v') : v = v' := by
  have h₂ := (h.add (h'.smul (-1))).eq_zero h₁ (by rw [neg_one_smul, add_neg_cancel])
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h₂

/-- **The isomorphism between the classes of `L` and the relative classes of the end.** -/
def endLift (L : Set M) (h₀ : R₀ < R₁) (h₁ : R₁ < R) (j : ℕ) :
    AbsH k L (j + 1) ≃ₗ[k] PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ (exists_isEndLift h₁ x).choose
      map_add' := fun x y ↦ (exists_isEndLift h₁ (x + y)).choose_spec.unique h₁
        ((exists_isEndLift h₁ x).choose_spec.add (exists_isEndLift h₁ y).choose_spec)
      map_smul' := fun c x ↦ (exists_isEndLift h₁ (c • x)).choose_spec.unique h₁
        ((exists_isEndLift h₁ x).choose_spec.smul c) }
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦
        (exists_isEndLift h₁ x).choose_spec.eq_zero_of_lift h₀ h₁ hx,
      fun v ↦ by
        obtain ⟨x, hx⟩ := exists_isEndLift_of_lift h₀ h₁ v
        exact ⟨x, (exists_isEndLift h₁ x).choose_spec.unique h₁ hx⟩⟩

theorem isEndLift_endLift (h₀ : R₀ < R₁) (h₁ : R₁ < R) (x : AbsH k L (j + 1)) :
    IsEndLift L R₁ R x (endLift L h₀ h₁ j x) := (exists_isEndLift h₁ x).choose_spec

theorem IsEndLift.eq_endLift (h₀ : R₀ < R₁) (h₁ : R₁ < R) {x : AbsH k L (j + 1)}
    {v : PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)} (h : IsEndLift L R₁ R x v) :
    v = endLift L h₀ h₁ j x := h.unique h₁ (isEndLift_endLift h₀ h₁ x)

end TopComb.InvolutionSignature
