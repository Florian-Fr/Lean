module

public import TopComb.EquivariantHomotopy.Suspension.GridDeformation
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The excision theorem of Blakers and Massey, path space form

Let `Y₁`, `Y₂` be open subsets which cover the space `Y`, let the pair `(Y₁, Y₁ ∩ Y₂)` be
`p`-connected and the pair `(Y₂, Y₁ ∩ Y₂)` be `q`-connected. Let `E` be the space of paths in `Y`
which begin in `Y₁` and end in `Y₂` (`TopComb.PathsFromTo`). Then the map `Y₁ ∩ Y₂ → E` which sends
a point to the constant path is `(p + q - 1)`-connected
(`TopComb.isNConnected_constPath`).

The proof is the one of D. Puppe (T. tom Dieck, K. H. Kamps, D. Puppe, *Homotopietheorie*, Lecture
Notes in Mathematics 157, Section 15; T. tom Dieck, *Algebraic Topology*, Section 6.9).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

variable {Y : Type*} [TopologicalSpace Y] {Y₁ Y₂ : Set Y} {p q : ℕ}

/-- The space of paths in `Y` which begin in `Y₁` and end in `Y₂`. -/
abbrev PathsFromTo (Y₁ Y₂ : Set Y) : Type _ := {w : C(I, Y) // w 0 ∈ Y₁ ∧ w 1 ∈ Y₂}

/-- The map which sends a point of `Y₁ ∩ Y₂` to the constant path at this point. -/
def constPath (Y₁ Y₂ : Set Y) : C((Y₁ ∩ Y₂ : Set Y), PathsFromTo Y₁ Y₂) where
  toFun y := ⟨ContinuousMap.const I y.1, y.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_const' (X := I) (Y := Y)).comp continuous_subtype_val) _

@[simp]
theorem constPath_apply (y : (Y₁ ∩ Y₂ : Set Y)) (t : I) : (constPath Y₁ Y₂ y).1 t = y := rfl

/-- A map into the path space from a map on the product with `I`. -/
def pathsCurry {P : Type*} [TopologicalSpace P] (φ : C(I × P, Y)) (h0 : ∀ x, φ (0, x) ∈ Y₁)
    (h1 : ∀ x, φ (1, x) ∈ Y₂) : C(P, PathsFromTo Y₁ Y₂) where
  toFun x := ⟨⟨fun t ↦ φ (t, x), by fun_prop⟩, h0 x, h1 x⟩
  continuous_toFun := Continuous.subtype_mk
    (ContinuousMap.curry (φ.comp ⟨Prod.swap, continuous_swap⟩)).continuous _

section Coordinates

variable {n : ℕ}

/-- The coordinates in `ℝ^{1+n}` of a point of `I × Iⁿ`, after stretching by the factor `M`. -/
def stretch (M : ℕ) (w : I × (Fin n → I)) : Option (Fin n) → ℝ :=
  fun i ↦ M * (i.elim w.1 w.2 : I)

/-- The point of `I × Iⁿ` obtained from a point of `ℝ^{1+n}` by dividing by `M` and projecting. -/
def shrink (M : ℕ) (x : Option (Fin n) → ℝ) : I × (Fin n → I) :=
  (projIcc 0 1 zero_le_one (x none / M), fun i ↦ projIcc 0 1 zero_le_one (x (some i) / M))

theorem continuous_stretch (M : ℕ) : Continuous (stretch (n := n) M) := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [stretch, Option.elim] <;> fun_prop

theorem continuous_shrink (M : ℕ) : Continuous (shrink (n := n) M) :=
  (continuous_projIcc.comp (by fun_prop)).prodMk
    (continuous_pi fun i ↦ continuous_projIcc.comp (by fun_prop))

theorem shrink_stretch {M : ℕ} (hM : 0 < M) (w : I × (Fin n → I)) : shrink M (stretch M w) = w := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [shrink, stretch, Option.elim, mul_div_cancel_left₀ _ hM']
    exact projIcc_val _ _
  · simp only [shrink, stretch, Option.elim, mul_div_cancel_left₀ _ hM']
    exact projIcc_val _ _

/-- Two points of one face of the grid have close images. -/
theorem dist_shrink_le {M : ℕ} (hM : 0 < M) {x z : Option (Fin n) → ℝ} (hz : z ∈ gridFace x) :
    dist (shrink M z) (shrink M x) ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by positivity
  have key : ∀ i, |z i / M - x i / M| ≤ 1 / M := fun i ↦ by
    rw [← sub_div, abs_div, abs_of_pos hM']
    refine div_le_div_of_nonneg_right ?_ hM'.le
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    have h3 := (hz i).2
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hproj : ∀ i, dist (projIcc (0 : ℝ) 1 zero_le_one (z i / M))
      (projIcc 0 1 zero_le_one (x i / M)) ≤ 1 / M := fun i ↦
    (abs_projIcc_sub_projIcc zero_le_one).trans (key i)
  exact max_le (hproj none) ((dist_pi_le_iff (by positivity)).2 fun i ↦ hproj (some i))

/-- On a face of a stretched point, the integral coordinates are fixed. -/
theorem shrink_fst_eq {M : ℕ} (hM : 0 < M) {w : I × (Fin n → I)} (hw : w.1 = 0 ∨ w.1 = 1)
    {z : Option (Fin n) → ℝ} (hz : z ∈ gridFace (stretch M w)) : (shrink M z).1 = w.1 := by
  have hfr : Int.fract (stretch M w none) = 0 := by
    rcases hw with hw | hw <;> simp [stretch, hw]
  have : z none = stretch M w none := (hz none).1 hfr
  have h2 := congrArg Prod.fst (shrink_stretch hM w)
  simpa only [shrink, this] using h2

theorem shrink_snd_eq {M : ℕ} (hM : 0 < M) {w : I × (Fin n → I)} {i : Fin n}
    (hw : w.2 i = 0 ∨ w.2 i = 1) {z : Option (Fin n) → ℝ} (hz : z ∈ gridFace (stretch M w)) :
    (shrink M z).2 i = w.2 i := by
  have hfr : Int.fract (stretch M w (some i)) = 0 := by
    rcases hw with hw | hw <;> simp [stretch, hw]
  have : z (some i) = stretch M w (some i) := (hz (some i)).1 hfr
  have h2 := congrFun (congrArg Prod.snd (shrink_stretch hM w)) i
  simpa only [shrink, this] using h2

open Classical in
/-- The two conditions on the coordinates exclude each other for points over the same point of
`Iⁿ`, if `n < p + q`. -/
theorem le_of_fractCount {M : ℕ} {s t : I} {x : Fin n → I}
    (hp : p + 1 ≤ fractCount true (stretch M (s, x)))
    (hq : q + 1 ≤ fractCount false (stretch M (t, x))) : p + q ≤ n := by
  set S := Finset.univ.filter fun i ↦ Int.fract (stretch M (s, x) i) ∈ halfInterval true
  set T := Finset.univ.filter fun i ↦ Int.fract (stretch M (t, x) i) ∈ halfInterval false
  have hS : p ≤ (S.erase none).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := none)
    have h : p + 1 ≤ S.card := hp
    omega
  have hT : q ≤ (T.erase none).card := by
    have := Finset.pred_card_le_card_erase (s := T) (a := none)
    have h : q + 1 ≤ T.card := hq
    omega
  have hdisj : Disjoint (S.erase none) (T.erase none) := by
    refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
    rw [Finset.mem_erase, Finset.mem_filter] at hi hi'
    cases i with
    | none => exact hi.1 rfl
    | some i => exact Set.disjoint_left.1 disjoint_halfInterval hi.2.2 hi'.2.2
  have hsub : S.erase none ∪ T.erase none ⊆ Finset.univ.erase none := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase] at hi
    exact Finset.mem_erase.2 ⟨hi.elim (·.1) (·.1), Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hcard
  omega

end Coordinates

/-- **Excision, disk lifting form.** Let `Y₁`, `Y₂` be open and cover `Y`, let `(Y₁, Y₁ ∩ Y₂)` be
`p`-connected and `(Y₂, Y₁ ∩ Y₂)` be `q`-connected. Then the map from `Y₁ ∩ Y₂` to the space of
paths from `Y₁` to `Y₂` has the disk lifting property in all dimensions `n < p + q`. -/
theorem hasDiskLifting_constPath (ho₁ : IsOpen Y₁) (ho₂ : IsOpen Y₂) (hcov : Y₁ ∪ Y₂ = univ)
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)).IsNConnected q) {n : ℕ}
    (hn : n < p + q) : HasDiskLifting (constPath Y₁ Y₂) n := by
  classical
  refine HasDiskLifting.of_pair (IsDiskPair.cube n) fun a b hab ↦ ?_
  have hbc : Continuous fun w : I × (Fin n → I) ↦ (b w.2).1 :=
    continuous_subtype_val.comp (b.continuous.comp continuous_snd)
  let φ : C(I × (Fin n → I), Y) := ⟨fun w ↦ (b w.2).1 w.1, hbc.eval continuous_fst⟩
  have hφ : ∀ t (x : Cube.boundary (Fin n)), φ (t, x) = a x := fun t x ↦ by
    change (b x).1 t = _
    rw [hab]
    rfl
  -- A fine grid.
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (α := I × (Fin n → I))
    (c := fun b : Bool ↦ bif b then φ ⁻¹' Y₁ else φ ⁻¹' Y₂) isCompact_univ (fun b ↦ by
      cases b
      exacts [ho₂.preimage φ.continuous, ho₁.preimage φ.continuous]) (fun w _ ↦ by
      rcases (hcov ▸ mem_univ (φ w) : φ w ∈ Y₁ ∪ Y₂) with h | h
      · exact mem_iUnion.2 ⟨true, h⟩
      · exact mem_iUnion.2 ⟨false, h⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set M : ℕ := m + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos m
  have hM1 : (1 : ℝ) / M < δ := by
    rw [hMdef]
    exact_mod_cast hm
  let F : C(Option (Fin n) → ℝ, Y) := φ.comp ⟨shrink M, continuous_shrink M⟩
  have hF : ∀ x, gridFace x ⊆ F ⁻¹' Y₁ ∨ gridFace x ⊆ F ⁻¹' Y₂ := fun x ↦ by
    obtain ⟨b, hb⟩ := hball (shrink M x) (mem_univ _)
    have hsub : ∀ z ∈ gridFace x, shrink M z ∈ Metric.ball (shrink M x) δ := fun z hz ↦
      (dist_shrink_le hM hz).trans_lt hM1
    cases b
    · exact .inr fun z hz ↦ hb (hsub z hz)
    · exact .inl fun z hz ↦ hb (hsub z hz)
  obtain ⟨H, hH0, hH₁, hH₂, hHc, hHe₁, hHe₂⟩ := exists_grid_deformation hp hq F hF
  -- The deformation as a homotopy on `I × Iⁿ`.
  let Φ : C(I × (I × (Fin n → I)), Y) := H.comp ⟨fun r ↦ (r.1, stretch M r.2),
    continuous_fst.prodMk ((continuous_stretch M).comp continuous_snd)⟩
  have hΦ0 : ∀ w, Φ (0, w) = φ w := fun w ↦ by
    change H (0, stretch M w) = φ w
    rw [hH0]
    change φ (shrink M (stretch M w)) = φ w
    rw [shrink_stretch hM]
  have hΦ₁ : ∀ s x, Φ (s, (0, x)) ∈ Y₁ := fun s x ↦ hH₁ _ (fun z hz ↦ by
    have h : shrink M z = (0, (shrink M z).2) := Prod.ext (shrink_fst_eq (w := (0, x)) hM
      (.inl rfl) hz) rfl
    change φ (shrink M z) ∈ Y₁
    rw [h]
    exact (b _).2.1) s
  have hΦ₂ : ∀ s x, Φ (s, (1, x)) ∈ Y₂ := fun s x ↦ hH₂ _ (fun z hz ↦ by
    have h : shrink M z = (1, (shrink M z).2) := Prod.ext (shrink_fst_eq (w := (1, x)) hM
      (.inr rfl) hz) rfl
    change φ (shrink M z) ∈ Y₂
    rw [h]
    exact (b _).2.2) s
  have hΦb : ∀ s t (x : Cube.boundary (Fin n)), Φ (s, (t, x)) = a x := fun s t x ↦ by
    refine (hHc _ (fun z hz ↦ ?_) s).trans ?_
    · obtain ⟨i, hi⟩ := x.2
      have hz' : (shrink M z).2 ∈ Cube.boundary (Fin n) :=
        ⟨i, by rwa [shrink_snd_eq (w := (t, x)) hM hi hz]⟩
      change φ (shrink M z) ∈ Y₁ ∩ Y₂
      have := hφ (shrink M z).1 ⟨_, hz'⟩
      exact this ▸ (a ⟨_, hz'⟩).2
    · change φ (shrink M (stretch M (t, x))) = a x
      rw [shrink_stretch hM]
      exact hφ t x
  -- Two disjoint compact subsets of `Iⁿ`.
  let ψ : C(I × (Fin n → I), Y) := ⟨fun w ↦ Φ (1, w), by fun_prop⟩
  set A₁ : Set (Fin n → I) := Prod.snd '' (ψ ⁻¹' Y₂ᶜ) with hA₁
  set A₂ : Set (Fin n → I) := Prod.snd '' (ψ ⁻¹' Y₁ᶜ) with hA₂
  have hcl₁ : IsClosed A₁ := ((ho₂.isClosed_compl.preimage ψ.continuous).isCompact.image
    continuous_snd).isClosed
  have hcl₂ : IsClosed A₂ := ((ho₁.isClosed_compl.preimage ψ.continuous).isCompact.image
    continuous_snd).isClosed
  have hdisj : Disjoint A₂ A₁ := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨⟨t, _⟩, ht, rfl⟩ ⟨⟨s, _⟩, hs, rfl⟩
    exact absurd (le_of_fractCount (hHe₁ _ hs) (hHe₂ _ ht)) (by omega)
  have hψ₂ : ∀ t, ∀ x ∉ A₁, ψ (t, x) ∈ Y₂ := fun t x hx ↦ by
    by_contra h
    exact hx ⟨(t, x), h, rfl⟩
  have hψ₁ : ∀ t, ∀ x ∉ A₂, ψ (t, x) ∈ Y₁ := fun t x hx ↦ by
    by_contra h
    exact hx ⟨(t, x), h, rfl⟩
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hcl₂ hcl₁ hdisj
  let e : C(Fin n → I, I) := ⟨fun x ↦ ⟨u x, hu x⟩, by fun_prop⟩
  have he0 : ∀ x ∈ A₂, e x = 0 := fun x hx ↦ Subtype.ext (hu0 hx)
  have he1 : ∀ x ∈ A₁, e x = 1 := fun x hx ↦ Subtype.ext (hu1 hx)
  -- The path at `x` is contracted to its value at `e x`.
  let c : I × (I × (Fin n → I)) → I := fun r ↦
    ⟨(1 - (r.1 : ℝ)) * r.2.1 + r.1 * e r.2.2, by
      have h1 := r.1.2
      have h2 := r.2.1.2
      have h3 := (e r.2.2).2
      have h4 : 0 ≤ 1 - (r.1 : ℝ) := by linarith [h1.2]
      constructor
      · have := mul_nonneg h4 h2.1
        have := mul_nonneg h1.1 h3.1
        linarith
      · nlinarith [h1.1, h2.2, h3.2]⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun r : I × (I × (Fin n → I)) ↦ (e r.2.2 : ℝ) := by fun_prop
    fun_prop
  have hc0 : ∀ t x, c (0, (t, x)) = t := fun t x ↦ Subtype.ext (by simp [c])
  have hc1 : ∀ t x, c (1, (t, x)) = e x := fun t x ↦ Subtype.ext (by simp [c])
  let Ψ : C(I × (I × (Fin n → I)), Y) := ⟨fun r ↦ ψ (c r, r.2.2), by fun_prop⟩
  have hmem : ∀ x, ψ (e x, x) ∈ Y₁ ∩ Y₂ := fun x ↦ by
    by_cases h₁ : x ∈ A₁
    · refine ⟨hψ₁ _ x fun h₂ ↦ Set.disjoint_left.1 hdisj h₂ h₁, ?_⟩
      rw [he1 x h₁]
      exact hΦ₂ 1 x
    · refine ⟨?_, hψ₂ _ x h₁⟩
      by_cases h₂ : x ∈ A₂
      · rw [he0 x h₂]
        exact hΦ₁ 1 x
      · exact hψ₁ _ x h₂
  have hΨ₁ : ∀ s x, Ψ (s, (0, x)) ∈ Y₁ := fun s x ↦ by
    change ψ (c (s, (0, x)), x) ∈ Y₁
    by_cases h₂ : x ∈ A₂
    · have : c (s, (0, x)) = 0 := Subtype.ext (by simp [c, he0 x h₂])
      rw [this]
      exact hΦ₁ 1 x
    · exact hψ₁ _ x h₂
  have hΨ₂ : ∀ s x, Ψ (s, (1, x)) ∈ Y₂ := fun s x ↦ by
    change ψ (c (s, (1, x)), x) ∈ Y₂
    by_cases h₁ : x ∈ A₁
    · have : c (s, (1, x)) = 1 := Subtype.ext (by simp [c, he1 x h₁])
      rw [this]
      exact hΦ₂ 1 x
    · exact hψ₂ _ x h₁
  -- The two homotopies in the space of paths.
  let a' : C(Fin n → I, (Y₁ ∩ Y₂ : Set Y)) := ⟨fun x ↦ ⟨ψ (e x, x), hmem x⟩, by fun_prop⟩
  have ha' : ∀ x : Cube.boundary (Fin n), a' x = a x := fun x ↦ Subtype.ext (hΦb 1 _ x)
  let b' : C(Fin n → I, PathsFromTo Y₁ Y₂) := pathsCurry ψ (hΦ₁ 1) (hΦ₂ 1)
  have hswap : Continuous fun r : I × (I × (Fin n → I)) ↦ (r.2.1, (r.1, r.2.2)) := by fun_prop
  let L₁ : b.HomotopyRel b' (Cube.boundary (Fin n)) :=
    { toFun := pathsCurry (Φ.comp ⟨_, hswap⟩) (fun r ↦ hΦ₁ r.1 r.2) (fun r ↦ hΦ₂ r.1 r.2)
      continuous_toFun := (pathsCurry _ _ _).continuous
      map_zero_left := fun x ↦ Subtype.ext (ContinuousMap.ext fun t ↦ hΦ0 (t, x))
      map_one_left := fun x ↦ rfl
      prop' := fun s x hx ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        (hΦb s t ⟨x, hx⟩).trans (hφ t ⟨x, hx⟩).symm) }
  let L₂ : b'.HomotopyRel ((constPath Y₁ Y₂).comp a') (Cube.boundary (Fin n)) :=
    { toFun := pathsCurry (Ψ.comp ⟨_, hswap⟩) (fun r ↦ hΨ₁ r.1 r.2) (fun r ↦ hΨ₂ r.1 r.2)
      continuous_toFun := (pathsCurry _ _ _).continuous
      map_zero_left := fun x ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        congrArg (fun t ↦ ψ (t, x)) (hc0 t x))
      map_one_left := fun x ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        congrArg (fun t ↦ ψ (t, x)) (hc1 t x))
      prop' := fun s x hx ↦ Subtype.ext (ContinuousMap.ext fun t ↦
        (hΦb 1 _ ⟨x, hx⟩).trans (hΦb 1 t ⟨x, hx⟩).symm) }
  exact ⟨a', ha', (L₁.trans L₂).toContinuousMap, (L₁.trans L₂).apply_zero, (L₁.trans L₂).apply_one,
    fun t x ↦ (L₁.trans L₂).eq_fst t x.2⟩

/-- **The excision theorem of Blakers and Massey**, path space form. Let `Y₁`, `Y₂` be open and
cover `Y`, let `(Y₁, Y₁ ∩ Y₂)` be `p`-connected and `(Y₂, Y₁ ∩ Y₂)` be `q`-connected. Then the map
from `Y₁ ∩ Y₂` to the space of paths from `Y₁` to `Y₂` is `n`-connected for `n < p + q`. -/
theorem isNConnected_constPath (ho₁ : IsOpen Y₁) (ho₂ : IsOpen Y₂) (hcov : Y₁ ∪ Y₂ = univ)
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)).IsNConnected q) {n : ℕ}
    (hn : n < p + q) : (constPath Y₁ Y₂).IsNConnected n :=
  isNConnected_of_hasDiskLifting fun _ hm ↦
    hasDiskLifting_constPath ho₁ ho₂ hcov hp hq (hm.trans_lt hn)

end TopComb
