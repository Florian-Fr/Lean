module

public import TopComb.IndexClasses.UnitClasses
public import TopComb.BaseBordism.SectionCollapses

@[expose] public section

/-!
# Integrals of classes with compact support

Let `X` be a real vector space of dimension `n ≥ 2` with a generator `u`, and let `A` be a
bounded subset. The *integral* `∫ y ∈ ℝ` of a class `y ∈ Hⁿ(X, X ∖ A; ℝ)` is the number `c` such
that `y` and `c • u` have the same image in `Hⁿ(X, X ∖ Q; ℝ)`, for a ball `Q` that contains `A` and
`0` (`TopComb.IndexClasses.integ`, `TopComb.IndexClasses.HasIntegral`).

* `TopComb.IndexClasses.integ_widen`: the integral does not change if `A` is replaced by a
  larger set;
* `TopComb.IndexClasses.integ_affine`: the behaviour under affine isomorphisms;
* `TopComb.IndexClasses.integ_cross`: `∫ (y × y') = ∫ y · ∫ y'`;
* `TopComb.IndexClasses.integ_eq_sum`: additivity for disjoint sets.
-/

noncomputable section

open Set Topology Module Bornology
open TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.IndexClasses

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {A A' Q Q' : Set X}

/-- The restriction `Hⁿ(X, X ∖ A) → Hⁿ(X, X ∖ Q)` for `A ⊆ Q`. -/
def widen (h : A ⊆ Q) (n : ℕ) : PairH ℝ X Aᶜ n →ₗ[ℝ] PairH ℝ X Qᶜ n :=
  pairPull (ContinuousMap.id X) (mapsTo_id_compl h) n

omit [NormedSpace ℝ X] in
theorem widen_widen (h : A ⊆ Q) (h' : Q ⊆ Q') (y : PairH ℝ X Aᶜ n) :
    widen h' n (widen h n y) = widen (h.trans h') n y := pairPull_pairPull _ _ _ _ _ _

omit [NormedSpace ℝ X] in
theorem pairPull_widen {T : Type} [TopologicalSpace T] {D : Set T} (f : C(T, X)) (h : A ⊆ Q)
    (hf : MapsTo f D Qᶜ) (hf' : MapsTo f D Aᶜ) (y : PairH ℝ X Aᶜ n) :
    pairPull f hf n (widen h n y) = pairPull f hf' n y := pairPull_pairPull _ _ _ _ _ _

omit [NormedSpace ℝ X] in
theorem widen_pairPull {T : Type} [TopologicalSpace T] {D : Set T} (f : C(X, T)) (h : A ⊆ Q)
    (hf : MapsTo f Aᶜ D) (hf' : MapsTo f Qᶜ D) (y : PairH ℝ T D n) :
    widen h n (pairPull f hf n y) = pairPull f hf' n y := pairPull_pairPull _ _ _ _ _ _

theorem bijective_widen (hQ : StarConvex ℝ 0 Q) (h₀ : (0 : X) ∈ Q) (hQb : IsBounded Q) (n : ℕ) :
    Function.Bijective (widen (singleton_subset_iff.2 h₀) n) :=
  bijective_pairPull_starConvex hQ h₀ hQb _ n

omit [NormedSpace ℝ X] in
theorem exists_ball (hA : IsBounded A) (hA' : IsBounded A') : ∃ R : ℝ, 0 ≤ R ∧
    A ⊆ Metric.closedBall 0 R ∧ A' ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := (hA.union hA').subset_closedBall 0
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦ Metric.closedBall_subset_closedBall
    (le_max_left _ _) (hR (.inl hx)), fun x hx ↦ Metric.closedBall_subset_closedBall
    (le_max_left _ _) (hR (.inr hx))⟩

theorem starConvex_closedBall (R : ℝ) (hR : 0 ≤ R) :
    StarConvex ℝ (0 : X) (Metric.closedBall 0 R) :=
  (convex_closedBall 0 R).starConvex (Metric.mem_closedBall_self hR)

/-- `c` is the integral of `y`: for a bounded star-shaped set `Q` that contains `A`, the classes `y`
and `c • u` have the same image in `Hⁿ(X, X ∖ Q; ℝ)`. -/
def HasIntegral (u : PairH ℝ X {0}ᶜ n) (y : PairH ℝ X Aᶜ n) (c : ℝ) : Prop :=
  ∃ (Q : Set X) (hA : A ⊆ Q) (h₀ : (0 : X) ∈ Q), StarConvex ℝ 0 Q ∧ IsBounded Q ∧
    widen hA n y = c • widen (singleton_subset_iff.2 h₀) n u

theorem HasIntegral.eq {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) {y : PairH ℝ X Aᶜ n} {c c' : ℝ}
    (h : HasIntegral u y c) (h' : HasIntegral u y c') : c = c' := by
  obtain ⟨Q, hA, h₀, hQ, hQb, h⟩ := h
  obtain ⟨Q', hA', h₀', hQ', hQb', h'⟩ := h'
  obtain ⟨R, hR, hQR, hQR'⟩ := exists_ball hQb hQb'
  have h₁ := congrArg (widen hQR n) h
  have h₂ := congrArg (widen hQR' n) h'
  rw [widen_widen, map_smul, widen_widen] at h₁ h₂
  have h₃ := h₁.symm.trans h₂
  rw [← map_smul, ← map_smul] at h₃
  have h₄ := (bijective_widen (starConvex_closedBall R hR) (Metric.mem_closedBall_self hR)
    Metric.isBounded_closedBall n).1 h₃
  exact smul_left_injective ℝ hu.ne_zero h₄

theorem exists_hasIntegral {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A)
    (y : PairH ℝ X Aᶜ n) : ∃ c, HasIntegral u y c := by
  obtain ⟨R, hR, hQR, -⟩ := exists_ball hA hA
  obtain ⟨v, hv⟩ := (bijective_widen (starConvex_closedBall R hR) (Metric.mem_closedBall_self hR)
    Metric.isBounded_closedBall n).2 (widen hQR n y)
  obtain ⟨c, rfl⟩ := hu.exists_smul_eq v
  exact ⟨c, _, hQR, Metric.mem_closedBall_self hR, starConvex_closedBall R hR,
    Metric.isBounded_closedBall, hv.symm.trans (map_smul _ _ _)⟩

theorem HasIntegral.add {u : PairH ℝ X {0}ᶜ n} {y y' : PairH ℝ X Aᶜ n} {c c' : ℝ}
    (h : HasIntegral u y c) (h' : HasIntegral u y' c') : HasIntegral u (y + y') (c + c') := by
  obtain ⟨Q, hA, h₀, hQ, hQb, h⟩ := h
  obtain ⟨Q', hA', h₀', hQ', hQb', h'⟩ := h'
  obtain ⟨R, hR, hQR, hQR'⟩ := exists_ball hQb hQb'
  refine ⟨_, hA.trans hQR, hQR h₀, starConvex_closedBall R hR, Metric.isBounded_closedBall, ?_⟩
  have h₁ := congrArg (widen hQR n) h
  have h₂ := congrArg (widen hQR' n) h'
  rw [widen_widen, map_smul, widen_widen] at h₁ h₂
  rw [map_add, h₁, h₂, add_smul]

theorem HasIntegral.smul {u : PairH ℝ X {0}ᶜ n} {y : PairH ℝ X Aᶜ n} {c : ℝ}
    (h : HasIntegral u y c) (t : ℝ) : HasIntegral u (t • y) (t * c) := by
  obtain ⟨Q, hA, h₀, hQ, hQb, h⟩ := h
  exact ⟨Q, hA, h₀, hQ, hQb, by rw [map_smul, h, smul_smul]⟩

open Classical in
/-- **The integral** of the classes of `Hⁿ(X, X ∖ A; ℝ)`, for a generator `u` of `X` and a bounded
set `A`. In the other cases it is defined to be `0`. -/
def integ (u : PairH ℝ X {0}ᶜ n) (A : Set X) : PairH ℝ X Aᶜ n →ₗ[ℝ] ℝ :=
  if h : IsGenerator u ∧ IsBounded A then
    { toFun := fun y ↦ (exists_hasIntegral h.1 h.2 y).choose
      map_add' := fun y y' ↦ (exists_hasIntegral h.1 h.2 (y + y')).choose_spec.eq h.1
        ((exists_hasIntegral h.1 h.2 y).choose_spec.add (exists_hasIntegral h.1 h.2 y').choose_spec)
      map_smul' := fun t y ↦ (exists_hasIntegral h.1 h.2 (t • y)).choose_spec.eq h.1
        ((exists_hasIntegral h.1 h.2 y).choose_spec.smul t) } else 0

theorem hasIntegral_integ {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A)
    (y : PairH ℝ X Aᶜ n) : HasIntegral u y (integ u A y) := by
  have h : integ u A y = (exists_hasIntegral hu hA y).choose := by
    rw [integ, dite_eq_left ⟨hu, hA⟩]
    rfl
  rw [h]
  exact (exists_hasIntegral hu hA y).choose_spec

theorem HasIntegral.integ_eq {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A)
    {y : PairH ℝ X Aᶜ n} {c : ℝ} (h : HasIntegral u y c) : integ u A y = c :=
  (hasIntegral_integ hu hA y).eq hu h

/-- The integral does not change if the set is replaced by a larger set. -/
theorem integ_widen {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (h : A ⊆ A') (hA' : IsBounded A')
    (y : PairH ℝ X Aᶜ n) : integ u A' (widen h n y) = integ u A y := by
  obtain ⟨Q, hQA, h₀, hQ, hQb, e⟩ := hasIntegral_integ hu hA' (widen h n y)
  rw [widen_widen] at e
  exact (HasIntegral.integ_eq hu (hA'.subset h) ⟨Q, _, h₀, hQ, hQb, e⟩).symm

/-- The integral of the generator. -/
theorem integ_self {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) : integ u {0} u = 1 :=
  HasIntegral.integ_eq hu isBounded_singleton
    ⟨{0}, subset_rfl, rfl, starConvex_singleton 0, isBounded_singleton, (one_smul _ _).symm⟩

theorem integ_neg {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A)
    (y : PairH ℝ X Aᶜ n) : integ (-u) A y = -integ u A y := by
  obtain ⟨Q, hQA, h₀, hQ, hQb, e⟩ := hasIntegral_integ hu hA y
  exact HasIntegral.integ_eq hu.neg hA ⟨Q, hQA, h₀, hQ, hQb, by rw [e, map_neg, smul_neg, neg_smul,
    neg_neg]⟩

/-- The integral on a bounded star-shaped set is an isomorphism. -/
theorem bijective_integ {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (h₀ : (0 : X) ∈ Q)
    (hQ : StarConvex ℝ 0 Q) (hQb : IsBounded Q) : Function.Bijective (integ u Q) := by
  have h (t : ℝ) : integ u Q (t • widen (singleton_subset_iff.2 h₀) n u) = t := by
    rw [map_smul, integ_widen hu _ hQb, integ_self hu, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun t ↦ ⟨_, h t⟩⟩
  obtain ⟨v, rfl⟩ := (bijective_widen hQ h₀ hQb n).2 y
  obtain ⟨c, rfl⟩ := hu.exists_smul_eq v
  rw [map_smul] at hy ⊢
  rw [h] at hy
  rw [hy, zero_smul]

section Affine

variable {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']

/-- **Affine isomorphisms**: `∫ T^*y = ∫ y` for the generator of `X'` that corresponds to the
class of `X` under the linear part of `T`. -/
theorem integ_affine {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hA : IsBounded A) (T : C(X', X))
    (l : X' ≃L[ℝ] X) (b : X) (hT : ∀ x, T x = l x + b) {A' : Set X'} (hA' : ∀ x, x ∈ A' ↔ T x ∈ A)
    (h : MapsTo T A'ᶜ Aᶜ) (y : PairH ℝ X Aᶜ n) :
    integ (linPull l n u) A' (pairPull T h n y) = integ u A y := by
  obtain ⟨Q, hQA, h₀, hQ, hQb, e⟩ := hasIntegral_integ hu hA y
  obtain ⟨R, hR, hQR, hb⟩ := exists_ball hQb (isBounded_singleton (x := b))
  let Q₁ : Set X := Metric.closedBall 0 R
  have hQ₁ : Convex ℝ Q₁ := convex_closedBall 0 R
  have h₀' : (0 : X) ∈ Q₁ := Metric.mem_closedBall_self hR
  have hb' : b ∈ Q₁ := hb rfl
  have e₁ := congrArg (widen hQR n) e
  rw [widen_widen, map_smul, widen_widen] at e₁
  let Q₂ : Set X' := T ⁻¹' Q₁
  have hT₀ : (0 : X') ∈ Q₂ := by
    change T 0 ∈ Q₁
    rw [hT, map_zero, zero_add]
    exact hb'
  have hA₂ : A' ⊆ Q₂ := fun x hx ↦ hQR (hQA ((hA' x).1 hx))
  have hb₂ : IsBounded Q₂ := by
    have h₁ : Q₂ ⊆ l.symm '' ((fun x ↦ x - b) '' Q₁) := fun x hx ↦
      ⟨l x, ⟨T x, hx, by simp [hT]⟩, l.symm_apply_apply x⟩
    refine IsBounded.subset ?_ h₁
    refine (ContinuousLinearMap.lipschitzWith (l.symm : X →L[ℝ] X')).isBounded_image ?_
    exact (IsometryEquiv.subRight b).isometry.lipschitzWith.isBounded_image
      Metric.isBounded_closedBall
  have hs₂ : StarConvex ℝ 0 Q₂ := by
    intro x hx s t hs ht hst
    change T (s • 0 + t • x) ∈ Q₁
    have h₁ : T (s • 0 + t • x) = s • b + t • T x := by
      rw [hT, hT, map_add, map_smul, map_smul, map_zero, smul_zero, zero_add, smul_add]
      nth_rw 1 [← one_smul ℝ b, ← hst]
      module
    rw [h₁]
    exact hQ₁ hb' hx hs ht hst
  have m₁ : MapsTo T Q₂ᶜ Q₁ᶜ := fun _ hx ↦ hx
  refine HasIntegral.integ_eq (hu.linPull l) ?_ ⟨Q₂, hA₂, hT₀, hs₂, hb₂, ?_⟩
  · exact hb₂.subset hA₂
  have e₂ := congrArg (pairPull T m₁ n) e₁
  rw [map_smul] at e₂
  have m₂ : MapsTo T Q₂ᶜ Aᶜ := fun x hx hx' ↦ hx (hQR (hQA hx'))
  have m₃ : MapsTo T Q₂ᶜ {0}ᶜ := fun x hx hx' ↦ hx (hx'.symm ▸ h₀' : T x ∈ Q₁)
  have m₄ : MapsTo (l : C(X', X)) Q₂ᶜ {0}ᶜ := fun x hx hx' ↦ hx (by
    have h₁ : l x = 0 := hx'
    change T x ∈ Q₁
    rw [hT, h₁, zero_add]
    exact hb')
  rw [pairPull_widen T _ m₁ m₂, pairPull_widen T _ m₁ m₃] at e₂
  have e₃ : pairPull T m₃ n u = pairPull (l : C(X', X)) m₄ n u := by
    let H : T.Homotopy (l : C(X', X)) :=
      { toFun := fun p ↦ l p.2 + (1 - (p.1 : ℝ)) • b
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ by simp [hT]
        map_one_left := fun x ↦ by simp }
    refine LinearMap.congr_fun (pairPull_eq_of_homotopy _ _ H (fun t x hx h ↦ ?_) n) u
    have h₁ : l x + (1 - (t : ℝ)) • b = 0 := h
    refine hx (?_ : T x ∈ Q₁)
    have h₂ : T x = (1 - (t : ℝ)) • 0 + (t : ℝ) • b := by
      rw [hT, eq_neg_of_add_eq_zero_left h₁]
      module
    rw [h₂]
    exact hQ₁ h₀' hb' (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  have e₄ := widen_pairPull (D := {0}ᶜ) (l : C(X', X)) (singleton_subset_iff.2 hT₀)
    (mapsTo_linear l) m₄ u
  rw [widen_pairPull T hA₂ h m₂, e₂, e₃]
  exact congrArg _ e₄.symm

end Affine

section Cross

variable {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] {q m : ℕ} {B : Set X'}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] in
theorem mem_or_mem_of_notMem_prod {Z : Set (X × X')} (hZ : A ×ˢ B ⊆ Z) (z : X × X')
    (hz : z ∈ Zᶜ) : z.1 ∈ Aᶜ ∨ z.2 ∈ Bᶜ := by
  by_contra h
  simp only [mem_compl_iff, not_or, not_not] at h
  exact hz (hZ h)

/-- **The integral of a product**: `∫ (y × y') = ∫ y · ∫ y'`. -/
theorem integ_cross {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) {v : PairH ℝ X' {0}ᶜ q}
    (hv : IsGenerator v) (h : n + q = m) (hA : IsBounded A) (hB : IsBounded B) (hA' : IsOpen Aᶜ)
    (hB' : IsOpen Bᶜ) (y : PairH ℝ X Aᶜ n) (y' : PairH ℝ X' Bᶜ q) :
    integ (crossAt (V := X) (W := X') h u v) (A ×ˢ B)
      (cross (Z := (A ×ˢ B)ᶜ) hA' hB' (mem_or_mem_of_notMem_prod subset_rfl) h y y') =
        integ u A y * integ v B y' := by
  obtain ⟨Q₀, hQA, h₀, -, hQb, e⟩ := hasIntegral_integ hu hA y
  obtain ⟨Q₀', hQB, h₀', -, hQb', e'⟩ := hasIntegral_integ hv hB y'
  obtain ⟨R, hR, hQ, -⟩ := exists_ball hQb hQb
  obtain ⟨R', hR', hQ', -⟩ := exists_ball hQb' hQb'
  replace e := congrArg (widen hQ n) e
  replace e' := congrArg (widen hQ' q) e'
  rw [widen_widen, map_smul, widen_widen] at e e'
  refine HasIntegral.integ_eq (hu.crossAt hv h) (hA.prod hB) ⟨_, prod_mono (hQA.trans hQ)
    (hQB.trans hQ'), ⟨Metric.mem_closedBall_self hR, Metric.mem_closedBall_self hR'⟩,
    (starConvex_closedBall R hR).prod (starConvex_closedBall R' hR'),
    Metric.isBounded_closedBall.prod Metric.isBounded_closedBall, ?_⟩
  have o : IsOpen (Metric.closedBall (0 : X) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have o' : IsOpen (Metric.closedBall (0 : X') R')ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have key {K : Set X} {K' : Set X'} {Z : Set (X × X')} (hK : IsOpen Kᶜ) (hK' : IsOpen K'ᶜ)
      (hZ : ∀ z ∈ Zᶜ, z.1 ∈ Kᶜ ∨ z.2 ∈ K'ᶜ) (h₁ : K ⊆ Metric.closedBall 0 R)
      (h₂ : K' ⊆ Metric.closedBall 0 R') (h₃ : Z ⊆ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R')
      (a : PairH ℝ X Kᶜ n) (b : PairH ℝ X' K'ᶜ q) : widen h₃ m (cross hK hK' hZ h a b) =
        cross o o' (mem_or_mem_of_notMem_prod subset_rfl) h (widen h₁ n a) (widen h₂ q b) :=
    pairPull_cross hK hK' hZ o o' (mem_or_mem_of_notMem_prod subset_rfl) h
      (ContinuousMap.id (X × X')) (mapsTo_id_compl h₃) (ContinuousMap.id X)
      (ContinuousMap.id X') (fun _ ↦ rfl) (mapsTo_id_compl h₁) (mapsTo_id_compl h₂) a b
  rw [key hA' hB' _ (hQA.trans hQ) (hQB.trans hQ'), e, e', map_smul, map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm (integ v B y')]
  exact congrArg _ (key isOpen_compl_singleton isOpen_compl_singleton forall_mem_or
    (singleton_subset_iff.2 (Metric.mem_closedBall_self hR))
    (singleton_subset_iff.2 (Metric.mem_closedBall_self hR')) _ u v).symm

end Cross

section Sum

variable {ι : Type} [Fintype ι] {K E : ι → Set X}

omit [NormedSpace ℝ X] in
/-- **Classes with support in a disjoint union**: a class of `(X, X ∖ A)` is the sum of the classes
of `(X, X ∖ Kᵢ)`, `A = ⋃ Kᵢ`, with the same restriction to disjoint neighbourhoods `Eᵢ` of `Kᵢ`. -/
theorem eq_sum_widen (hA : IsClosed A) (hAK : A = ⋃ i, K i) (hE : ∀ i, IsOpen (E i))
    (hKE : ∀ i, K i ⊆ E i) (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (y : PairH ℝ X Aᶜ n)
    (z : ∀ i, PairH ℝ X (K i)ᶜ n) (hz : ∀ i, BaseBordism.res (E i) n y =
      BaseBordism.res (E i) n (widen (hAK ▸ subset_iUnion K i) n (z i))) :
    y = ∑ i, widen (hAK ▸ subset_iUnion K i) n (z i) := by
  refine pairPull_family_ext (e := fun i ↦ inclMap (E i)) (A := fun i ↦ {z : E i | z.1 ∉ A})
    (fun i ↦ (hE i).isOpenEmbedding_subtypeVal) (fun i j x y hxy ↦ ?_) hA (fun y hy ↦ ?_)
    (fun i ↦ BaseBordism.mapsTo_res A (E i)) (fun i x hx ↦ hx) n fun i ↦ ?_
  · by_contra h
    exact disjoint_left.1 (hd i j h) x.2 (by have : (x : X) = y := hxy; exact this ▸ y.2)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAK ▸ hy)
    exact ⟨i, ⟨y, hKE i hi⟩, rfl⟩
  · refine (hz i).trans ?_
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rfl
    · refine (pairPull_pairPull _ _ _ _ _ _).trans ?_
      refine LinearMap.congr_fun (pairPull_eq_zero _ (fun x hx ↦ ?_) n) (z j)
      exact disjoint_left.1 (hd i j hj.symm) x.2 (hKE j hx)

/-- **Additivity** of the integral. -/
theorem integ_eq_sum {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (hAb : IsBounded A)
    (hA : IsClosed A) (hAK : A = ⋃ i, K i) (hE : ∀ i, IsOpen (E i))
    (hKE : ∀ i, K i ⊆ E i) (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (y : PairH ℝ X Aᶜ n)
    (z : ∀ i, PairH ℝ X (K i)ᶜ n) (hz : ∀ i, BaseBordism.res (E i) n y =
      BaseBordism.res (E i) n (widen (hAK ▸ subset_iUnion K i) n (z i))) :
    integ u A y = ∑ i, integ u (K i) (z i) := by
  conv_lhs => rw [eq_sum_widen hA hAK hE hKE hd y z hz]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ integ_widen hu _ hAb _

end Sum

end TopComb.IndexClasses
