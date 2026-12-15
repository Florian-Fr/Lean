module

public import TopComb.Index.Use
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# The deleted join of `ℝ^d`

The join `X * X` of a space with itself (Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*) is the quotient of `X × X × [0, 1]` in which `(x, y, 0) ≈ (x', y, 0)` and
`(x, y, 1) ≈ (x, y', 1)`; the class of `(x, y, t)` is written `t x ⊕ (1 − t) y`.

* `Z2.selfJoinSetoid X`, `Z2.SelfJoin X`: this quotient, with the exchange
  `Z2.SelfJoin.swap : t x ⊕ (1 − t) y ↦ (1 − t) y ⊕ t x`.
* `Z2.EuclideanDeletedJoin d`: the deleted join `(ℝ^d)^{*2}_Δ`, the join `ℝ^d * ℝ^d` without the
  points `½ y ⊕ ½ y`, with the exchange as the action of `ℤˣ`.
* `Z2.indexLE_euclideanDeletedJoin`: the map `t x ⊕ (1 − t) y ↦ (2t − 1, t x − (1 − t) y)` is an
  odd map to `ℝ^{d+1} ∖ 0`, so `ind (ℝ^d)^{*2}_Δ ≤ d`;
  `Z2.euclideanDeletedJoinToSphere d` is the normalized map to `S^d`.

This is Lemma 5.5.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, Springer,
2003), p. 114. The proof there maps into the deleted product `(ℝ^{d+1})^2_Δ` through a geometric
join of two open balls; the map here is the composite of that map with `(u, v) ↦ u − v`, written
directly on the quotient.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Z2

open Examples

section SelfJoin

variable (X : Type*)

/-- The relation of Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, on
`X × X × [0, 1]`: the parameters agree, the first point matters unless `t = 0`, and the second
point matters unless `t = 1`. -/
def selfJoinSetoid : Setoid (X × X × I) where
  r p q := (p.2.2 : ℝ) = q.2.2 ∧ ((p.2.2 : ℝ) ≠ 0 → p.1 = q.1) ∧ ((p.2.2 : ℝ) ≠ 1 → p.2.1 = q.2.1)
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩
      symm := fun h => ⟨h.1.symm, fun h0 => (h.2.1 (h.1 ▸ h0)).symm,
        fun h1 => (h.2.2 (h.1 ▸ h1)).symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1, fun h0 => (h.2.1 h0).trans (h'.2.1 (h.1 ▸ h0)),
        fun h1 => (h.2.2 h1).trans (h'.2.2 (h.1 ▸ h1))⟩ }

/-- The join `X * X` (Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*), with the
quotient topology. -/
def SelfJoin [TopologicalSpace X] : Type _ := Quotient (selfJoinSetoid X)

variable [TopologicalSpace X]

instance : TopologicalSpace (SelfJoin X) :=
  inferInstanceAs (TopologicalSpace (Quotient (selfJoinSetoid X)))

variable {X}

/-- The point `t x ⊕ (1 − t) y` of `X * X`. -/
def SelfJoin.mk (x y : X) (t : I) : SelfJoin X := Quotient.mk (selfJoinSetoid X) (x, y, t)

theorem SelfJoin.continuous_mk :
    Continuous fun p : X × X × I => SelfJoin.mk p.1 p.2.1 p.2.2 :=
  continuous_quotient_mk'

theorem SelfJoin.mk_surjective (p : SelfJoin X) : ∃ x y t, SelfJoin.mk x y t = p := by
  induction p using Quotient.inductionOn with
  | h q => exact ⟨q.1, q.2.1, q.2.2, rfl⟩

/-- The exchange `(x, y, t) ↦ (y, x, 1 − t)` on `X × X × [0, 1]`. -/
def swapParams (p : X × X × I) : X × X × I := (p.2.1, p.1, σ p.2.2)

omit [TopologicalSpace X] in
theorem swapParams_rel {p q : X × X × I} (h : selfJoinSetoid X p q) :
    selfJoinSetoid X (swapParams p) (swapParams q) := by
  obtain ⟨ht, h0, h1⟩ := h
  refine ⟨by simp [swapParams, ht], fun h' => h1 fun h'' => h' ?_, fun h' => h0 fun h'' => h' ?_⟩
  · simp [swapParams, h'']
  · simp [swapParams, h'']

/-- The exchange `t x ⊕ (1 − t) y ↦ (1 − t) y ⊕ t x` of `X * X` (Example 5.2.6 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*). -/
def SelfJoin.swap : SelfJoin X → SelfJoin X :=
  Quotient.map' swapParams fun _ _ => swapParams_rel

@[simp] theorem SelfJoin.swap_mk (x y : X) (t : I) :
    SelfJoin.swap (SelfJoin.mk x y t) = SelfJoin.mk y x (σ t) := rfl

theorem SelfJoin.swap_involutive : Function.Involutive (SelfJoin.swap (X := X)) := by
  intro p
  obtain ⟨x, y, t, rfl⟩ := SelfJoin.mk_surjective p
  simp

theorem SelfJoin.continuous_swap : Continuous (SelfJoin.swap (X := X)) :=
  Continuous.quotient_map' (by unfold swapParams; fun_prop) _

/-- The diagonal `{½ y ⊕ ½ y}` of `X * X`. -/
def SelfJoin.diag : Set (SelfJoin X) := {p | ∃ y : X, p = SelfJoin.mk y y ⟨1 / 2, by norm_num⟩}

theorem SelfJoin.swap_mem_diag {p : SelfJoin X} (h : p ∈ SelfJoin.diag) :
    SelfJoin.swap p ∈ SelfJoin.diag := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨y, Quotient.sound ⟨?_, fun _ => rfl, fun _ => rfl⟩⟩
  simp only [swapParams, coe_symm_eq]
  norm_num

end SelfJoin

/-! ### The deleted join of `ℝ^d` -/

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The deleted join `(ℝ^d)^{*2}_Δ = ℝ^d * ℝ^d ∖ {½ y ⊕ ½ y}` of Section 5.5 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*. -/
def EuclideanDeletedJoin (d : ℕ) : Type := {p : SelfJoin (E d) // p ∉ SelfJoin.diag}

instance (d : ℕ) : TopologicalSpace (EuclideanDeletedJoin d) :=
  inferInstanceAs (TopologicalSpace {p : SelfJoin (E d) // p ∉ SelfJoin.diag})

/-- The point of `ℝ^d * ℝ^d` underlying a point of the deleted join. -/
def EuclideanDeletedJoin.pt {d : ℕ} (p : EuclideanDeletedJoin d) : SelfJoin (E d) :=
  Subtype.val (p := fun q : SelfJoin (E d) => q ∉ SelfJoin.diag) p

theorem EuclideanDeletedJoin.pt_not_mem {d : ℕ} (p : EuclideanDeletedJoin d) :
    p.pt ∉ SelfJoin.diag :=
  Subtype.property (p := fun q : SelfJoin (E d) => q ∉ SelfJoin.diag) p

theorem EuclideanDeletedJoin.continuous_pt (d : ℕ) :
    Continuous (EuclideanDeletedJoin.pt (d := d)) :=
  continuous_subtype_val

/-- The exchange of the two factors on the deleted join. -/
def EuclideanDeletedJoin.swap {d : ℕ} (p : EuclideanDeletedJoin d) : EuclideanDeletedJoin d :=
  (⟨SelfJoin.swap p.pt, fun h => p.pt_not_mem (by
    simpa [SelfJoin.swap_involutive p.pt] using SelfJoin.swap_mem_diag h)⟩ :
    {q : SelfJoin (E d) // q ∉ SelfJoin.diag})

theorem EuclideanDeletedJoin.swap_involutive (d : ℕ) :
    Function.Involutive (EuclideanDeletedJoin.swap (d := d)) := fun p =>
  Subtype.ext (SelfJoin.swap_involutive p.pt)

theorem EuclideanDeletedJoin.continuous_swap (d : ℕ) :
    Continuous (EuclideanDeletedJoin.swap (d := d)) :=
  (SelfJoin.continuous_swap.comp (EuclideanDeletedJoin.continuous_pt d)).subtype_mk _

instance (d : ℕ) : MulAction ℤˣ (EuclideanDeletedJoin d) :=
  ofInvolution EuclideanDeletedJoin.swap (EuclideanDeletedJoin.swap_involutive d)

instance (d : ℕ) : ContinuousConstSMul ℤˣ (EuclideanDeletedJoin d) :=
  continuousConstSMul_ofInvolution (EuclideanDeletedJoin.swap_involutive d)
    (EuclideanDeletedJoin.continuous_swap d)

theorem EuclideanDeletedJoin.pt_neg_one_smul {d : ℕ} (p : EuclideanDeletedJoin d) :
    ((-1 : ℤˣ) • p).pt = SelfJoin.swap p.pt := by
  rw [ofInvolution_neg_one_smul (EuclideanDeletedJoin.swap_involutive d)]
  rfl

/-- The test map `(x, y, t) ↦ (2t − 1, t x − (1 − t) y)` on `ℝ^d × ℝ^d × [0, 1]`. -/
def joinTestParams {d : ℕ} (p : E d × E d × I) : Fin (d + 1) → ℝ :=
  Fin.cons (2 * (p.2.2 : ℝ) - 1) fun i => (p.2.2 : ℝ) * p.1 i - (1 - (p.2.2 : ℝ)) * p.2.1 i

theorem continuous_joinTestParams (d : ℕ) : Continuous (joinTestParams (d := d)) := by
  refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
  · simp only [joinTestParams, Fin.cons_zero]
    fun_prop
  · simp only [joinTestParams, Fin.cons_succ]
    have h1 : Continuous fun p : E d × E d × I => p.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_fst
    have h2 : Continuous fun p : E d × E d × I => p.2.1 j :=
      (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
    have ht : Continuous fun p : E d × E d × I => (p.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (ht.mul h1).sub ((continuous_const.sub ht).mul h2)

theorem joinTestParams_rel {d : ℕ} {p q : E d × E d × I} (h : selfJoinSetoid (E d) p q) :
    joinTestParams p = joinTestParams q := by
  obtain ⟨ht, h0, h1⟩ := h
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := q
  simp only at ht h0 h1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [joinTestParams, ht]
  · simp only [joinTestParams, Fin.cons_succ]
    rw [← ht]
    congr 1
    · by_cases h : (t : ℝ) = 0
      · simp [h]
      · rw [h0 h]
    · by_cases h : (t : ℝ) = 1
      · simp [h]
      · rw [h1 h]

/-- The test map `t x ⊕ (1 − t) y ↦ (2t − 1, t x − (1 − t) y)` on `ℝ^d * ℝ^d`. -/
def joinTest {d : ℕ} : SelfJoin (E d) → Fin (d + 1) → ℝ :=
  Quotient.lift joinTestParams fun _ _ => joinTestParams_rel

theorem continuous_joinTest (d : ℕ) : Continuous (joinTest (d := d)) :=
  (continuous_joinTestParams d).quotient_lift _

@[simp] theorem joinTest_mk {d : ℕ} (x y : E d) (t : I) :
    joinTest (SelfJoin.mk x y t) = joinTestParams (x, y, t) := rfl

theorem joinTest_swap {d : ℕ} (p : SelfJoin (E d)) : joinTest (SelfJoin.swap p) = -joinTest p := by
  obtain ⟨x, y, t, rfl⟩ := SelfJoin.mk_surjective p
  rw [SelfJoin.swap_mk, joinTest_mk, joinTest_mk]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [joinTestParams, Fin.cons_zero, Pi.neg_apply, coe_symm_eq]
    ring
  · simp only [joinTestParams, Fin.cons_succ, Pi.neg_apply, coe_symm_eq]
    ring

theorem joinTest_ne_zero {d : ℕ} {p : SelfJoin (E d)} (hp : p ∉ SelfJoin.diag) :
    joinTest p ≠ 0 := by
  obtain ⟨x, y, t, rfl⟩ := SelfJoin.mk_surjective p
  intro h
  rw [joinTest_mk] at h
  have h0 := congrFun h 0
  simp only [joinTestParams, Fin.cons_zero, Pi.zero_apply] at h0
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have hxy : x = y := by
    ext j
    have := congrFun h j.succ
    simp only [joinTestParams, Fin.cons_succ, Pi.zero_apply, ht] at this
    linarith
  subst hxy
  exact hp ⟨x, congrArg _ (Subtype.ext ht)⟩

/-- **The deleted join of `ℝ^d` has index at most `d`** (Lemma 5.5.4 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*): `t x ⊕ (1 − t) y ↦ (2t − 1, t x − (1 − t) y)` is an odd map to
`ℝ^{d+1} ∖ 0`. -/
theorem indexLE_euclideanDeletedJoin (d : ℕ) : IndexLE (EuclideanDeletedJoin d) d := by
  refine indexLE_of_forall_ne_zero (f := fun p => joinTest p.pt)
    ((continuous_joinTest d).comp (EuclideanDeletedJoin.continuous_pt d)) (fun p => ?_)
    (fun p => joinTest_ne_zero p.pt_not_mem)
  rw [p.pt_neg_one_smul, joinTest_swap]

theorem ind_euclideanDeletedJoin_le (d : ℕ) : ind (EuclideanDeletedJoin d) ≤ d :=
  ind_le_iff.mpr (indexLE_euclideanDeletedJoin d)

/-- The `ℤ₂`-map `(ℝ^d)^{*2}_Δ → S^d` of Lemma 5.5.4 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*: the normalized test map. -/
def euclideanDeletedJoinToSphere (d : ℕ) : EquivariantMap ℤˣ (EuclideanDeletedJoin d) (Sphere d) :=
  let u : EuclideanDeletedJoin d → E (d + 1) := fun p => WithLp.toLp 2 (joinTest p.pt)
  have hu : Continuous u := (PiLp.continuous_toLp 2 _).comp
    ((continuous_joinTest d).comp (EuclideanDeletedJoin.continuous_pt d))
  have hne (p : EuclideanDeletedJoin d) : u p ≠ 0 := fun h =>
    joinTest_ne_zero p.pt_not_mem (by simpa [u] using congrArg (WithLp.ofLp) h)
  have hodd (p : EuclideanDeletedJoin d) : u ((-1 : ℤˣ) • p) = -u p := by
    simp only [u, p.pt_neg_one_smul, joinTest_swap]
    rfl
  let F : C(EuclideanDeletedJoin d, Sphere d) :=
    ⟨fun p => ⟨NormedSpace.normalize (u p), by
        rw [mem_sphere_zero_iff_norm]
        exact NormedSpace.norm_normalize_eq_one_iff.mpr (hne p)⟩,
      (((continuous_norm.comp hu).inv₀ fun p => norm_ne_zero_iff.mpr (hne p)).smul hu).subtype_mk _⟩
  { toContinuousMap := F
    map_smul' := fun g p => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · rw [TauCeti.Sphere.neg_one_smul]
        apply Subtype.ext
        change NormedSpace.normalize (u ((-1 : ℤˣ) • p)) = -NormedSpace.normalize (u p)
        rw [hodd, NormedSpace.normalize_neg] }

end TopComb.Z2
