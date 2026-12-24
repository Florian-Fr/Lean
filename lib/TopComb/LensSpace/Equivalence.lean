module

public import TopComb.LensSpace.Hopf
public import TopComb.LensSpace.Circle

/-!
# Equivariant homotopy equivalences between spheres of free representations of `ℤ/m`

Let `n = k + 1 ≥ 1`. For `ℤ/m`-maps `f : S(r₁, …, rₙ) → S(s₁, …, sₙ)` between the unit spheres of
`ℂⁿ` (T. tom Dieck, *Transformation Groups*, II(4.12)):

* `TopComb.LensSphere.degree_mul_prod`: `d(f) r₁ ⋯ rₙ = s₁ ⋯ sₙ` in `ℤ/m`.
* `TopComb.LensSphere.exists_degree_eq`: every solution `d` of `d r₁ ⋯ rₙ = s₁ ⋯ sₙ` is the degree
  of a `ℤ/m`-map.
* `TopComb.LensSphere.isGHomotopic_iff`: `ℤ/m`-maps are `ℤ/m`-homotopic if and only if they have the
  same degree.
* `TopComb.LensSphere.exists_gHomotopyInverse_iff`, `TopComb.LensSphere.exists_homotopyInverse_iff`:
  `f` is a `ℤ/m`-homotopy equivalence, or a homotopy equivalence, if and only if `d(f) = ±1`.
* `TopComb.LensSphere.exists_degree_one_equivalence_iff`: there is a `ℤ/m`-homotopy equivalence of
  degree `1` if and only if `r₁ ⋯ rₙ = s₁ ⋯ sₙ` in `ℤ/m`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti

namespace TopComb

namespace LensSphere

variable {m k : ℕ} [NeZero m] {r s : Fin (k + 1) → (ZMod m)ˣ}

local notation "Γ" => Multiplicative (ZMod m)

omit [NeZero m] in
/-- There are integers `tᵢ` with `rᵢ tᵢ = sᵢ` in `ℤ/m`. -/
theorem exists_exponents (r s : Fin (k + 1) → (ZMod m)ˣ) :
    ∃ t : Fin (k + 1) → ℤ, ∀ i, (r i : ZMod m) * t i = s i := by
  choose t ht using fun i ↦ ZMod.intCast_surjective (((r i)⁻¹ * s i : (ZMod m)ˣ) : ZMod m)
  exact ⟨t, fun i ↦ by rw [ht, ← Units.val_mul, mul_inv_cancel_left]⟩

/-- There is a `ℤ/m`-map between any two of the spheres. -/
theorem nonempty_gMap (r s : Fin (k + 1) → (ZMod m)ˣ) :
    Nonempty (GMap Γ (LensSphere m r) (LensSphere m s)) := by
  obtain ⟨t, ht⟩ := exists_exponents r s
  exact ⟨powGMap r s t ht⟩

omit [NeZero m] in
theorem prod_exponents {t : Fin (k + 1) → ℤ} (ht : ∀ i, (r i : ZMod m) * t i = s i) :
    ((∏ i, t i : ℤ) : ZMod m) * ∏ i, (r i : ZMod m) = ∏ i, (s i : ZMod m) := by
  rw [Int.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, ht]

omit [NeZero m] in
theorem isUnit_prod (r : Fin (k + 1) → (ZMod m)ˣ) : IsUnit (∏ i, (r i : ZMod m)) := by
  rw [← Units.coe_prod]
  exact Units.isUnit _

/-- **The congruence for the degree.** For a `ℤ/m`-map `f : S(r₁, …, rₙ) → S(s₁, …, sₙ)` we have
`d(f) r₁ ⋯ rₙ = s₁ ⋯ sₙ` in `ℤ/m`. -/
theorem degree_mul_prod (f : GMap Γ (LensSphere m r) (LensSphere m s)) :
    (degree f.1 : ZMod m) * ∏ i, (r i : ZMod m) = ∏ i, (s i : ZMod m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Fin.prod_univ_one, Fin.prod_univ_one, mul_comm]
    exact circle_weight_eq f
  · obtain ⟨t, ht⟩ := exists_exponents r s
    have h := degree_modEq_of_one_le hk f (powGMap r s t ht)
    rw [degree_powGMap, ← ZMod.intCast_eq_intCast_iff] at h
    rw [h, prod_exponents ht]

/-- The degrees of two `ℤ/m`-maps `S(r) → S(s)` are congruent modulo `m`. -/
theorem degree_modEq (f g : GMap Γ (LensSphere m r) (LensSphere m s)) :
    degree f.1 ≡ degree g.1 [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  exact (isUnit_prod r).mul_right_cancel ((degree_mul_prod f).trans (degree_mul_prod g).symm)

/-- Every integer `d` with `d r₁ ⋯ rₙ = s₁ ⋯ sₙ` in `ℤ/m` is the degree of a `ℤ/m`-map
`S(r₁, …, rₙ) → S(s₁, …, sₙ)`. -/
theorem exists_degree_eq {d : ℤ}
    (hd : (d : ZMod m) * ∏ i, (r i : ZMod m) = ∏ i, (s i : ZMod m)) :
    ∃ f : GMap Γ (LensSphere m r) (LensSphere m s), degree f.1 = d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨powGMap r s (fun _ ↦ d) fun i ↦ ?_, (degree_powGMap _ _).trans (by simp)⟩
    rw [Fin.prod_univ_one, Fin.prod_univ_one, mul_comm] at hd
    rwa [Subsingleton.elim (α := Fin 1) i 0]
  · obtain ⟨f⟩ := nonempty_gMap r s
    refine exists_degree_eq_of_one_le hk f ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (isUnit_prod r).mul_right_cancel (hd.trans (degree_mul_prod f).symm)

omit [NeZero m] in
/-- A homotopy through `ℤ/m`-maps is a homotopy. -/
theorem homotopic_of_isGHomotopic {X Y G : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f g : C(X, Y)}
    (h : IsGHomotopic G f g) : f.Homotopic g := by
  obtain ⟨F, -, h0, h1⟩ := h
  exact ⟨⟨F, h0, h1⟩⟩

/-- **Classification of the `ℤ/m`-maps**: `ℤ/m`-maps `S(r) → S(s)` are `ℤ/m`-homotopic if and only
if they have the same degree. -/
theorem isGHomotopic_iff (f g : GMap Γ (LensSphere m r) (LensSphere m s)) :
    IsGHomotopic Γ f.1 g.1 ↔ degree f.1 = degree g.1 := by
  refine ⟨fun h ↦ degree_eq_of_homotopic (homotopic_of_isGHomotopic h), fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isGHomotopic_of_circle f g h
  · exact isGHomotopic_of_one_le hk f g h

omit [NeZero m] in
/-- A map with a homotopy inverse has degree `±1`. -/
theorem degree_eq_one_or_neg_one {f : C(LensSphere m r, LensSphere m s)}
    {g : C(LensSphere m s, LensSphere m r)} (h : (g.comp f).Homotopic (ContinuousMap.id _)) :
    degree f = 1 ∨ degree f = -1 := by
  have h1 := (degree_comp g f).symm.trans ((degree_eq_of_homotopic h).trans degree_id)
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h1)

/-- A `ℤ/m`-map of degree `±1` is a `ℤ/m`-homotopy equivalence. -/
theorem exists_gHomotopyInverse (f : GMap Γ (LensSphere m r) (LensSphere m s))
    (hf : degree f.1 = 1 ∨ degree f.1 = -1) :
    ∃ g : GMap Γ (LensSphere m s) (LensSphere m r),
      IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _) ∧
        IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _) := by
  have hd : degree f.1 * degree f.1 = 1 := by rcases hf with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := exists_degree_eq (r := s) (s := r) (d := degree f.1) (by
    rw [← degree_mul_prod f, ← mul_assoc, ← Int.cast_mul, hd, Int.cast_one, one_mul])
  refine ⟨g, (isGHomotopic_iff (g.comp f) GMap.id).2 ?_, (isGHomotopic_iff (f.comp g) GMap.id).2 ?_⟩
  · refine (degree_comp g.1 f.1).trans (Eq.trans ?_ degree_id.symm)
    rw [hg, hd]
  · refine (degree_comp f.1 g.1).trans (Eq.trans ?_ degree_id.symm)
    rw [hg, hd]

/-- A `ℤ/m`-map `S(r) → S(s)` is a `ℤ/m`-homotopy equivalence if and only if its degree is `±1`. -/
theorem exists_gHomotopyInverse_iff (f : GMap Γ (LensSphere m r) (LensSphere m s)) :
    (∃ g : GMap Γ (LensSphere m s) (LensSphere m r),
      IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _) ∧
        IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _)) ↔
      degree f.1 = 1 ∨ degree f.1 = -1 :=
  ⟨fun ⟨_, h, _⟩ ↦ degree_eq_one_or_neg_one (homotopic_of_isGHomotopic h),
    exists_gHomotopyInverse f⟩

/-- A `ℤ/m`-map `S(r) → S(s)` is a homotopy equivalence if and only if its degree is `±1`. -/
theorem exists_homotopyInverse_iff (f : GMap Γ (LensSphere m r) (LensSphere m s)) :
    (∃ g : C(LensSphere m s, LensSphere m r), (g.comp f.1).Homotopic (ContinuousMap.id _) ∧
        (f.1.comp g).Homotopic (ContinuousMap.id _)) ↔ degree f.1 = 1 ∨ degree f.1 = -1 := by
  refine ⟨fun ⟨_, h, _⟩ ↦ degree_eq_one_or_neg_one h, fun h ↦ ?_⟩
  obtain ⟨g, h1, h2⟩ := exists_gHomotopyInverse f h
  exact ⟨g.1, homotopic_of_isGHomotopic h1, homotopic_of_isGHomotopic h2⟩

/-- **The oriented classification.** There is a `ℤ/m`-homotopy equivalence `S(r) → S(s)` of degree
`1` if and only if `r₁ ⋯ rₙ = s₁ ⋯ sₙ` in `ℤ/m`. -/
theorem exists_degree_one_equivalence_iff :
    (∃ f : GMap Γ (LensSphere m r) (LensSphere m s), degree f.1 = 1 ∧
      ∃ g : GMap Γ (LensSphere m s) (LensSphere m r),
        IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _) ∧
          IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _)) ↔
      ∏ i, (r i : ZMod m) = ∏ i, (s i : ZMod m) := by
  constructor
  · rintro ⟨f, hf, -⟩
    have h := degree_mul_prod f
    rwa [hf, Int.cast_one, one_mul] at h
  · intro h
    obtain ⟨f, hf⟩ := exists_degree_eq (r := r) (s := s) (d := 1) (by simpa using h)
    exact ⟨f, hf, exists_gHomotopyInverse f (.inl hf)⟩

end LensSphere

end TopComb
