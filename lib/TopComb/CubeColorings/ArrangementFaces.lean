module

public import TopComb.Arrangement.Deligne.SimplicialArrangement
public import TopComb.Convex.ArrangementFans
import TopComb.CubeColorings.ConeSections

/-!
# The faces of a central arrangement of hyperplanes

The faces of the arrangement of finitely many linear forms `l i` on a real vector space of finite
dimension are the cones of the fan `TopComb.AffineArrangement.fan l`. This module contains the
dimensions of the faces and the incidences that are used for the cellular chains of the fan. They
correspond to the properties of polyhedral subdivisions in H. Wu and N. Yang, arXiv:2607.19276,
Section 4.

## Main definitions

* `TopComb.CubeColorings.faceSubspace`: the linear span of a face.

## Main results

* `TopComb.CubeColorings.eventually_signVector_add_smul`: the signs near a point.
* `TopComb.CubeColorings.exists_two_faces_between`: between two faces whose dimensions differ by two
  there are exactly two faces.
* `TopComb.CubeColorings.exists_two_sides`: in a subspace `S` that is a union of faces, a face whose
  dimension is smaller by one than that of `S` has exactly two sides.
-/

@[expose] public section

open Module Set Filter
open scoped TopComb.SignVector Topology

namespace TopComb.CubeColorings

open AffineArrangement SignVector

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {l : ι → Dual ℝ V} {σ τ : ι → SignType}
  {x y u : V}

/-- The linear span of a face of a central arrangement with the sign vector `σ`: the set of the
common zeros of the forms `l i` with `σ i = 0`. -/
def faceSubspace (l : ι → Dual ℝ V) (σ : ι → SignType) : Submodule ℝ V where
  carrier := {x | ∀ i, σ i = 0 → l i x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by rw [map_smul, hx i hi, smul_zero]

theorem mem_faceSubspace : x ∈ faceSubspace l σ ↔ ∀ i, σ i = 0 → l i x = 0 := Iff.rfl

theorem mem_faceSubspace_signVector (x : V) :
    x ∈ faceSubspace l (signVector (centralForms l) x) := fun _ hi => signVector_eq_zero_iff.1 hi

theorem faceSubspace_le_of_zeros_subset (h : zeros τ ⊆ zeros σ) :
    faceSubspace l σ ≤ faceSubspace l τ := fun _ hx i hi => hx i (h hi)

theorem faceSubspace_mono (h : σ ≤ₛ τ) : faceSubspace l σ ≤ faceSubspace l τ :=
  faceSubspace_le_of_zeros_subset h.zeros_subset

theorem faceSubspace_neg : faceSubspace l (-σ) = faceSubspace l σ :=
  Submodule.ext fun x => by simp [mem_faceSubspace]

theorem signVector_neg (x : V) :
    signVector (centralForms l) (-x) = -signVector (centralForms l) x :=
  funext fun i => by simp [signVector, Left.sign_neg]

theorem signVector_smul {c : ℝ} (hc : 0 < c) (x : V) :
    signVector (centralForms l) (c • x) = signVector (centralForms l) x :=
  funext fun i => by simp [signVector, sign_mul, hc]

/-- The sign vector is zero only at the origin, if the forms have a trivial common kernel. -/
theorem faceSubspace_zero (h : HasTrivialKernel l) : faceSubspace l 0 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx => h x fun i => hx i rfl

/-- A vector of the span of a face with a sign vector that is zero at the same forms. -/
theorem signVector_add_of_mem {t : V} (hσ : ∀ i, σ i = 0 → l i u = 0) {i : ι} (hi : σ i = 0) :
    signVector (centralForms l) (t + u) i = signVector (centralForms l) t i := by
  simp [signVector, hσ i hi]

section Finite

variable [Finite ι]

/-- **The signs near a point**: for small `ε > 0` the point `x + ε u` has the signs of `x`, and at
the forms that vanish at `x` the signs of `u`. -/
theorem eventually_signVector_add_smul (l : ι → Dual ℝ V) (x u : V) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    signVector (centralForms l) (x + ε • u) =
      signVector (centralForms l) x ∘ₛ signVector (centralForms l) u := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, signVector (centralForms l) (x + ε • u) i =
      (signVector (centralForms l) x ∘ₛ signVector (centralForms l) u) i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : l i x = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [comp_of_eq_zero (signVector_eq_zero_iff.2 hi)]
      have hε : 0 < ε := hε
      simp [signVector, hi, sign_mul, hε]
    · have hc : Continuous fun ε : ℝ => l i (x + ε • u) := by
        simp only [map_add, map_smul, smul_eq_mul]
        fun_prop
      have h1 : Tendsto (fun ε : ℝ => l i (x + ε • u)) (𝓝[>] 0) (𝓝 (l i x)) := by
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      rw [comp_of_ne_zero (fun h => hi (signVector_eq_zero_iff.1 h))]
      rcases lt_or_gt_of_ne hi with h2 | h2
      · filter_upwards [h1.eventually (gt_mem_nhds h2)] with ε hε
        exact (sign_neg hε).trans (sign_neg h2).symm
      · filter_upwards [h1.eventually (lt_mem_nhds h2)] with ε hε
        exact (sign_pos hε).trans (sign_pos h2).symm
  exact h.mono fun ε hε => funext hε

/-- A subspace that contains a face contains its span. -/
theorem faceSubspace_le {S : Submodule ℝ V}
    (h : ∀ y, signVector (centralForms l) y = signVector (centralForms l) x → y ∈ S) :
    faceSubspace l (signVector (centralForms l) x) ≤ S := by
  intro u hu
  obtain ⟨ε, h1, hε⟩ := ((eventually_signVector_add_smul l x u).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have h2 : x + ε • u ∈ S := h _ <| h1.trans <| funext fun i => by
    by_cases hi : signVector (centralForms l) x i = 0
    · rw [comp_of_eq_zero hi, hi, signVector_eq_zero_iff.2 (hu i hi)]
    · rw [comp_of_ne_zero hi]
  have h3 := S.smul_mem ε⁻¹ (S.sub_mem h2 (h x rfl))
  rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h3

/-- The span of the closed face with the sign vector of `x`. -/
theorem span_signCone (x : V) : Submodule.span ℝ
    (signCone l (signVector (centralForms l) x) : Set V) =
      faceSubspace l (signVector (centralForms l) x) := by
  refine le_antisymm (Submodule.span_le.2 fun y hy i hi => (mem_signCone_iff.1 hy i).2 hi)
    (faceSubspace_le fun y hy => Submodule.subset_span ?_)
  exact mem_signCone.2 (hy ▸ Conforms.refl _)

end Finite

/-! ### Faces between two faces -/

theorem finrank_lt_of_mem [FiniteDimensional ℝ V] {S T : Submodule ℝ V} (h : S ≤ T) (hu : u ∈ T)
    (hu' : u ∉ S) : finrank ℝ S < finrank ℝ T :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h fun h' => hu' (h' ▸ hu))

/-- A subspace with a dimension greater by two is spanned by the smaller one and two vectors. -/
theorem exists_eq_add_smul_add_smul [FiniteDimensional ℝ V] {S T : Submodule ℝ V} (h : S ≤ T)
    (hd : finrank ℝ T = finrank ℝ S + 2) {s u r : V} (hs : s ∈ T) (hu : u ∈ T) (hs' : s ∉ S)
    (hu' : ∀ a : ℝ, u + a • s ∉ S) (hr : r ∈ T) :
    ∃ a b : ℝ, ∃ w ∈ S, r = a • s + b • u + w := by
  have h1 : finrank ℝ S < finrank ℝ (S ⊔ ℝ ∙ s : Submodule ℝ V) :=
    finrank_lt_of_mem le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)) hs'
  have h2 : u ∉ S ⊔ ℝ ∙ s := fun h => by
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact hu' (-a) (by simpa using hw)
  have h3 := finrank_lt_of_mem (le_sup_left : S ⊔ ℝ ∙ s ≤ S ⊔ ℝ ∙ s ⊔ ℝ ∙ u)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)) h2
  have h4 : S ⊔ ℝ ∙ s ⊔ ℝ ∙ u = T := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (by omega)
    simp [h, hs, hu, Submodule.span_singleton_le_iff_mem]
  rw [← h4] at hr
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hr
  obtain ⟨w, hw, z', hz', rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨a, b, w, hw, by abel⟩

variable [Finite ι] [FiniteDimensional ℝ V]

/-- **Faces of codimension two**: if the dimension of the face `σ` is greater by two than that of
its face `τ`, then there are exactly two faces of the dimension between them that lie between `τ`
and `σ`. For `τ = 0` this says that a cone of dimension two has two rays. -/
theorem exists_two_faces_between {τ σ : Face (centralForms l)} (h : τ ≤ σ)
    (hd : finrank ℝ (faceSubspace l σ.signs) = finrank ℝ (faceSubspace l τ.signs) + 2) :
    ∃ ρ₁ ρ₂ : Face (centralForms l), ρ₁ ≠ ρ₂ ∧ ∀ ρ, (τ ≤ ρ ∧ ρ ≤ σ ∧
      finrank ℝ (faceSubspace l ρ.signs) = finrank ℝ (faceSubspace l τ.signs) + 1) ↔
        ρ = ρ₁ ∨ ρ = ρ₂ := by
  obtain ⟨t, rfl⟩ := exists_faceOf_eq τ
  obtain ⟨s, rfl⟩ := exists_faceOf_eq σ
  set T := faceSubspace l (signVector (centralForms l) t)
  set F := faceSubspace l (signVector (centralForms l) s)
  replace hd : finrank ℝ F = finrank ℝ T + 2 := hd
  have hTF : T ≤ F := faceSubspace_mono h
  have hsF : s ∈ F := mem_faceSubspace_signVector s
  -- the forms that vanish on the smaller face but not on the larger one, with the signs of `s`
  let I := {i // l i t = 0 ∧ l i s ≠ 0}
  let g : I → V → ℝ := fun i x => l i.1 x / l i.1 s
  have hgs : ∀ i, g i s = 1 := fun i => div_self i.2.2
  have hg : ∀ i (a b : ℝ) x y w, w ∈ T → g i (a • x + b • y + w) = a * g i x + b * g i y := by
    intro i a b x y w hw
    simp only [g, map_add, map_smul, smul_eq_mul, hw i.1 (signVector_eq_zero_iff.2 i.2.1)]
    ring
  have hgT : ∀ x ∈ F, (∀ i, g i x = 0) → x ∈ T := by
    intro x hx h0 i hi
    by_cases his : l i s = 0
    · exact hx i (signVector_eq_zero_iff.2 his)
    · exact (div_eq_zero_iff.1 (h0 ⟨i, signVector_eq_zero_iff.1 hi, his⟩)).resolve_right his
  have hgT' : ∀ x ∈ T, ∀ i, g i x = 0 := fun x hx i => by
    simp only [g, hx i.1 (signVector_eq_zero_iff.2 i.2.1), zero_div]
  have hsT : s ∉ T := fun h' => by
    have h1 : F ≤ T := faceSubspace_le fun y hy i hi => by
      have h1 : signVector (centralForms l) y i = 0 := by
        rw [hy]
        exact signVector_eq_zero_iff.2 (h' i hi)
      exact signVector_eq_zero_iff.1 h1
    have := Submodule.finrank_mono h1
    omega
  -- a vector on which these forms take values of both signs
  obtain ⟨u, huF, ⟨i₁, h₁⟩, i₂, h₂⟩ : ∃ u ∈ F, (∃ i, 0 < g i u) ∧ ∃ i, g i u < 0 := by
    obtain ⟨i₁, -⟩ : ∃ i, g i s ≠ 0 := by
      by_contra! h0
      exact hsT (hgT s hsF h0)
    obtain ⟨u₁, h1, h2⟩ : ∃ u₁ ∈ F, u₁ ∉ T ⊔ ℝ ∙ s := by
      by_contra! h1
      have h2 := Submodule.finrank_mono (show F ≤ T ⊔ ℝ ∙ s from h1)
      have h3 := Submodule.finrank_add_le_finrank_add_finrank T (ℝ ∙ s)
      have h4 := finrank_span_le_card (R := ℝ) ({s} : Set V)
      simp only [toFinset_singleton, Finset.card_singleton] at h4
      omega
    have h0F : u₁ + (-g i₁ u₁) • s ∈ F := add_mem h1 (F.smul_mem _ hsF)
    have h3 : ∀ i, g i (u₁ + (-g i₁ u₁) • s) = g i u₁ - g i₁ u₁ := fun i => by
      have := hg i 1 (-g i₁ u₁) u₁ s 0 (zero_mem _)
      simp only [one_smul, add_zero, hgs] at this
      rw [this]
      ring
    obtain ⟨i₂, h4⟩ : ∃ i, g i u₁ - g i₁ u₁ ≠ 0 := by
      by_contra! h5
      refine h2 (Submodule.mem_sup.2 ⟨_, hgT _ h0F fun i => (h3 i).trans (h5 i), g i₁ u₁ • s,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s), ?_⟩)
      rw [neg_smul, neg_add_cancel_right]
    -- the sign `e` and a small multiple of `s` make both signs occur
    have key : ∀ e : ℝ, e * (g i₂ u₁ - g i₁ u₁) < 0 →
        ∃ u ∈ F, (∃ i, 0 < g i u) ∧ ∃ i, g i u < 0 := fun e he => by
      have h5 : ∀ i, g i (e • (u₁ + (-g i₁ u₁) • s) + (-(e * (g i₂ u₁ - g i₁ u₁)) / 2) • s) =
          e * (g i u₁ - g i₁ u₁) - e * (g i₂ u₁ - g i₁ u₁) / 2 := fun i => by
        have := hg i e (-(e * (g i₂ u₁ - g i₁ u₁)) / 2) (u₁ + (-g i₁ u₁) • s) s 0 (zero_mem _)
        rw [add_zero, h3, hgs] at this
        rw [this]
        ring
      exact ⟨_, add_mem (F.smul_mem e h0F) (F.smul_mem _ hsF),
        ⟨i₁, by rw [h5]; linarith⟩, i₂, by rw [h5]; linarith⟩
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · exact key 1 (by linarith)
    · exact key (-1) (by linarith)
  have hgx : ∀ i (x : ℝ), g i (s + x • u) = 1 + g i u * x := fun i x => by
    have := hg i 1 x s u 0 (zero_mem _)
    rw [one_smul, add_zero, hgs] at this
    rw [this]
    ring
  have hxT : ∀ x : ℝ, s + x • u ∉ T := fun x h' => by
    have h1 := (hgx i₁ x).symm.trans (hgT' _ h' i₁)
    have h2 := (hgx i₂ x).symm.trans (hgT' _ h' i₂)
    rcases le_total 0 x with hx | hx <;> nlinarith
  obtain ⟨p, q, hpq, hx⟩ := exists_two_boundary_points (fun _ : I => (1 : ℝ)) (fun i => g i u)
    (fun _ => one_pos) ⟨i₁, h₁⟩ ⟨i₂, h₂⟩
  -- the face above `τ` in the direction of `s + x u`
  have hR : ∀ x : ℝ, ∃ ρ : Face (centralForms l), ρ.signs =
      signVector (centralForms l) t ∘ₛ signVector (centralForms l) (s + x • u) := fun x => by
    obtain ⟨ε, hε⟩ := (eventually_signVector_add_smul l t (s + x • u)).exists
    exact ⟨faceOf _ _, hε⟩
  choose R hR using hR
  have hRT : ∀ x, T ≤ faceSubspace l (R x).signs := fun x =>
    faceSubspace_mono (by rw [hR]; exact conforms_comp _ _)
  have hRx : ∀ x, s + x • u ∈ faceSubspace l (R x).signs := fun x i hi => by
    rw [hR, comp_eq_zero_iff] at hi
    exact signVector_eq_zero_iff.1 hi.2
  have hRs : ∀ x i, 1 + g i u * x = 0 → s ∉ faceSubspace l (R x).signs := fun x i hi h' => by
    refine i.2.2 (h' i.1 ?_)
    rw [hR, comp_eq_zero_iff]
    refine ⟨signVector_eq_zero_iff.2 i.2.1, signVector_eq_zero_iff.2 ?_⟩
    exact (div_eq_zero_iff.1 ((hgx i x).trans hi)).resolve_right i.2.2
  refine ⟨R p, R q, fun hpq' => ?_, fun ρ => ⟨?_, ?_⟩⟩
  · obtain ⟨-, i, hi⟩ := (hx p).2 (Or.inl rfl)
    refine hRs p i hi ?_
    have h1 := hRx p
    have h2 := hpq' ▸ hRx q
    have h3 : (q - p)⁻¹ • (q • (s + p • u) - p • (s + q • u)) = s := by
      have : q • (s + p • u) - p • (s + q • u) = (q - p) • s := by module
      rw [this, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hpq.symm), one_smul]
    rw [← h3]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
  · rintro ⟨hτρ, hρσ, hdρ⟩
    obtain ⟨r, rfl⟩ := exists_faceOf_eq ρ
    replace hdρ : finrank ℝ (faceSubspace l (signVector (centralForms l) r)) =
      finrank ℝ T + 1 := hdρ
    have hrF : r ∈ F := faceSubspace_mono hρσ (mem_faceSubspace_signVector r)
    have hrT : r ∉ T := fun h' => by
      have h1 : faceSubspace l (signVector (centralForms l) r) ≤ T :=
        faceSubspace_le_of_zeros_subset fun i hi => signVector_eq_zero_iff.2 (h' i hi)
      have := Submodule.finrank_mono h1
      omega
    have hus : ∀ a : ℝ, u + a • s ∉ T := fun a h' => by
      have h1 : ∀ i, g i u + a = 0 := fun i => by
        have := hg i 1 a u s 0 (zero_mem _)
        rw [one_smul, add_zero, hgs] at this
        have h2 := hgT' _ h' i
        linarith
      linarith [h1 i₁, h1 i₂]
    obtain ⟨a, b, w, hw, hr⟩ := exists_eq_add_smul_add_smul hTF hd hsF huF hsT hus hrF
    have hgr : ∀ i, g i r = a + b * g i u := fun i => by
      rw [hr, hg i a b s u w hw, hgs, mul_one]
    have hgr0 : ∀ i, 0 ≤ g i r := fun i => by
      by_cases hi : l i.1 r = 0
      · simp [g, hi]
      · have h1 : SignType.sign (l i.1 r) = SignType.sign (l i.1 s) :=
          hρσ i.1 fun h' => hi (signVector_eq_zero_iff.1 h')
        rcases lt_or_gt_of_ne i.2.2 with h2 | h2
        · rw [sign_neg h2, sign_eq_neg_one_iff] at h1
          exact div_nonneg_of_nonpos h1.le h2.le
        · rw [sign_pos h2, sign_eq_one_iff] at h1
          exact div_nonneg h1.le h2.le
    have ha : 0 < a := by
      have h1 := hgr i₁ ▸ hgr0 i₁
      have h2 := hgr i₂ ▸ hgr0 i₂
      have h3 : 0 ≤ a := by rcases le_total 0 b with hb | hb <;> nlinarith
      refine h3.lt_of_ne fun h0 => hrT ?_
      have h4 : b = 0 := by
        rcases lt_trichotomy b 0 with hb | hb | hb
        · nlinarith
        · exact hb
        · nlinarith
      rw [hr, ← h0, h4]
      simpa using hw
    have hgr' : ∀ i, 1 + g i u * (b / a) = g i r / a := fun i => by
      rw [hgr]
      field_simp
    have hρ : faceOf (centralForms l) r = R (b / a) := by
      refine Face.ext (funext fun i => ?_)
      rw [hR, signs_faceOf]
      by_cases hi : signVector (centralForms l) t i = 0
      · have h1 : r = a • (s + (b / a) • u) + w := by
          rw [hr, smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
        rw [comp_of_eq_zero hi, h1, signVector_add_of_mem hw hi, signVector_smul ha]
      · rw [comp_of_ne_zero hi]
        exact (hτρ i hi).symm
    rw [hρ]
    refine ((hx (b / a)).1 ⟨fun i => ?_, ?_⟩).imp (congrArg R) (congrArg R)
    · rw [hgr']
      exact div_nonneg (hgr0 i) ha.le
    · by_contra! h0
      have h1 : faceOf (centralForms l) r = faceOf (centralForms l) s := by
        refine Face.ext (hρσ.eq_of_zeros_subset fun i hi => ?_)
        by_contra his
        have hit : signVector (centralForms l) t i = 0 := by
          by_contra hit
          exact hit ((hτρ i hit).trans hi)
        refine h0 ⟨i, signVector_eq_zero_iff.1 hit, fun h' => his (signVector_eq_zero_iff.2 h')⟩ ?_
        rw [hgr', div_eq_zero_iff]
        refine Or.inl (div_eq_zero_iff.2 (Or.inl ?_))
        exact signVector_eq_zero_iff.1 hi
      have h2 : finrank ℝ F = finrank ℝ T + 1 := by
        rw [← hdρ]
        exact congrArg (fun ρ : Face (centralForms l) => finrank ℝ (faceSubspace l ρ.signs)) h1.symm
      omega
  · intro h'
    obtain ⟨x, rfl, hx1⟩ : ∃ x, ρ = R x ∧ (x = p ∨ x = q) := by
      rcases h' with h' | h'
      · exact ⟨p, h', Or.inl rfl⟩
      · exact ⟨q, h', Or.inr rfl⟩
    obtain ⟨h1, i, hi⟩ := (hx x).2 hx1
    have h2 : R x ≤ faceOf (centralForms l) s := by
      intro k hk
      rw [hR] at hk ⊢
      by_cases hkt : signVector (centralForms l) t k = 0
      · rw [comp_of_eq_zero hkt] at hk ⊢
        have hk' : l k (s + x • u) ≠ 0 := fun h' => hk (signVector_eq_zero_iff.2 h')
        have hks : l k s ≠ 0 := fun h' =>
          hk' (add_mem hsF (F.smul_mem x huF) k (signVector_eq_zero_iff.2 h'))
        have h3 : 0 < l k (s + x • u) / l k s :=
          (hgx ⟨k, signVector_eq_zero_iff.1 hkt, hks⟩ x ▸ h1 _).lt_of_ne'
            (div_ne_zero hk' hks)
        change SignType.sign (l k (s + x • u)) = SignType.sign (l k s)
        rcases lt_or_gt_of_ne hks with h4 | h4
        · have h5 : l k (s + x • u) < 0 := by
            by_contra! h5
            exact h3.not_ge (div_nonpos_of_nonneg_of_nonpos h5 h4.le)
          rw [sign_neg h4, sign_neg h5]
        · rw [sign_pos h4, sign_pos ((div_pos_iff_of_pos_right h4).1 h3)]
      · rw [comp_of_ne_zero hkt]
        exact h k hkt
    refine ⟨by rw [Face.le_iff, hR]; exact conforms_comp _ _, h2, ?_⟩
    have h3 := finrank_lt_of_mem (hRT x) (hRx x) (hxT x)
    have h4 : finrank ℝ (faceSubspace l (R x).signs) < finrank ℝ F :=
      finrank_lt_of_mem (faceSubspace_mono h2) hsF (hRs x i hi)
    change _ = finrank ℝ T + 1
    omega

/-- **Two sides**: let the subspace `S` be a union of faces, and let `x` be a point of a face that
spans a hyperplane of `S`. Let `u` be a vector of `S` outside this hyperplane. Then every face in
`S` of the full dimension above the face of `x` contains for all small `ε > 0` one of the points `x
+ ε u` and `x - ε u`. These points lie in different faces, which have the dimension of `S`. -/
theorem exists_two_sides {S : Submodule ℝ V}
    (hS : ∀ x ∈ S, ∀ y, signVector (centralForms l) y = signVector (centralForms l) x → y ∈ S)
    (hxS : x ∈ S)
    (hd : finrank ℝ S = finrank ℝ (faceSubspace l (signVector (centralForms l) x)) + 1)
    (hu : u ∈ S) (hu' : u ∉ faceSubspace l (signVector (centralForms l) x)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      faceOf (centralForms l) (x + ε • u) ≠ faceOf (centralForms l) (x - ε • u) ∧
      ∀ ρ : Face (centralForms l), (faceOf (centralForms l) x ≤ ρ ∧
        faceSubspace l ρ.signs = S) ↔
          ρ = faceOf (centralForms l) (x + ε • u) ∨ ρ = faceOf (centralForms l) (x - ε • u) := by
  have hxs := faceSubspace_le (l := l) (hS x hxS)
  -- the face on the side of a vector outside the hyperplane
  have hside : ∀ w ∈ S, w ∉ faceSubspace l (signVector (centralForms l) x) → ∀ ε : ℝ,
      signVector (centralForms l) (x + ε • w) =
        signVector (centralForms l) x ∘ₛ signVector (centralForms l) w →
      faceOf (centralForms l) x ≤ faceOf (centralForms l) (x + ε • w) ∧
        faceSubspace l (faceOf (centralForms l) (x + ε • w)).signs = S := by
    intro w hw hw' ε hε
    have h1 : faceSubspace l (faceOf (centralForms l) (x + ε • w)).signs ≤ S :=
      faceSubspace_le (hS _ (add_mem hxS (S.smul_mem ε hw)))
    have h2 : signVector (centralForms l) x ≤ₛ signVector (centralForms l) (x + ε • w) :=
      hε ▸ conforms_comp _ _
    refine ⟨h2, Submodule.eq_of_le_of_finrank_le h1 ?_⟩
    rw [hd]
    refine finrank_lt_of_mem (faceSubspace_mono h2) (u := w) (fun i hi => ?_) hw'
    exact signVector_eq_zero_iff.1 (comp_eq_zero_iff.1 ((congrFun hε i).symm.trans hi)).2
  have hnu : -u ∉ faceSubspace l (signVector (centralForms l) x) := fun h => hu' (by simpa using h)
  filter_upwards [eventually_signVector_add_smul l x u, eventually_signVector_add_smul l x (-u)]
    with ε h1 h2
  have h3 := hside u hu hu' ε h1
  have h4 := hside (-u) (S.neg_mem hu) hnu ε h2
  rw [smul_neg, ← sub_eq_add_neg] at h2 h4
  refine ⟨fun h => hu' fun i hi => ?_, fun ρ => ⟨fun h => ?_, ?_⟩⟩
  · have h5 := congrFun (h1.symm.trans ((congrArg Face.signs h).trans h2)) i
    rw [comp_of_eq_zero hi, comp_of_eq_zero hi, signVector_neg] at h5
    have h6 : ∀ s : SignType, s = -s → s = 0 := by decide
    exact signVector_eq_zero_iff.1 (h6 _ h5)
  · obtain ⟨h5, h6⟩ := h
    obtain ⟨r, rfl⟩ := exists_faceOf_eq ρ
    have hrS : r ∈ S := h6 ▸ mem_faceSubspace_signVector r
    have hr' : r ∉ faceSubspace l (signVector (centralForms l) x) := fun h7 => by
      have h8 : faceSubspace l (signVector (centralForms l) r) ≤ _ :=
        faceSubspace_le_of_zeros_subset fun i hi => signVector_eq_zero_iff.2 (h7 i hi)
      have h9 := Submodule.finrank_mono (h6 ▸ h8)
      omega
    -- the coordinate of `r` in the direction of `u`
    obtain ⟨a, w, hw, hr⟩ : ∃ a : ℝ, ∃ w ∈ faceSubspace l (signVector (centralForms l) x),
        r = a • u + w := by
      have h7 := finrank_lt_of_mem (le_sup_left : _ ≤ faceSubspace l
        (signVector (centralForms l) x) ⊔ ℝ ∙ u)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)) hu'
      have h8 : faceSubspace l (signVector (centralForms l) x) ⊔ ℝ ∙ u = S := by
        refine Submodule.eq_of_le_of_finrank_le ?_ (by omega)
        simp [hxs, hu, Submodule.span_singleton_le_iff_mem]
      rw [← h8] at hrS
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hrS
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨a, w, hw, add_comm _ _⟩
    have key : ∀ z : V, ∀ b : ℝ, 0 < b → r = b • z + w → signVector (centralForms l) r =
        signVector (centralForms l) x ∘ₛ signVector (centralForms l) z := fun z b hb hz => by
      funext i
      by_cases hi : signVector (centralForms l) x i = 0
      · rw [comp_of_eq_zero hi, hz, signVector_add_of_mem hw hi, signVector_smul hb]
      · rw [comp_of_ne_zero hi]
        exact (h5 i hi).symm
    rcases lt_trichotomy a 0 with ha | ha | ha
    · refine Or.inr (Face.ext ((key (-u) (-a) (neg_pos.2 ha) (by simpa using hr)).trans h2.symm))
    · refine absurd ?_ hr'
      rw [hr, ha]
      simpa using hw
    · exact Or.inl (Face.ext ((key u a ha hr).trans h1.symm))
  · rintro (rfl | rfl)
    exacts [h3, h4]

end TopComb.CubeColorings
