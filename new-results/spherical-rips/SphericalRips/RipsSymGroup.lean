import SphericalRips.RipsLift
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Orthogonal symmetry groups of finite configurations

For a configuration `x : ι → ℝ^m` we define

* `symmGroup x`: the orthogonal maps preserving the point set `range x` (the *orthogonal
  symmetry group* of the manuscript, Lemma `lem:stack` and Section `sec:second`);
* `symmGroupPlus x`: its orientation-preserving subgroup `G⁺_X` (determinant one), the
  structure group of the disk bundles `SO(d) ×_{G⁺} P(X)` of Lemma `lem:attach`;
* `symmPerm`: for injective `x`, the induced permutation of the labels, through which `G⁺_X`
  acts on the balancing polytope `P(X)` by permuting coordinates (`balanced_comp_symmPerm`).

When `x` spans, `symmPerm` is injective and its image is the group of label permutations
preserving the Gram matrix (`range_symmPerm`, using the Gram-rigidity theorem of TauCeti); this
is the principle "every permutation of the points preserving the Gram matrix is realized by a
unique orthogonal map" of the proof of `prop:nopent`. `symmEquivOf` turns an injective
action `K →* Perm ι` with image the Gram-preserving permutations into `K ≃* symmGroup x`.

Determinants: an element of odd order has determinant one (`isoDet_eq_one_of_pow_odd`), and a
symmetry exchanging two points `x a, x b` and fixing a set of points orthogonal to `x a - x b`
which together with `x a, x b` spans is the hyperplane reflection in `(x a - x b)ᗮ`, of
determinant `-1` (`isoDet_eq_neg_one_of_swap`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The orthogonal group of `ℝ^m`, as linear isometric equivalences. -/
abbrev OrthEu (m : ℕ) := Eu m ≃ₗᵢ[ℝ] Eu m

section General

variable {m : ℕ}

@[simp] theorem orthEu_mul_apply (g h : OrthEu m) (v : Eu m) : (g * h) v = g (h v) := rfl

@[simp] theorem orthEu_one_apply (v : Eu m) : (1 : OrthEu m) v = v := rfl

@[simp] theorem orthEu_inv_apply_self (g : OrthEu m) (v : Eu m) : g (g⁻¹ v) = v :=
  g.apply_symm_apply v

@[simp] theorem orthEu_inv_self_apply (g : OrthEu m) (v : Eu m) : g⁻¹ (g v) = v :=
  g.symm_apply_apply v

/-- The determinant of an orthogonal map, as a monoid homomorphism. -/
def isoDet (m : ℕ) : OrthEu m →* ℝ where
  toFun g := LinearMap.det (g.toLinearEquiv : Eu m →ₗ[ℝ] Eu m)
  map_one' := by
    have : ((1 : OrthEu m).toLinearEquiv : Eu m →ₗ[ℝ] Eu m) = LinearMap.id := by
      ext v; rfl
    rw [this, LinearMap.det_id]
  map_mul' g h := by
    have : ((g * h).toLinearEquiv : Eu m →ₗ[ℝ] Eu m) =
        (g.toLinearEquiv : Eu m →ₗ[ℝ] Eu m) ∘ₗ (h.toLinearEquiv : Eu m →ₗ[ℝ] Eu m) := by
      ext v; rfl
    rw [this, LinearMap.det_comp]

theorem isoDet_apply (g : OrthEu m) :
    isoDet m g = LinearMap.det (g.toLinearEquiv : Eu m →ₗ[ℝ] Eu m) := rfl

/-- The rotation subgroup `SO(m)` (determinant one). -/
def detOne (m : ℕ) : Subgroup (OrthEu m) where
  carrier := {g | isoDet m g = 1}
  mul_mem' {g h} hg hh := by
    change isoDet m (g * h) = 1; change isoDet m g = 1 at hg; change isoDet m h = 1 at hh
    rw [map_mul, hg, hh, one_mul]
  one_mem' := by change isoDet m 1 = 1; simp
  inv_mem' {g} hg := by
    change isoDet m g = 1 at hg; change isoDet m g⁻¹ = 1
    have := (isoDet m).map_mul g⁻¹ g
    rw [inv_mul_cancel, map_one, hg, mul_one] at this
    exact this.symm

theorem mem_detOne {g : OrthEu m} : g ∈ detOne m ↔ isoDet m g = 1 := Iff.rfl

/-- An orthogonal map of odd order has determinant one. -/
theorem isoDet_eq_one_of_pow_odd {g : OrthEu m} {n : ℕ} (hn : Odd n) (h : g ^ n = 1) :
    isoDet m g = 1 := by
  have e : isoDet m g ^ n = 1 := by rw [← map_pow, h, map_one]
  rcases le_or_gt 0 (isoDet m g) with h0 | h0
  · exact (pow_eq_one_iff_of_nonneg h0 (by obtain ⟨k, rfl⟩ := hn; omega)).mp e
  · exact absurd e (by have := hn.pow_neg h0 (n := n); linarith)

/-- The hyperplane reflection exchanging two vectors of equal norm. -/
def reflSwap (u v : Eu m) : OrthEu m := (ℝ ∙ (u - v))ᗮ.reflection

theorem reflSwap_apply_left {u v : Eu m} (h : ‖u‖ = ‖v‖) : reflSwap u v u = v :=
  Submodule.reflection_sub h

theorem reflSwap_apply_right {u v : Eu m} (h : ‖u‖ = ‖v‖) : reflSwap u v v = u := by
  have h1 := reflSwap_apply_left h
  calc reflSwap u v v = reflSwap u v (reflSwap u v u) := by rw [h1]
  _ = u := Submodule.reflection_reflection _ u

theorem reflSwap_apply_of_inner {u v w : Eu m} (h : ⟪u - v, w⟫ = 0) : reflSwap u v w = w :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)

/-- A hyperplane reflection has determinant `-1`. -/
theorem isoDet_reflSwap {u v : Eu m} (h : u ≠ v) : isoDet m (reflSwap u v) = -1 := by
  rw [isoDet_apply, reflSwap, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (sub_ne_zero.mpr h), pow_one]

/-- Two orthogonal maps agreeing on a spanning set are equal. -/
theorem orthEu_ext_of_span {s : Set (Eu m)} (hs : Submodule.span ℝ s = ⊤) {g h : OrthEu m}
    (hgh : ∀ v ∈ s, g v = h v) : g = h := by
  have := LinearMap.eqOn_span' (f := (g.toLinearEquiv : Eu m →ₗ[ℝ] Eu m))
    (g := (h.toLinearEquiv : Eu m →ₗ[ℝ] Eu m)) (s := s) hgh
  rw [hs] at this
  exact LinearIsometryEquiv.ext fun v => this (Submodule.mem_top (x := v))

/-- **Reflection criterion.** An orthogonal map exchanging two distinct points of equal norm and
fixing a family of points orthogonal to their difference, which together with them spans, is the
reflection in the hyperplane orthogonal to the difference; in particular its determinant is
`-1`. -/
theorem eq_reflSwap_of_swap {g : OrthEu m} {u v : Eu m} {T : Set (Eu m)}
    (huv : ‖u‖ = ‖v‖) (hgu : g u = v) (hgv : g v = u)
    (hT : ∀ w ∈ T, g w = w ∧ ⟪u - v, w⟫ = 0)
    (hspan : Submodule.span ℝ (insert u (insert v T)) = ⊤) : g = reflSwap u v := by
  refine orthEu_ext_of_span hspan fun w hw => ?_
  rcases hw with rfl | rfl | hw
  · rw [hgu, reflSwap_apply_left huv]
  · rw [hgv, reflSwap_apply_right huv]
  · rw [(hT w hw).1, reflSwap_apply_of_inner (hT w hw).2]

theorem isoDet_eq_neg_one_of_swap {g : OrthEu m} {u v : Eu m} {T : Set (Eu m)} (hne : u ≠ v)
    (huv : ‖u‖ = ‖v‖) (hgu : g u = v) (hgv : g v = u)
    (hT : ∀ w ∈ T, g w = w ∧ ⟪u - v, w⟫ = 0)
    (hspan : Submodule.span ℝ (insert u (insert v T)) = ⊤) : isoDet m g = -1 := by
  rw [eq_reflSwap_of_swap huv hgu hgv hT hspan, isoDet_reflSwap hne]

end General

/-! ## Spanning lemmas -/

section Span

variable {m : ℕ}

/-- The linear embedding `v ↦ (v, 0)`. -/
def appL (m : ℕ) : Eu m →ₗ[ℝ] Eu (m + 1) where
  toFun v := app v 0
  map_add' v w := by rw [app_add, add_zero]
  map_smul' c v := by rw [smul_app, mul_zero]; rfl

/-- Lifting preserves spanning: if `S` spans `ℝ^m`, `s ≠ 0` and `c ≠ 0`, then the points
`(s v, h)` for `v ∈ S` together with `(0, c)` span `ℝ^{m+1}`. -/
theorem span_lift_eq_top {S : Set (Eu m)} (hS : Submodule.span ℝ S = ⊤) {s c h : ℝ}
    (hs : s ≠ 0) (hc : c ≠ 0) :
    Submodule.span ℝ (insert (app 0 c) ((fun v => app (s • v) h) '' S)) = ⊤ := by
  set T := insert (app 0 c) ((fun v => app (s • v) h) '' S)
  have hapex : app 0 c ∈ Submodule.span ℝ T := Submodule.subset_span (Set.mem_insert _ _)
  have h0 : ∀ v ∈ S, app v 0 ∈ Submodule.span ℝ T := by
    intro v hv
    have h1 : app (s • v) h ∈ Submodule.span ℝ T :=
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩)
    have e : app v 0 = s⁻¹ • (app (s • v) h + (-(h / c)) • app 0 c) := by
      rw [smul_app, app_add, smul_app, smul_zero, add_zero, smul_smul, inv_mul_cancel₀ hs,
        one_smul]
      congr 1; field_simp; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ hapex))
  have himg : Submodule.map (appL m) ⊤ ≤ Submodule.span ℝ T := by
    rw [← hS, ← Submodule.span_image, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h0 v hv
  rw [eq_top_iff]
  intro y _
  rw [app_init_last y]
  have e : app (init y) (last y) = appL m (init y) + (last y / c) • app 0 c := by
    simp only [appL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_app, app_add, smul_zero, add_zero, zero_add]; congr 1; field_simp
  rw [e]
  exact Submodule.add_mem _ (himg ⟨init y, Submodule.mem_top, rfl⟩)
    (Submodule.smul_mem _ _ hapex)

/-- Unit vectors with a common pairwise inner product `c ≠ 1` and `1 + (N-1)c ≠ 0` are linearly
independent. -/
theorem linearIndependent_of_inner_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    {y : κ → Eu m} {c : ℝ} (hy : ∀ i, ⟪y i, y i⟫ = 1) (hc : ∀ i j, i ≠ j → ⟪y i, y j⟫ = c)
    (hc1 : c ≠ 1) (hN : 1 + ((Fintype.card κ : ℝ) - 1) * c ≠ 0) : LinearIndependent ℝ y := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set S := ∑ i, g i
  have key : ∀ j, g j * (1 - c) + c * S = 0 := by
    intro j
    have := congrArg (fun v => ⟪v, y j⟫) hg
    simp only [inner_zero_left, sum_inner, real_inner_smul_left] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hy j] at this
    have e : ∑ i ∈ univ.erase j, g i * ⟪y i, y j⟫ = ∑ i ∈ univ.erase j, g i * c :=
      Finset.sum_congr rfl fun i hi => by rw [hc i j (Finset.ne_of_mem_erase hi)]
    rw [e, ← Finset.sum_mul] at this
    have hS : ∑ i ∈ univ.erase j, g i = S - g j := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    rw [hS] at this; linarith
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hall : ∀ j, g j = -(c * S) / (1 - c) := by
    intro j; field_simp; linarith [key j]
  have hSsum : S = (Fintype.card κ : ℝ) * (-(c * S) / (1 - c)) := by
    have : S = ∑ _j : κ, (-(c * S) / (1 - c)) := Finset.sum_congr rfl fun j _ => hall j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have hS0 : S = 0 := by
    have : S * (1 + ((Fintype.card κ : ℝ) - 1) * c) = 0 := by
      field_simp at hSsum; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hN
  intro j; rw [hall j, hS0]; simp

/-- A linearly independent family of `m` vectors spans `ℝ^m`. -/
theorem span_eq_top_of_inner_const {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {y : κ → Eu m} {c : ℝ} (hy : ∀ i, ⟪y i, y i⟫ = 1) (hc : ∀ i j, i ≠ j → ⟪y i, y j⟫ = c)
    (hc1 : c ≠ 1) (hN : 1 + ((Fintype.card κ : ℝ) - 1) * c ≠ 0) (hcard : Fintype.card κ = m) :
    Submodule.span ℝ (Set.range y) = ⊤ :=
  (linearIndependent_of_inner_const hy hc hc1 hN).span_eq_top_of_card_eq_finrank
    (by rw [hcard, finrank_euclideanSpace_fin])

/-- Two unit vectors of `ℝ²` that are neither equal nor antipodal span. -/
theorem span_pair_eq_top {u v : Eu 2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h1 : ⟪u, v⟫ ≠ 1)
    (h2 : ⟪u, v⟫ ≠ -1) : Submodule.span ℝ {u, v} = ⊤ := by
  have e : ({u, v} : Set (Eu 2)) = Set.range ![u, v] := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [e]
  refine span_eq_top_of_inner_const (c := ⟪u, v⟫) ?_ ?_ h1 ?_ (by simp)
  · intro i; fin_cases i <;> simp [hu, hv]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  · simp only [Fintype.card_fin]; norm_num
    intro h; exact h2 (by linarith)

end Span

/-! ## The symmetry group of a configuration -/

section Symm

variable {m : ℕ} {ι : Type*}

/-- The orthogonal symmetry group of the point set `range x`. -/
def symmGroup (x : ι → Eu m) : Subgroup (OrthEu m) where
  carrier := {g | ∀ v, g v ∈ Set.range x ↔ v ∈ Set.range x}
  mul_mem' {g h} hg hh v := (hg (h v)).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by
    have := hg (g⁻¹ v)
    rw [orthEu_inv_apply_self] at this
    exact this.symm

/-- The orientation-preserving symmetry group `G⁺_X`. -/
def symmGroupPlus (x : ι → Eu m) : Subgroup (OrthEu m) := symmGroup x ⊓ detOne m

theorem mem_symmGroup {x : ι → Eu m} {g : OrthEu m} :
    g ∈ symmGroup x ↔ ∀ v, g v ∈ Set.range x ↔ v ∈ Set.range x := Iff.rfl

theorem mem_symmGroupPlus {x : ι → Eu m} {g : OrthEu m} :
    g ∈ symmGroupPlus x ↔ g ∈ symmGroup x ∧ isoDet m g = 1 := Iff.rfl

/-- The symmetry group depends only on the point set. -/
theorem symmGroup_congr {κ : Type*} {x : ι → Eu m} {y : κ → Eu m}
    (h : Set.range x = Set.range y) : symmGroup x = symmGroup y := by
  ext g; simp only [mem_symmGroup, h]

theorem symmGroupPlus_congr {κ : Type*} {x : ι → Eu m} {y : κ → Eu m}
    (h : Set.range x = Set.range y) : symmGroupPlus x = symmGroupPlus y := by
  rw [symmGroupPlus, symmGroupPlus, symmGroup_congr h]

/-- An orthogonal map permuting the labels is a symmetry. -/
theorem mem_symmGroup_of_perm {x : ι → Eu m} {g : OrthEu m} (σ : Equiv.Perm ι)
    (h : ∀ i, g (x i) = x (σ i)) : g ∈ symmGroup x := by
  intro v
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨σ.symm j, g.injective ?_⟩
    rw [h, Equiv.apply_symm_apply, hj]
  · rintro ⟨i, rfl⟩; exact ⟨σ i, (h i).symm⟩

theorem symmGroup_apply_mem {x : ι → Eu m} (g : symmGroup x) (i : ι) :
    (g : OrthEu m) (x i) ∈ Set.range x :=
  (g.2 (x i)).mpr ⟨i, rfl⟩

/-- The label of the image of `x i` under a symmetry. -/
def symmIdx {x : ι → Eu m} (g : symmGroup x) (i : ι) : ι := (symmGroup_apply_mem g i).choose

theorem symmIdx_spec {x : ι → Eu m} (g : symmGroup x) (i : ι) :
    x (symmIdx g i) = (g : OrthEu m) (x i) := (symmGroup_apply_mem g i).choose_spec

variable {x : ι → Eu m}

theorem symmIdx_eq_iff (hx : Function.Injective x) (g : symmGroup x) (i j : ι) :
    symmIdx g i = j ↔ (g : OrthEu m) (x i) = x j := by
  rw [← symmIdx_spec]; exact hx.eq_iff.symm

/-- The permutation of labels induced by a symmetry of an injective configuration. -/
def symmPerm (hx : Function.Injective x) : symmGroup x →* Equiv.Perm ι where
  toFun g :=
    { toFun := symmIdx g
      invFun := symmIdx g⁻¹
      left_inv := fun i => by
        rw [symmIdx_eq_iff hx, Subgroup.coe_inv, symmIdx_spec g i, orthEu_inv_self_apply]
      right_inv := fun i => by
        rw [symmIdx_eq_iff hx, symmIdx_spec g⁻¹ i, Subgroup.coe_inv, orthEu_inv_apply_self] }
  map_one' := by
    ext i; simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    rw [symmIdx_eq_iff hx]; rfl
  map_mul' g h := by
    ext i; simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [symmIdx_eq_iff hx, symmIdx_spec g, symmIdx_spec h]; rfl

theorem symmPerm_spec (hx : Function.Injective x) (g : symmGroup x) (i : ι) :
    x (symmPerm hx g i) = (g : OrthEu m) (x i) := symmIdx_spec g i

theorem symmPerm_eq_iff (hx : Function.Injective x) (g : symmGroup x) (σ : Equiv.Perm ι) :
    symmPerm hx g = σ ↔ ∀ i, (g : OrthEu m) (x i) = x (σ i) := by
  constructor
  · rintro rfl i; exact (symmPerm_spec hx g i).symm
  · intro h; exact Equiv.ext fun i => hx (by rw [symmPerm_spec hx g i, h])

/-- For a spanning configuration, a symmetry is determined by its label permutation. -/
theorem symmPerm_injective (hx : Function.Injective x)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) : Function.Injective (symmPerm hx) := by
  intro g h hgh
  apply Subtype.ext
  refine orthEu_ext_of_span hs ?_
  rintro _ ⟨i, rfl⟩
  rw [← symmPerm_spec hx, ← symmPerm_spec hx, hgh]

/-- The label permutations preserving the Gram matrix. -/
def gramPerms (x : ι → Eu m) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∀ i j, ⟪x (σ i), x (σ j)⟫ = ⟪x i, x j⟫}
  mul_mem' {σ τ} hσ hτ i j := by
    change ⟪x (σ (τ i)), x (σ (τ j))⟫ = _
    rw [hσ, hτ]
  one_mem' i j := rfl
  inv_mem' {σ} hσ i j := by
    change ⟪x (σ⁻¹ i), x (σ⁻¹ j)⟫ = _
    rw [← hσ (σ⁻¹ i) (σ⁻¹ j)]; simp

theorem mem_gramPerms {σ : Equiv.Perm ι} :
    σ ∈ gramPerms x ↔ ∀ i j, ⟪x (σ i), x (σ j)⟫ = ⟪x i, x j⟫ := Iff.rfl

/-- **Gram realization.** Every label permutation preserving the Gram matrix is realized by an
orthogonal map. -/
theorem exists_orth_of_gramPerms {σ : Equiv.Perm ι} (hσ : σ ∈ gramPerms x) :
    ∃ g : OrthEu m, ∀ i, g (x i) = x (σ i) :=
  TauCeti.exists_linearIsometryEquiv_of_inner_eq (v := x) (w := fun i => x (σ i))
    fun i j => (hσ i j).symm

/-- The label permutations induced by symmetries of a spanning configuration are exactly the
Gram-preserving permutations. -/
theorem range_symmPerm (hx : Function.Injective x) :
    (symmPerm hx).range = gramPerms x := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩ i j
    rw [symmPerm_spec hx g i, symmPerm_spec hx g j, LinearIsometryEquiv.inner_map_map]
  · intro hσ
    obtain ⟨g, hg⟩ := exists_orth_of_gramPerms hσ
    exact ⟨⟨g, mem_symmGroup_of_perm σ hg⟩, (symmPerm_eq_iff hx _ σ).mpr hg⟩

/-- For a spanning injective configuration, the symmetry group is isomorphic to the group of
Gram-preserving label permutations. -/
def symmEquivGram (hx : Function.Injective x) (hs : Submodule.span ℝ (Set.range x) = ⊤) :
    symmGroup x ≃* gramPerms x :=
  (MonoidHom.ofInjective (symmPerm_injective hx hs)).trans
    (MulEquiv.subgroupCongr (range_symmPerm hx))

theorem symmEquivGram_apply (hx : Function.Injective x)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) (g : symmGroup x) :
    (symmEquivGram hx hs g : Equiv.Perm ι) = symmPerm hx g := rfl

/-- An injective action `ρ : K →* Perm ι` whose image is the group of Gram-preserving
permutations identifies `K` with the symmetry group. -/
def symmEquivOf (hx : Function.Injective x) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    {K : Type*} [Group K] (ρ : K →* Equiv.Perm ι) (hρ : Function.Injective ρ)
    (hrange : ρ.range = gramPerms x) : K ≃* symmGroup x :=
  ((MonoidHom.ofInjective hρ).trans (MulEquiv.subgroupCongr hrange)).trans
    (symmEquivGram hx hs).symm

theorem symmPerm_symmEquivOf (hx : Function.Injective x)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) {K : Type*} [Group K] (ρ : K →* Equiv.Perm ι)
    (hρ : Function.Injective ρ) (hrange : ρ.range = gramPerms x) (k : K) :
    symmPerm hx (symmEquivOf hx hs ρ hρ hrange k) = ρ k := by
  have := (symmEquivGram hx hs).apply_symm_apply
    ((MulEquiv.subgroupCongr hrange) ((MonoidHom.ofInjective hρ) k))
  exact congrArg Subtype.val this

/-- The symmetry attached to `k` sends `x i` to `x (ρ k i)`. -/
theorem symmEquivOf_apply (hx : Function.Injective x)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) {K : Type*} [Group K] (ρ : K →* Equiv.Perm ι)
    (hρ : Function.Injective ρ) (hrange : ρ.range = gramPerms x) (k : K) (i : ι) :
    (symmEquivOf hx hs ρ hρ hrange k : OrthEu m) (x i) = x (ρ k i) := by
  rw [← symmPerm_symmEquivOf hx hs ρ hρ hrange k, symmPerm_spec hx]

/-- A symmetry permutes the balancing polytope: `p ∘ σ⁻¹` is balanced when `p` is. -/
theorem balanced_comp_symmPerm [Fintype ι] (hx : Function.Injective x) (g : symmGroup x)
    {p : ι → ℝ} (hp : Balanced x p) : Balanced x (fun i => p ((symmPerm hx g)⁻¹ i)) := by
  obtain ⟨h0, h1, h2⟩ := hp
  set σ := symmPerm hx g
  refine ⟨fun i => h0 _, ?_, ?_⟩
  · rw [← h1]; exact Equiv.sum_comp σ⁻¹ p
  · have e : ∑ i, p (σ⁻¹ i) • x i = ∑ j, p j • x (σ j) := by
      rw [← Equiv.sum_comp σ (fun i => p (σ⁻¹ i) • x i)]; simp
    rw [e]
    have e2 : ∀ j, x (σ j) = (g : OrthEu m) (x j) := fun j => symmPerm_spec hx g j
    simp only [e2]
    have : ∑ j, p j • (g : OrthEu m) (x j) = (g : OrthEu m) (∑ j, p j • x j) := by
      simp [map_sum, map_smul]
    rw [this, h2, map_zero]

/-- Congruent copies: conjugation by an orthogonal map `L` identifies the symmetry groups of `x`
and `L ∘ x`. -/
theorem conj_mem_symmGroup (L : OrthEu m) {g : OrthEu m} (hg : g ∈ symmGroup x) :
    L * g * L⁻¹ ∈ symmGroup (fun i => L (x i)) := by
  intro v
  have hr : ∀ w, w ∈ Set.range (fun i => L (x i)) ↔ L⁻¹ w ∈ Set.range x := by
    intro w; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp only; rw [hi]; simp⟩
  rw [hr, hr]; simp only [orthEu_mul_apply, orthEu_inv_self_apply]; exact hg (L⁻¹ v)

theorem isoDet_conj (L g : OrthEu m) : isoDet m (L * g * L⁻¹) = isoDet m g := by
  rw [map_mul, map_mul, mul_comm (isoDet m L), mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    mul_one]

/-- If some symmetry of `x` has determinant `-1`, then every congruent copy `L ∘ x` is also a
copy under a rotation: the copies form a single `SO(m)`-orbit (proof of `lem:attach`). -/
theorem exists_rotation_copy {g : OrthEu m} (hg : g ∈ symmGroup x) (hdet : isoDet m g = -1)
    (L : OrthEu m) : ∃ L' : OrthEu m, isoDet m L' = 1 ∧
      Set.range (fun i => L' (x i)) = Set.range (fun i => L (x i)) := by
  have hL : isoDet m L = 1 ∨ isoDet m L = -1 := by
    have h1 := LinearIsometry.normDet_eq_one L.toLinearIsometry
    rw [LinearMap.normDet_eq_abs_det] at h1
    exact (abs_eq zero_le_one).mp h1
  rcases hL with h | h
  · exact ⟨L, h, rfl⟩
  · refine ⟨L * g, by rw [map_mul, h, hdet]; norm_num, ?_⟩
    ext v
    simp only [Set.mem_range, orthEu_mul_apply]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hg (x i)).mpr ⟨i, rfl⟩
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := ((hg (g⁻¹ (x i))).mp (by rw [orthEu_inv_apply_self]; exact ⟨i, rfl⟩))
      exact ⟨j, by rw [hj, orthEu_inv_apply_self]⟩

end Symm

end SphericalRips
