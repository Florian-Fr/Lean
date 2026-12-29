module

public import TopComb.TolerantTverberg.Basic
public import TopComb.Volovikov.Assembly
public import TopComb.Prime.Regular
public import TopComb.Index.GIndex

@[expose] public section

/-!
# Volovikov's theorem on the join `G^{*W}` (statement (2.1))

For a finite set `U` and a finite group `G`, `joinSpace G U` is the set of points of the join
`G^{*U}`, as a subset of `ℝ^{U × G}`: the points of the simplex on `U × G` whose support contains
at most one vertex `(u, g)` for every `u ∈ U`. The group acts by `shift` on the points and by
`translate` on the families `y : G → E`; `diagonal G E` is the space `L` of constant families.

* `not_equivariant_join` (statement (2.1)): if `g ^ p = 1` for a prime `p` and all `g` in the
  commutative group `G ≠ 1`, `|W| = (|G| - 1) b + 1` and `b ≥ 1`, then a continuous equivariant map
  from `G^{*W}` to `(ℝ^b)^G` meets `L`.
-/

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

variable {G U E : Type*} [Fintype G] [Fintype U]

/-- The points of the join `G^{*U}`: the points of the simplex on `U × G` whose support contains at
most one of the vertices `(u, g)`, `g ∈ G`, for every `u`. -/
def joinSpace (G U : Type*) [Fintype G] [Fintype U] : Set (U × G → ℝ) :=
  {x ∈ simplex (U × G) | ∀ u g g', x (u, g) ≠ 0 → x (u, g') ≠ 0 → g = g'}

/-- The points of the subcomplex `G^{*W}` of `G^{*U}`. -/
def joinOver (G : Type*) {U : Type*} [Fintype G] [Fintype U] (W : Finset U) : Set (U × G → ℝ) :=
  {x ∈ joinSpace G U | ∀ u g, x (u, g) ≠ 0 → u ∈ W}

/-- The space `L` of constant families. -/
def diagonal (G E : Type*) : Set (G → E) := {y | ∀ a a', y a = y a'}

omit [Fintype G] in
theorem mem_diagonal {y : G → E} : y ∈ diagonal G E ↔ ∀ a a', y a = y a' := Iff.rfl

theorem joinOver_subset (W : Finset U) : joinOver G W ⊆ joinSpace G U := fun _ hx => hx.1

@[simp] theorem joinOver_univ : joinOver G (univ : Finset U) = joinSpace G U := by
  ext x
  simp [joinOver]

section Group

variable [Group G]

/-- The action of `G` on the points of the join: the vertex `(u, h)` goes to `(u, g h)`. -/
def shift (g : G) (x : U × G → ℝ) : U × G → ℝ := fun y => x (y.1, g⁻¹ * y.2)

/-- The action of `G` on families: `(g y)_a = y_{g⁻¹ a}`. -/
def translate {G : Type*} [Group G] (g : G) (y : G → E) : G → E := fun a => y (g⁻¹ * a)

omit [Fintype G] [Fintype U] in
theorem shift_apply (g : G) (x : U × G → ℝ) (u : U) (a : G) :
    shift g x (u, a) = x (u, g⁻¹ * a) := rfl

omit [Fintype G] [Fintype U] in
theorem shift_shift (g h : G) (x : U × G → ℝ) : shift g (shift h x) = shift (g * h) x := by
  funext y
  simp [shift, mul_assoc]

omit [Fintype G] [Fintype U] in
@[simp] theorem shift_one (x : U × G → ℝ) : shift 1 x = x := by
  funext y
  simp [shift]

omit [Fintype G] [Fintype U] in
theorem shift_inv_shift (g : G) (x : U × G → ℝ) : shift g⁻¹ (shift g x) = x := by
  rw [shift_shift, inv_mul_cancel, shift_one]

omit [Fintype G] [Fintype U] in
theorem shift_shift_inv (g : G) (x : U × G → ℝ) : shift g (shift g⁻¹ x) = x := by
  rw [shift_shift, mul_inv_cancel, shift_one]

omit [Fintype G] [Fintype U] in
theorem continuous_shift (g : G) : Continuous (shift g : (U × G → ℝ) → U × G → ℝ) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype G] in
theorem translate_translate (g h : G) (y : G → E) :
    translate g (translate h y) = translate (g * h) y := by
  funext a
  simp [translate, mul_assoc]

omit [Fintype G] in
@[simp] theorem translate_one (y : G → E) : translate 1 y = y := by
  funext a
  simp [translate]

omit [Fintype G] in
theorem continuous_translate [TopologicalSpace E] (g : G) :
    Continuous (translate g : (G → E) → G → E) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype G] in
/-- The space `L` is invariant. -/
@[simp] theorem translate_mem_diagonal {g : G} {y : G → E} :
    translate g y ∈ diagonal G E ↔ y ∈ diagonal G E := by
  refine ⟨fun h a a' => ?_, fun h _ _ => h _ _⟩
  simpa [translate] using h (g * a) (g * a')

theorem shift_mem_simplex {g : G} {x : U × G → ℝ} (hx : x ∈ simplex (U × G)) :
    shift g x ∈ simplex (U × G) := by
  refine ⟨fun v => hx.1 _, ?_⟩
  rw [← hx.2]
  exact Equiv.sum_comp ((Equiv.refl U).prodCongr (Equiv.mulLeft g⁻¹)) x

theorem shift_mem_joinSpace {g : G} {x : U × G → ℝ} (hx : x ∈ joinSpace G U) :
    shift g x ∈ joinSpace G U :=
  ⟨shift_mem_simplex hx.1, fun u _ _ h h' => mul_left_cancel (hx.2 u _ _ h h')⟩

theorem shift_mem_joinOver {g : G} {W : Finset U} {x : U × G → ℝ} (hx : x ∈ joinOver G W) :
    shift g x ∈ joinOver G W :=
  ⟨shift_mem_joinSpace hx.1, fun u _ h => hx.2 u _ h⟩

end Group

/-! ### The regular representation in `𝔖_r` -/

section Regular

variable [Group G]

/-- The regular representation of `G` on `Fin |G|`. -/
def regularHom {G : Type*} [Group G] {r : ℕ} (e : G ≃ Fin r) : G →* Equiv.Perm (Fin r) where
  toFun g := (e.symm.trans (Equiv.mulLeft g)).trans e
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

omit [Fintype G] in
theorem regularHom_apply {r : ℕ} (e : G ≃ Fin r) (g : G) (i : Fin r) :
    regularHom e g i = e (g * e.symm i) := rfl

omit [Fintype G] in
theorem regularHom_symm_apply {r : ℕ} (e : G ≃ Fin r) (g : G) (i : Fin r) :
    (regularHom e g).symm i = e (g⁻¹ * e.symm i) := rfl

omit [Fintype G] in
theorem regularHom_injective {r : ℕ} (e : G ≃ Fin r) : Function.Injective (regularHom e) := by
  intro g h hgh
  have := congrArg (fun π : Equiv.Perm (Fin r) => π (e 1)) hgh
  simpa [regularHom_apply] using this

end Regular

/-! ### Statement (2.1) -/

/-- **Statement (2.1) of arXiv:2612.30206** (Volovikov's theorem on the join). Let `G ≠ 1` be a
finite commutative group with `g ^ p = 1` for all `g`, where `p` is a prime, let `b ≥ 1`, and let
`W ⊆ U` have `(|G| - 1) b + 1` elements. There is no continuous equivariant map from `G^{*W}` to the
complement of `L` in `(ℝ^b)^G`. -/
theorem not_equivariant_join {p : ℕ} (hp : p.Prime) [CommGroup G] (hG : ∀ g : G, g ^ p = 1)
    {b : ℕ} (hb : 0 < (Fintype.card G - 1) * b) {W : Finset U}
    (hW : #W = (Fintype.card G - 1) * b + 1) {φ : (U × G → ℝ) → G → Fin b → ℝ}
    (hφ : ContinuousOn φ (joinOver G W))
    (hφG : ∀ g, ∀ x ∈ joinOver G W, φ (shift g x) = translate g (φ x)) :
    ∃ x ∈ joinOver G W, φ x ∈ diagonal G (Fin b → ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  set r := Fintype.card G with hr
  set m := (r - 1) * b with hm
  let e : G ≃ Fin r := Fintype.equivFin G
  let H : Subgroup (Equiv.Perm (Fin r)) := (regularHom e).range
  let θ : G ≃* H := MonoidHom.ofInjective (regularHom_injective e)
  have hθ : ∀ g, ((θ g : H) : Equiv.Perm (Fin r)) = regularHom e g := fun _ => rfl
  let w : W ≃ Fin (m + 1) := W.equivFinOfCardEq hW
  -- the point of the join with the coordinates of a point of `E_m H`
  let κ : TopComb.GIndex.EG H m → U × G → ℝ := fun q y =>
    if hy : y.1 ∈ W then q.1 ⟨w ⟨y.1, hy⟩, θ y.2⟩ else 0
  have hκc : Continuous κ := by
    refine continuous_pi fun y => ?_
    by_cases hy : y.1 ∈ W
    · simp only [κ, hy, ↓reduceDIte]
      exact (continuous_apply _).comp
        (AbstractSimplicialComplex.continuous_realization_coe _)
    · simp only [κ, hy, ↓reduceDIte]
      exact continuous_const
  have hκ : ∀ q, κ q ∈ joinOver G W := by
    intro q
    refine ⟨⟨⟨fun y => ?_, ?_⟩, fun u g g' h h' => ?_⟩, fun u g h => ?_⟩
    · by_cases hy : y.1 ∈ W
      · simpa only [κ, hy, ↓reduceDIte] using AbstractSimplicialComplex.Realization.nonneg _ q _
      · simp only [κ, hy, ↓reduceDIte, le_refl]
    · have h1 := AbstractSimplicialComplex.Realization.sum_eq_one _ q
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h1
      rw [Fintype.sum_prod_type, ← h1, ← w.sum_comp, ← Finset.sum_subset (subset_univ W),
        ← Finset.sum_coe_sort W]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← θ.toEquiv.sum_comp]
        exact Finset.sum_congr rfl fun g _ => dite_eq_left u.2
      · exact fun u _ hu => Finset.sum_eq_zero fun g _ => dite_eq_right hu
    · by_cases hu : u ∈ W
      · simp only [κ, hu, ↓reduceDIte] at h h'
        have := TauCeti.eq_of_mem_indexedJoin (AbstractSimplicialComplex.support_mem _ q)
          (Finsupp.mem_support_iff.2 h) (Finsupp.mem_support_iff.2 h') rfl
        exact θ.injective (eq_of_heq (Sigma.ext_iff.mp this).2)
      · exact absurd (dite_eq_right hu) h
    · by_contra hu
      exact h (dite_eq_right hu)
  have hκG : ∀ g q, κ (θ g • q) = shift g (κ q) := by
    intro g q
    funext y
    by_cases hy : y.1 ∈ W
    · simp only [κ, shift, hy, ↓reduceDIte]
      rw [TopComb.GIndex.smul_val]
      have h1 : (⟨w ⟨y.1, hy⟩, θ y.2⟩ : Σ _ : Fin (m + 1), H) =
          θ g • ⟨w ⟨y.1, hy⟩, θ (g⁻¹ * y.2)⟩ := by
        rw [Sigma.smul_mk, smul_eq_mul, ← map_mul, mul_inv_cancel_left]
      rw [h1]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective (θ g)) _ _
    · simp only [κ, shift, hy, ↓reduceDIte]
  let ψ : TopComb.GIndex.EG H m → Fin r → Fin b → ℝ := fun q i => φ (κ q) (e.symm i)
  have hψc : Continuous ψ :=
    continuous_pi fun i => (continuous_apply _).comp (hφ.comp_continuous hκc hκ)
  have hψG : ∀ (h : H) q, ψ (h • q) = TopComb.tupAct (h : Equiv.Perm (Fin r)) (ψ q) := by
    intro h q
    obtain ⟨g, rfl⟩ := θ.surjective h
    funext i
    simp only [ψ, TopComb.tupAct_apply]
    rw [hκG, hφG g _ (hκ q), hθ, regularHom_symm_apply, Equiv.symm_apply_apply]
    rfl
  have hne : ∀ q, TopComb.pr (ψ q) ∈ TopComb.Wne r b := by
    refine fun q => ⟨TopComb.pr_mem_W _, fun h0 => hcon _ (hκ q) fun a a' => ?_⟩
    have h1 : ∀ i, ψ q i = (r : ℝ)⁻¹ • ∑ j, ψ q j := fun i => sub_eq_zero.1 (congrFun h0 i)
    have h2 := (h1 (e a)).trans (h1 (e a')).symm
    simpa [ψ] using h2
  have hprc : Continuous fun q => TopComb.pr (ψ q) := by
    refine continuous_pi fun i => ?_
    simp only [TopComb.pr_apply]
    fun_prop
  have hconn : TopologicalSpace.IsNConnected ((r - 1) * b - 1) (TopComb.GIndex.EG H m) := by
    rw [← TopComb.isConnBelow_succ_iff_isNConnected', Nat.sub_add_cancel hb]
    exact TopComb.GIndex.isConnBelow_E H m
  refine TopComb.Volovikov.not_equivariant_of_isNConnected r b p hp H ?_ ?_ ?_ _ hconn
    (fun q => TopComb.normalize (TopComb.pr (ψ q)))
    (TopComb.continuousOn_normalize.comp_continuous hprc hne)
    (fun q => TopComb.normalize_mem_SW (hne q)) fun h q => ?_
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨g, rfl⟩
    rw [← map_pow, hG, map_one]
  · refine fun y hy => TopComb.exists_tupAct_ne_of_transitive (fun i j => ?_) hy
    refine ⟨regularHom e (e.symm j * (e.symm i)⁻¹), ⟨_, rfl⟩, ?_⟩
    change e (e.symm j * (e.symm i)⁻¹ * e.symm i) = j
    simp
  · rw [hψG, TopComb.pr_tupAct, TopComb.normalize_tupAct]

end TopComb.TolerantTverberg
