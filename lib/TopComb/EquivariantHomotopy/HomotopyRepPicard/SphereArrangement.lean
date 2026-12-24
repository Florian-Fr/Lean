module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.EquivariantHomotopy.HomotopyRep.WeakCells

/-!
# The cells of a unit sphere given by an arrangement of linear functions

Let `φ` be a finite family of linear functions on a finite-dimensional inner product space `V` such
that `v = 0` if all values `φ_a(v)` are equal. The order pattern of a vector `v` is the relation
`φ_a(v) ≤ φ_b(v)`. The unit vectors with a given order pattern form an open cell, and these cells
make the unit sphere a finite CW complex. If a finite group acts on `V` and permutes the functions,
an element which preserves a cell fixes all its points. This is the `G`-complex structure of the
unit sphere in T. tom Dieck, *Transformation Groups*, II(10.2), p. 168, for finite groups.

* `TopComb.SphereArrangement.exists_characteristicMap`: the closed cell of an order pattern;
* `TopComb.SphereArrangement.cellSystem`: the system of cells.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module
open scoped Pointwise

universe u

namespace TopComb.SphereArrangement

variable {V Ψ : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The family `φ` separates the vector `0`: if all `φ_a(v)` are equal, then `v = 0`. -/
def Separating (φ : Ψ → V →ₗ[ℝ] ℝ) : Prop := ∀ v, (∀ a b, φ a v = φ b v) → v = 0

/-- The order pattern of a vector. -/
def pattern (φ : Ψ → V →ₗ[ℝ] ℝ) (v : V) (a b : Ψ) : Prop := φ a v ≤ φ b v

/-- The vectors with all the equalities `φ_a = φ_b` prescribed by a relation. -/
def patternSpace (φ : Ψ → V →ₗ[ℝ] ℝ) (r : Ψ → Ψ → Prop) : Submodule ℝ V where
  carrier := {v | ∀ a b, r a b → r b a → φ a v = φ b v}
  add_mem' h h' a b hab hba := by rw [map_add, map_add, h a b hab hba, h' a b hab hba]
  zero_mem' a b _ _ := by rw [map_zero, map_zero]
  smul_mem' c v h a b hab hba := by rw [map_smul, map_smul, h a b hab hba]

variable {φ : Ψ → V →ₗ[ℝ] ℝ}

theorem mem_patternSpace_self (v : V) : v ∈ patternSpace φ (pattern φ v) :=
  fun _ _ h h' => le_antisymm h h'

variable [Finite Ψ]

/-- A vector different from zero has two functions with different extreme values. -/
theorem Separating.exists_extreme (hφ : Separating φ) {v : V} (hv : v ≠ 0) :
    ∃ a b, (∀ c, φ a v ≤ φ c v) ∧ (∀ c, φ c v ≤ φ b v) ∧ φ a v < φ b v := by
  have : Nonempty Ψ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (hφ v fun a => h.elim a)
  obtain ⟨a, ha⟩ := Finite.exists_min fun c => φ c v
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => φ c v
  refine ⟨a, b, ha, hb, lt_of_le_of_ne (ha b) fun h => hv (hφ v fun c d => ?_)⟩
  exact le_antisymm ((hb c).trans (h ▸ ha d)) ((hb d).trans (h ▸ ha c))

variable [FiniteDimensional ℝ V]

/-- **The closed cell of an order pattern.** The unit vectors `v` with `φ_a(v) ≤ φ_b(v)` whenever
`φ_a(v₀) ≤ φ_b(v₀)` form a disk, and the points of its interior are those with the order pattern of
`v₀`. -/
theorem exists_characteristicMap (hφ : Separating φ) {v₀ : V} (h₀ : v₀ ≠ 0) :
    ∃ χ : C(CubeDisk (finrank ℝ (patternSpace φ (pattern φ v₀)) - 1), sphere (0 : V) 1),
      Function.Injective χ ∧ (∀ x a b, pattern φ v₀ a b → pattern φ (χ x) a b) ∧
      (∀ x, ‖x.1‖ < 1 ↔ pattern φ (χ x) = pattern φ v₀) ∧
      ∀ v : sphere (0 : V) 1, (∀ a b, pattern φ v₀ a b → pattern φ v a b) → ∃ x, χ x = v := by
  classical
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hφ.exists_extreme h₀
  set E := patternSpace φ (pattern φ v₀) with hE
  let l : V →ₗ[ℝ] ℝ := φ b₀ - φ a₀
  have hl₀ : 0 < l v₀ := sub_pos.mpr hab₀
  obtain ⟨p, hlp, hpE, hp⟩ : ∃ p, l p = 1 ∧ p ∈ E ∧
      ∀ a b : Ψ, φ a p < φ b p ↔ φ a v₀ < φ b v₀ := by
    refine ⟨(l v₀)⁻¹ • v₀, ?_, E.smul_mem _ (mem_patternSpace_self v₀), fun a b => ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl₀.ne']
    · rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_lt_mul_iff_right₀ (inv_pos.mpr hl₀)
  let F : Submodule ℝ E := LinearMap.ker (l.comp E.subtype)
  have hF : finrank ℝ F = finrank ℝ E - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (l.comp E.subtype)
    have h2 : LinearMap.range (l.comp E.subtype) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun t => ⟨t • ⟨p, hpE⟩, ?_⟩
      rw [map_smul]
      change t • l p = t
      rw [hlp, smul_eq_mul, mul_one]
    rw [h2, finrank_top, finrank_self] at h1
    exact (Nat.eq_sub_of_add_eq' h1)
  let e : F ≃L[ℝ] (Fin (finrank ℝ E - 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_fin_fun])
  set n := finrank ℝ E - 1
  let j : (Fin n → ℝ) →ₗ[ℝ] V := E.subtype ∘ₗ F.subtype ∘ₗ e.symm.toLinearMap
  have hjc : Continuous j := j.continuous_of_finiteDimensional
  have hjE (w) : j w ∈ E := (e.symm w).1.2
  have hjl (w) : l (j w) = 0 := (e.symm w).2
  have hjinj : Function.Injective j := fun w w' h =>
    e.symm.injective (Subtype.ext (Subtype.ext h))
  have hjsurj (v : V) (hv : v ∈ E) (hlv : l v = 0) : ∃ w, j w = v :=
    ⟨e ⟨⟨v, hv⟩, hlv⟩, by change (e.symm (e _)).1.1 = v; rw [e.symm_apply_apply]⟩
  let y (w : Fin n → ℝ) : V := p + j w
  have hyc : Continuous y := continuous_const.add hjc
  have hyl (w) : l (y w) = 1 := by rw [map_add, hlp, hjl, add_zero]
  have hyE (w) : y w ∈ E := E.add_mem hpE (hjE w)
  have hφc (a) : Continuous (φ a) := (φ a).continuous_of_finiteDimensional
  let s : Set (Fin n → ℝ) := {w | ∀ a b, φ a v₀ ≤ φ b v₀ → φ a (y w) ≤ φ b (y w)}
  let o : Set (Fin n → ℝ) := {w | ∀ a b, φ a v₀ < φ b v₀ → φ a (y w) < φ b (y w)}
  have hos : o ⊆ s := fun w hw a b hab => by
    rcases hab.lt_or_eq with h | h
    · exact (hw a b h).le
    · exact (hyE w a b h.le h.ge).le
  have ho : IsOpen o := by
    simp only [o, ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_lt ((hφc a).comp hyc) ((hφc b).comp hyc)
  have hsc : IsClosed s := by
    simp only [s, ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_le ((hφc a).comp hyc) ((hφc b).comp hyc)
  have h0o : (0 : Fin n → ℝ) ∈ o := fun a b hab => by
    change φ a (p + j 0) < φ b (p + j 0)
    rw [map_zero, add_zero]
    exact (hp a b).mpr hab
  have hyval (a : Ψ) (w) : φ a (y w) = φ a p + φ a (j w) := map_add _ _ _
  have hconv : Convex ℝ s := by
    intro w hw w' hw' t t' ht ht' htt a b hab
    have h1 (c : Ψ) : φ c (y (t • w + t' • w')) = t * φ c (y w) + t' * φ c (y w') := by
      rw [hyval, hyval, hyval]
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination -φ c p * htt
    rw [h1, h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw a b hab) ht)
      (mul_le_mul_of_nonneg_left (hw' a b hab) ht')
  have hint : interior s = o := by
    refine subset_antisymm (fun w hw a b hab => ?_) (interior_maximal hos ho)
    refine lt_of_le_of_ne (interior_subset hw a b hab.le) fun heq => ?_
    have h1 : ∀ᶠ t : ℝ in 𝓝 1, t • w ∈ s := by
      have h2 : Filter.Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) := by
        have h3 : Continuous fun t : ℝ => t • w := by fun_prop
        simpa using h3.tendsto 1
      exact h2 (mem_interior_iff_mem_nhds.mp hw)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h1
    have h2 := @hb (1 + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε) a b hab.le
    rw [hyval, hyval] at heq h2
    simp only [map_smul, smul_eq_mul] at h2
    have h3 := (hp a b).mpr hab
    nlinarith
  have hbd : Bornology.IsBounded s := by
    let _ : Fintype Ψ := Fintype.ofFinite Ψ
    let L : (Fin n → ℝ) →ₗ[ℝ] (Ψ × Ψ → ℝ) :=
      LinearMap.pi fun q => (φ q.1 - φ q.2) ∘ₗ j
    have hL : LinearMap.ker L = ⊥ := by
      refine LinearMap.ker_eq_bot'.mpr fun w hw => hjinj ?_
      rw [map_zero]
      exact hφ _ fun a b => sub_eq_zero.mp (congrFun hw (a, b))
    obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hL
    refine (hK.isBounded_preimage (isBounded_closedBall (x := 0) (r := 2))).subset fun w hw => ?_
    rw [mem_preimage, mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun q => ?_
    have h1 (v : V) (hv : ∀ a b, φ a v₀ ≤ φ b v₀ → φ a v ≤ φ b v) (hlv : l v = 1) :
        |φ q.1 v - φ q.2 v| ≤ 1 := by
      have h2 := hv _ _ (ha₀ q.1)
      have h3 := hv _ _ (ha₀ q.2)
      have h4 := hv _ _ (hb₀ q.1)
      have h5 := hv _ _ (hb₀ q.2)
      have h6 : φ b₀ v - φ a₀ v = 1 := hlv
      rw [abs_le]
      constructor <;> linarith
    have h2 := h1 (y w) hw (hyl w)
    have h3 := h1 p (fun a b hab => by
      have := hos h0o a b hab
      rwa [hyval, hyval, map_zero, map_zero, map_zero, add_zero, add_zero] at this) hlp
    rw [hyval, hyval] at h2
    change |φ q.1 (j w) - φ q.2 (j w)| ≤ 2
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨0, hint ▸ h0o⟩ hbd
  rw [hint] at h1
  rw [hsc.closure_eq] at h2
  have hs (x : CubeDisk n) : h.symm x.1 ∈ s := by
    obtain ⟨w, hw, hwx⟩ := h2.symm.subset x.2
    rwa [← hwx, h.symm_apply_apply]
  have hio (x : CubeDisk n) : ‖x.1‖ < 1 ↔ h.symm x.1 ∈ o := by
    rw [← mem_ball_zero_iff, ← h1]
    exact ⟨fun ⟨w, hw, hwx⟩ => by rwa [← hwx, h.symm_apply_apply],
      fun hw => ⟨_, hw, h.apply_symm_apply _⟩⟩
  have hy0 (w) : y w ≠ 0 := fun h0 => by
    have := hyl w
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hyn (w) : 0 < ‖y w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hy0 w))
  let χ : C(CubeDisk n, sphere (0 : V) 1) :=
    ⟨fun x => ⟨‖y (h.symm x.1)‖⁻¹ • y (h.symm x.1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy0 _))]⟩, by
      refine Continuous.subtype_mk ?_ _
      have h3 : Continuous fun x : CubeDisk n => y (h.symm x.1) :=
        hyc.comp (h.symm.continuous.comp continuous_subtype_val)
      exact (h3.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hy0 _)).smul h3⟩
  have hχ (x : CubeDisk n) (a b : Ψ) :
      pattern φ (χ x) a b ↔ φ a (y (h.symm x.1)) ≤ φ b (y (h.symm x.1)) := by
    change φ a (‖y (h.symm x.1)‖⁻¹ • y (h.symm x.1)) ≤ φ b (‖y (h.symm x.1)‖⁻¹ • y (h.symm x.1)) ↔ _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_iff_right₀ (hyn _)
  refine ⟨χ, fun x x' hx => ?_, fun x a b hab => (hχ x a b).mpr (hs x a b hab), fun x => ?_,
    fun v hv => ?_⟩
  · have h3 : ‖y (h.symm x.1)‖⁻¹ • y (h.symm x.1) = ‖y (h.symm x'.1)‖⁻¹ • y (h.symm x'.1) :=
      congrArg Subtype.val hx
    have h4 := congrArg l h3
    rw [map_smul, map_smul, hyl, hyl, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h4
    rw [h4] at h3
    exact Subtype.ext (h.symm.injective (hjinj (add_left_cancel
      (smul_right_injective V (hyn _).ne' h3))))
  · rw [hio]
    constructor
    · refine fun hw => funext₂ fun a b => propext ((hχ x a b).trans ⟨fun hab => ?_, hs x a b⟩)
      by_contra hc
      exact (hw b a (not_le.mp hc)).not_ge hab
    · intro hw a b hab
      by_contra hc
      have h3 : pattern φ v₀ b a := by
        rw [← hw]
        exact (hχ x b a).mpr (not_lt.mp hc)
      exact hab.not_ge h3
  · have hv0 : (v : V) ≠ 0 := ne_zero_of_mem_unit_sphere v
    have hlv : 0 < l v := by
      refine lt_of_le_of_ne (sub_nonneg.mpr (hv _ _ (ha₀ b₀))) fun h3 => hv0 (hφ _ fun a b => ?_)
      have h4 : φ b₀ v = φ a₀ v := sub_eq_zero.mp h3.symm
      have h5 (c : Ψ) : φ c v = φ a₀ v :=
        le_antisymm ((hv _ _ (hb₀ c)).trans h4.le) (hv _ _ (ha₀ c))
      rw [h5 a, h5 b]
    have hvE : (v : V) ∈ E := fun a b hab hba => le_antisymm (hv _ _ hab) (hv _ _ hba)
    obtain ⟨w, hw⟩ := hjsurj ((l v)⁻¹ • (v : V) - p) (E.sub_mem (E.smul_mem _ hvE) hpE) (by
      rw [map_sub, map_smul, hlp, smul_eq_mul, inv_mul_cancel₀ hlv.ne', sub_self])
    have hyw : y w = (l v)⁻¹ • (v : V) := by
      change p + j w = _
      rw [hw, add_sub_cancel]
    have hws : w ∈ s := fun a b hab => by
      rw [hyw, map_smul, map_smul]
      exact mul_le_mul_of_nonneg_left (hv a b hab) (inv_pos.mpr hlv).le
    refine ⟨⟨h w, h2 ▸ mem_image_of_mem h hws⟩, Subtype.ext ?_⟩
    change ‖y (h.symm (h w))‖⁻¹ • y (h.symm (h w)) = (v : V)
    rw [h.symm_apply_apply, hyw, norm_smul, norm_inv, Real.norm_of_nonneg hlv.le,
      norm_eq_of_mem_sphere v, mul_one, inv_inv, smul_inv_smul₀ hlv.ne']

/-! ### The system of cells -/

omit [Finite Ψ] [FiniteDimensional ℝ V] in
variable (φ) in
/-- The order patterns of the unit vectors. -/
def Cell : Type u := {r : Ψ → Ψ → Prop // ∃ v : sphere (0 : V) 1, pattern φ v = r}

omit [FiniteDimensional ℝ V] in
instance : Finite (Cell φ) := inferInstanceAs (Finite (Subtype _))

/-- The dimension of the cell of an order pattern. -/
def cellDim (c : Cell φ) : ℕ := finrank ℝ (patternSpace φ c.1) - 1

/-- The closed cell of an order pattern as a map of a disk. -/
theorem exists_cellMap (hφ : Separating φ) (c : Cell φ) :
    ∃ χ : C(CubeDisk (cellDim c), sphere (0 : V) 1),
      Function.Injective χ ∧ (∀ x a b, c.1 a b → pattern φ (χ x) a b) ∧
      (∀ x, ‖x.1‖ < 1 ↔ pattern φ (χ x) = c.1) ∧
      ∀ v : sphere (0 : V) 1, (∀ a b, c.1 a b → pattern φ v a b) → ∃ x, χ x = v := by
  obtain ⟨_, v, rfl⟩ := c
  exact exists_characteristicMap hφ (ne_zero_of_mem_unit_sphere v)

omit [Finite Ψ] in
/-- The cells in the boundary of a cell have smaller dimension. -/
theorem cellDim_lt {c d : Cell φ} (h : ∀ a b, c.1 a b → d.1 a b) (hne : d ≠ c) :
    cellDim d < cellDim c := by
  obtain ⟨_, v, rfl⟩ := c
  obtain ⟨_, w, rfl⟩ := d
  have hle : patternSpace φ (pattern φ w) ≤ patternSpace φ (pattern φ v) :=
    fun u hu a b hab hba => hu a b (h a b hab) (h b a hba)
  have hlt : patternSpace φ (pattern φ w) < patternSpace φ (pattern φ v) := by
    refine lt_of_le_not_ge hle fun hge => hne (Subtype.ext (funext₂ fun a b => propext
      ⟨fun hab => ?_, h a b⟩))
    by_contra hc
    have h1 := h b a (le_of_not_ge hc)
    exact hc (hge (mem_patternSpace_self (v : V)) a b hab h1).le
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : 0 < finrank ℝ (patternSpace φ (pattern φ w)) := by
    have : Nontrivial (patternSpace φ (pattern φ w)) :=
      ⟨⟨⟨w, mem_patternSpace_self (w : V)⟩, 0, fun h0 =>
        ne_zero_of_mem_unit_sphere w (congrArg Subtype.val h0)⟩⟩
    exact finrank_pos
  change finrank ℝ (patternSpace φ (pattern φ w)) - 1 < finrank ℝ (patternSpace φ (pattern φ v)) - 1
  omega

/-- **The cells of the unit sphere** given by the order patterns of a family of linear functions. -/
def cellSystem (hφ : Separating φ) : CellSystem (sphere (0 : V) 1) where
  Cell := Cell φ
  dim := cellDim
  chr c := (exists_cellMap hφ c).choose
  eq_of_chr_eq {c d x y} hx hy h := by
    have h1 := ((exists_cellMap hφ c).choose_spec.2.2.1 x).mp hx
    have h2 := ((exists_cellMap hφ d).choose_spec.2.2.1 y).mp hy
    exact Subtype.ext
      (h1.symm.trans ((congrArg (fun v : sphere (0 : V) 1 => pattern φ v) h).trans h2))
  chr_injOn {c x y} _ _ h := (exists_cellMap hφ c).choose_spec.1 h
  boundary c := by
    refine ⟨univ, toFinite _, fun x hx => ?_⟩
    obtain ⟨-, h1, h2, -⟩ := (exists_cellMap hφ c).choose_spec
    let d : Cell φ := ⟨pattern φ ((exists_cellMap hφ c).choose x), _, rfl⟩
    refine ⟨d, trivial, cellDim_lt (h1 x) fun h => ?_, ?_⟩
    · exact ((h2 x).mpr (congrArg Subtype.val h)).ne hx
    · exact (exists_cellMap hφ d).choose_spec.2.2.2 _ fun _ _ h => h
  cover v := by
    let d : Cell φ := ⟨pattern φ v, v, rfl⟩
    exact ⟨d, (exists_cellMap hφ d).choose_spec.2.2.2 v fun _ _ h => h⟩

/-- The open cells consist of the unit vectors with a given order pattern. -/
theorem mem_openCell_iff (hφ : Separating φ) (c : Cell φ) (v : sphere (0 : V) 1) :
    v ∈ (cellSystem hφ).openCell c ↔ pattern φ v = c.1 := by
  obtain ⟨-, -, h1, h2⟩ := (exists_cellMap hφ c).choose_spec
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h1 x).mp hx
  · intro hv
    obtain ⟨x, hx⟩ := h2 v fun a b hab => by rwa [hv]
    exact ⟨x, (h1 x).mpr (hx.symm ▸ hv), hx⟩

/-! ### Actions of groups -/

section Action

variable {G : Type u} [Group G] [MulAction G Ψ] (ρ : G →* (V ≃ₗᵢ[ℝ] V))

omit [Finite Ψ] [FiniteDimensional ℝ V] in
/-- The order pattern of a translated vector. -/
theorem pattern_smul (hG : ∀ (g : G) a v, φ (g • a) (ρ g v) = φ a v) (g : G) (v : V) (a b : Ψ) :
    pattern φ (ρ g v) a b ↔ pattern φ v (g⁻¹ • a) (g⁻¹ • b) := by
  have h (c : Ψ) : φ c (ρ g v) = φ (g⁻¹ • c) v := by
    rw [← hG g (g⁻¹ • c) v, smul_inv_smul]
  rw [pattern, pattern, h, h]

/-- If a group permutes the linear functions, its action on the unit sphere is cellular. -/
theorem isCellular (hφ : Separating φ) (hG : ∀ (g : G) a v, φ (g • a) (ρ g v) = φ a v) :
    CellSystem.IsCellular (T := RepSphere ρ) (cellSystem hφ) G where
  smul_openCell g c := by
    obtain ⟨r, v, hv⟩ := c
    let d : Cell φ := ⟨fun a b => r (g⁻¹ • a) (g⁻¹ • b), g • (show RepSphere ρ from v),
      funext₂ fun a b => propext ((pattern_smul ρ hG g v a b).trans (by rw [hv]))⟩
    refine ⟨d, ?_, ?_⟩
    · have h : patternSpace φ d.1 = (patternSpace φ r).map (ρ g).toLinearEquiv.toLinearMap := by
        ext u
        have h1 (c : Ψ) : φ c u = φ (g⁻¹ • c) (ρ g⁻¹ u) := (hG g⁻¹ c u).symm
        have h2 : ρ g (ρ g⁻¹ u) = u := by
          change (ρ g * ρ g⁻¹) u = u
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        constructor
        · intro hu
          refine ⟨ρ g⁻¹ u, fun a b hab hba => ?_, h2⟩
          have h3 := hu (g • a) (g • b) (by change r _ _; rwa [inv_smul_smul, inv_smul_smul])
            (by change r _ _; rwa [inv_smul_smul, inv_smul_smul])
          rwa [h1, h1, inv_smul_smul, inv_smul_smul] at h3
        · rintro ⟨w, hw, rfl⟩ a b hab hba
          have h3 (c : Ψ) : φ c (ρ g w) = φ (g⁻¹ • c) w := by
            rw [← hG g (g⁻¹ • c) w, smul_inv_smul]
          exact (h3 a).trans ((hw _ _ hab hba).trans (h3 b).symm)
      change finrank ℝ (patternSpace φ d.1) - 1 = finrank ℝ (patternSpace φ r) - 1
      rw [h, LinearEquiv.finrank_map_eq]
    · ext x
      rw [mem_smul_set_iff_inv_smul_mem]
      refine (mem_openCell_iff hφ ⟨r, v, hv⟩ _).trans (Iff.trans ?_ (mem_openCell_iff hφ d x).symm)
      constructor
      · intro hx
        refine funext₂ fun a b => propext ?_
        have h1 := pattern_smul ρ hG g⁻¹ x.1 (g⁻¹ • a) (g⁻¹ • b)
        rw [inv_inv, smul_inv_smul, smul_inv_smul] at h1
        exact h1.symm.trans (iff_of_eq (congrFun₂ hx _ _))
      · intro hx
        refine funext₂ fun a b => propext ?_
        have h1 := pattern_smul ρ hG g⁻¹ x.1 a b
        rw [inv_inv] at h1
        refine h1.trans ((iff_of_eq (congrFun₂ hx _ _)).trans ?_)
        change r _ _ ↔ r _ _
        rw [inv_smul_smul, inv_smul_smul]
  smul_eq g c hg x hx := by
    have hgx : pattern φ (ρ g x.1) = pattern φ x.1 :=
      ((mem_openCell_iff hφ c _).mp (hg ▸ smul_mem_smul_set hx)).trans
        ((mem_openCell_iff hφ c _).mp hx).symm
    have h1 (a : Ψ) : φ a (ρ g x.1) = φ (g⁻¹ • a) x.1 := by
      rw [← hG g (g⁻¹ • a) x.1, smul_inv_smul]
    have h2 (a b : Ψ) : φ (g⁻¹ • a) x.1 ≤ φ (g⁻¹ • b) x.1 ↔ φ a x.1 ≤ φ b x.1 := by
      rw [← h1, ← h1]
      exact iff_of_eq (congrFun₂ hgx a b)
    have h3 (a : Ψ) (n : ℕ) : g⁻¹ • (g⁻¹ ^ n • a) = g⁻¹ ^ (n + 1) • a := by
      rw [smul_smul, pow_succ']
    have h4 (a : Ψ) : φ (g⁻¹ • a) x.1 = φ a x.1 := by
      rcases lt_trichotomy (φ (g⁻¹ • a) x.1) (φ a x.1) with h | h | h
      · have h5 : StrictAnti fun n : ℕ => φ (g⁻¹ ^ n • a) x.1 :=
          strictAnti_nat_of_succ_lt fun n => by
            induction n with
            | zero => simpa using h
            | succ n ih =>
              exact not_le.mp fun hc => (not_le.mpr ih) ((h2 _ _).mp (by
                rwa [h3 a n, h3 a (n + 1)]))
        exact (not_injective_infinite_finite (fun n : ℕ => g⁻¹ ^ n • a)
          fun m n hmn => h5.injective (congrArg (fun b => φ b x.1) hmn)).elim
      · exact h
      · have h5 : StrictMono fun n : ℕ => φ (g⁻¹ ^ n • a) x.1 :=
          strictMono_nat_of_lt_succ fun n => by
            induction n with
            | zero => simpa using h
            | succ n ih =>
              exact not_le.mp fun hc => (not_le.mpr ih) ((h2 _ _).mp (by
                rwa [h3 a n, h3 a (n + 1)]))
        exact (not_injective_infinite_finite (fun n : ℕ => g⁻¹ ^ n • a)
          fun m n hmn => h5.injective (congrArg (fun b => φ b x.1) hmn)).elim
    have h5 := hφ (ρ g x.1 - x.1) fun a b => by
      rw [map_sub, map_sub, h1, h1, h4, h4, sub_self, sub_self]
    exact Subtype.ext (sub_eq_zero.mp h5)

end Action

end TopComb.SphereArrangement
