module

public import TopComb.AdditiveInvariant.GComplex.OrbitProduct

/-!
# Finite `G`-complexes from a list of cells

Let `G` be a compact group and `Z` a Hausdorff `G`-space.

* `TopComb.FiniteCellData Z`: a finite family of equivariant cells `φ_i : Dⁿ → Z^{K_i}` whose open
  cells `G • φ_i(int Dⁿ)` partition `Z`, with `φ_i` injective modulo `K_i` on the interior, and
  whose boundary points lie in open cells of smaller dimension. By compactness this is the same as a
  finite `G`-complex (`FiniteCellData.toComplex`, `FiniteGComplex.cellData`).
* `TopComb.FiniteGComplex.sum`: the disjoint union of two finite `G`-complexes.
* `TopComb.FiniteGComplex.prodAlong π₁ π₂`: the product `Z × W` of a finite `G₁`-complex and a
  finite `G₂`-complex as a `Γ`-complex, for homomorphisms `π₁ : Γ → G₁`, `π₂ : Γ → G₂` which are
  jointly surjective, for example `Γ = G₁ × G₂`.

These are used for the groups `U(G; X)` of T. tom Dieck, *Transformation Groups*, IV §1.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric

namespace TopComb

universe u

section Data

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A finite family of equivariant cells which partition the `G`-space `Z`. -/
structure FiniteCellData (Z : GSpaceCat.{u} G) where
  /-- The index set of the `n`-cells. -/
  ι : ℕ → Type u
  finite : Finite (Σ n, ι n)
  /-- The subgroup `K` of the cell `G/K × Dⁿ`. -/
  isotropy : ∀ {n}, ι n → Subgroup G
  isClosed_isotropy : ∀ {n} (i : ι n), IsClosed (isotropy i : Set G)
  /-- The map `Dⁿ → Z^K`. -/
  charMap : ∀ {n}, ι n → C(CubeDisk n, Z)
  smul_charMap : ∀ {n} (i : ι n), ∀ k ∈ isotropy i, ∀ x, k • charMap i x = charMap i x
  injective : ∀ {n} {i j : ι n} {g h : G} {x y : CubeDisk n}, ‖(x : Fin n → ℝ)‖ < 1 →
    ‖(y : Fin n → ℝ)‖ < 1 → g • charMap i x = h • charMap j y →
      i = j ∧ x = y ∧ g⁻¹ * h ∈ isotropy i
  dim_eq : ∀ {n m} {i : ι n} {j : ι m} {g h : G} {x : CubeDisk n} {y : CubeDisk m},
    ‖(x : Fin n → ℝ)‖ < 1 → ‖(y : Fin m → ℝ)‖ < 1 → g • charMap i x = h • charMap j y → n = m
  exists_eq : ∀ z : Z, ∃ (n : ℕ) (i : ι n) (g : G) (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ < 1 ∧
    g • charMap i x = z
  boundary : ∀ {n} (i : ι n) (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → ∃ m < n, ∃ (j : ι m) (g : G)
    (y : CubeDisk m), ‖(y : Fin m → ℝ)‖ < 1 ∧ g • charMap j y = charMap i x

/-- The cells of a finite `G`-complex. -/
def FiniteGComplex.cellData (Z : FiniteGComplex G) : FiniteCellData Z.space where
  ι := Z.complex.cell
  finite := Z.finite
  isotropy i := Z.complex.isotropy _ i
  isClosed_isotropy i := (Z.complex.cells _).isClosed_isotropy i
  charMap i := Z.complex.charMap _ i
  smul_charMap i := (Z.complex.cells _).smul_charMap i
  injective := (Z.complex.cells _).injective
  dim_eq {n m i j g h x y} hx hy e := by
    by_contra hne
    exact disjoint_left.1 (Z.complex.disjoint_openCell (j := i) (j' := j)
      fun h' ↦ hne (congrArg Sigma.fst h'))
      ((Z.complex.cells n).smul_charMap_mem_openCell i g hx)
      (e ▸ (Z.complex.cells m).smul_charMap_mem_openCell j h hy)
  exists_eq z := by
    obtain ⟨n, j, g, x, hx, h⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
    exact ⟨n, j, g, x, hx, h⟩
  boundary {n} i x hx := by
    obtain ⟨m, hm, j, g, y, hy, h⟩ := (Z.complex.mem_base_or_exists_mem_openCell
      ((Z.complex.cells n).charMap_mem_base i x hx)).resolve_left id
    exact ⟨m, hm, j, g, y, hy, h⟩

namespace FiniteCellData

variable {Z : GSpaceCat.{u} G} (D : FiniteCellData Z)

/-- The union of the open cells of dimension `< n`. -/
def skel (n : ℕ) : Set Z :=
  {z | ∃ m < n, ∃ (i : D.ι m) (g : G) (x : CubeDisk m), ‖(x : Fin m → ℝ)‖ < 1 ∧
    g • D.charMap i x = z}

theorem smul_charMap_mem_skel {n m : ℕ} (h : m < n) (i : D.ι m) (g : G) (x : CubeDisk m) :
    g • D.charMap i x ∈ D.skel n := by
  rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
  · exact ⟨m, h, i, g, x, hx, rfl⟩
  · obtain ⟨k, hk, j, a, y, hy, e⟩ := D.boundary i x hx
    exact ⟨k, hk.trans h, j, g * a, y, hy, by rw [mul_smul, e]⟩

theorem isClosed_skel [CompactSpace G] [T2Space Z] (n : ℕ) : IsClosed (D.skel n) := by
  have := D.finite
  have h1 : D.skel n = ⋃ p : {p : Σ m, D.ι m // p.1 < n},
      range fun q : G × CubeDisk p.1.1 ↦ q.1 • D.charMap p.1.2 q.2 := by
    ext z
    constructor
    · rintro ⟨m, hm, i, g, x, -, rfl⟩
      exact mem_iUnion.2 ⟨⟨⟨m, i⟩, hm⟩, (g, x), rfl⟩
    · intro hz
      obtain ⟨⟨⟨m, i⟩, hm⟩, ⟨g, x⟩, rfl⟩ := mem_iUnion.1 hz
      exact D.smul_charMap_mem_skel hm i g x
  rw [h1]
  exact isClosed_iUnion_of_finite fun p ↦ (isCompact_range (by fun_prop)).isClosed

theorem charMap_notMem_skel {n : ℕ} (i : D.ι n) {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ < 1) :
    D.charMap i x ∉ D.skel n := by
  rintro ⟨m, hm, j, g, y, hy, h⟩
  exact hm.ne (D.dim_eq (g := g) (h := 1) hy hx (by rw [h, one_smul]))

/-- The `n`-cells as a cell attachment. -/
def attachment [CompactSpace G] [T2Space Z] (n : ℕ) :
    GCellAttachment.{u, u, u} G (D.skel n) (D.skel (n + 1)) n where
  ι := D.ι n
  isotropy := D.isotropy
  isClosed_isotropy := D.isClosed_isotropy
  charMap := D.charMap
  smul_charMap := D.smul_charMap
  subset := fun _ ⟨m, hm, h⟩ ↦ ⟨m, hm.trans n.lt_succ_self, h⟩
  smul_mem_base := by
    rintro g _ ⟨m, hm, i, a, x, hx, rfl⟩
    exact ⟨m, hm, i, g * a, x, hx, mul_smul _ _ _⟩
  smul_charMap_mem i g x := D.smul_charMap_mem_skel n.lt_succ_self i g x
  charMap_mem_base i x hx := D.boundary i x hx
  charMap_notMem_base i _ hx := D.charMap_notMem_skel i hx
  injective := D.injective
  exists_eq := by
    rintro _ ⟨m, hm, i, g, x, hx, rfl⟩ h
    obtain rfl : m = n := le_antisymm (Nat.lt_succ_iff.1 hm) (not_lt.1 fun h' ↦
      h ⟨m, h', i, g, x, hx, rfl⟩)
    exact ⟨i, g, x, hx, rfl⟩
  isClosed_of S hS hS' hcell := by
    have := D.finite
    have : Finite (D.ι n) := Finite.of_injective (Sigma.mk n) sigma_mk_injective
    have h1 : S = (S ∩ D.skel n) ∪ ⋃ i : D.ι n, (fun p : G × CubeDisk n ↦ p.1 • D.charMap i p.2) ''
        {p | p.1 • D.charMap i p.2 ∈ S} := by
      ext z
      constructor
      · intro hz
        by_cases h : z ∈ D.skel n
        · exact .inl ⟨hz, h⟩
        · obtain ⟨m, hm, i, g, x, hx, rfl⟩ := hS hz
          obtain rfl : m = n := le_antisymm (Nat.lt_succ_iff.1 hm) (not_lt.1 fun h' ↦
            h ⟨m, h', i, g, x, hx, rfl⟩)
          exact .inr (mem_iUnion.2 ⟨i, (g, x), hz, rfl⟩)
      · rintro (h | h)
        · exact h.1
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
          exact hp
    rw [h1]
    exact hS'.union (isClosed_iUnion_of_finite fun i ↦
      ((hcell i).isCompact.image (by fun_prop)).isClosed)

/-- The `G`-complex structure defined by the cells. -/
def toGCWComplex [CompactSpace G] [T2Space Z] : GCWComplex G (univ : Set Z) where
  skeletonLT := D.skel
  skeletonLT_zero := by
    ext z
    exact ⟨fun ⟨m, hm, _⟩ ↦ absurd hm (Nat.not_lt_zero m), fun h ↦ h.elim⟩
  isGCellAttachment n := (D.attachment n).isGCellAttachment
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨n, i, g, x, hx, h⟩ := D.exists_eq z
    exact mem_iUnion.2 ⟨n + 1, n, n.lt_succ_self, i, g, x, hx, h⟩
  isClosed_of_inter S _ h := by
    have := D.finite
    obtain ⟨N, hN⟩ : ∃ N, ∀ p : Σ n, D.ι n, p.1 < N := by
      obtain ⟨N, hN⟩ := (finite_range fun p : Σ n, D.ι n ↦ p.1).bddAbove
      exact ⟨N + 1, fun p ↦ Nat.lt_succ_of_le (hN ⟨p, rfl⟩)⟩
    have h1 : D.skel N = univ := eq_univ_of_forall fun z ↦ by
      obtain ⟨n, i, g, x, hx, h⟩ := D.exists_eq z
      exact ⟨n, hN ⟨n, i⟩, i, g, x, hx, h⟩
    simpa [h1] using h N

/-- **A finite `G`-complex from its cells.** -/
def toComplex [CompactSpace G] [T2Space Z] : FiniteGComplex G where
  space := Z
  complex := D.toGCWComplex
  finite := by
    have := D.finite
    refine Finite.of_equiv (Σ n, D.ι n) (Equiv.sigmaCongrRight fun n ↦ ?_)
    exact (RelGCWComplex.exists_cell_equiv D.toGCWComplex (D.attachment n)).choose.symm

@[simp] theorem toComplex_space [CompactSpace G] [T2Space Z] : D.toComplex.space = Z := rfl

end FiniteCellData

/-! ### Disjoint unions -/

section Sum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The disjoint union of two `G`-spaces. -/
abbrev GSpaceCat.sum (Z W : GSpaceCat.{u} G) : GSpaceCat.{u} G where
  carrier := Z ⊕ W
  cont := ⟨continuous_prod_sum_iff.2 ⟨continuous_inl.comp continuous_smul,
    continuous_inr.comp continuous_smul⟩⟩

/-- The cells of a disjoint union. -/
def FiniteCellData.sum {Z W : GSpaceCat.{u} G} (D : FiniteCellData Z) (E : FiniteCellData W) :
    FiniteCellData (Z.sum W) where
  ι n := D.ι n ⊕ E.ι n
  finite := by
    have := D.finite
    have := E.finite
    exact Finite.of_equiv _ (Equiv.sigmaSumDistrib D.ι E.ι).symm
  isotropy := Sum.elim D.isotropy E.isotropy
  isClosed_isotropy := by
    rintro n (i | i)
    exacts [D.isClosed_isotropy i, E.isClosed_isotropy i]
  charMap := Sum.elim (fun i ↦ (⟨Sum.inl, continuous_inl⟩ : C(Z, Z ⊕ W)).comp (D.charMap i))
    fun i ↦ (⟨Sum.inr, continuous_inr⟩ : C(W, Z ⊕ W)).comp (E.charMap i)
  smul_charMap := by
    rintro n (i | i) k hk x
    exacts [congrArg Sum.inl (D.smul_charMap i k hk x), congrArg Sum.inr (E.smul_charMap i k hk x)]
  injective := by
    rintro n (i | i) (j | j) g h x y hx hy e
    · obtain ⟨rfl, h1⟩ := D.injective hx hy (Sum.inl_injective e)
      exact ⟨rfl, h1⟩
    · cases e
    · cases e
    · obtain ⟨rfl, h1⟩ := E.injective hx hy (Sum.inr_injective e)
      exact ⟨rfl, h1⟩
  dim_eq := by
    rintro n m (i | i) (j | j) g h x y hx hy e
    · exact D.dim_eq hx hy (Sum.inl_injective e)
    · cases e
    · cases e
    · exact E.dim_eq hx hy (Sum.inr_injective e)
  exists_eq := by
    rintro (z | z)
    · obtain ⟨n, i, g, x, hx, h⟩ := D.exists_eq z
      exact ⟨n, .inl i, g, x, hx, congrArg Sum.inl h⟩
    · obtain ⟨n, i, g, x, hx, h⟩ := E.exists_eq z
      exact ⟨n, .inr i, g, x, hx, congrArg Sum.inr h⟩
  boundary := by
    rintro n (i | i) x hx
    · obtain ⟨m, hm, j, g, y, hy, h⟩ := D.boundary i x hx
      exact ⟨m, hm, .inl j, g, y, hy, congrArg Sum.inl h⟩
    · obtain ⟨m, hm, j, g, y, hy, h⟩ := E.boundary i x hx
      exact ⟨m, hm, .inr j, g, y, hy, congrArg Sum.inr h⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The disjoint union of two finite `G`-complexes. -/
def FiniteGComplex.sum (Z W : FiniteGComplex G) : FiniteGComplex G :=
  have := Z.t2Space
  have := W.t2Space
  (Z.cellData.sum W.cellData).toComplex

theorem FiniteGComplex.sum_space (Z W : FiniteGComplex G) :
    (Z.sum W).space = Z.space.sum W.space := rfl

end Sum

end Data

/-! ### Products -/

section Prod

/-- The coordinates of a point of `D^{a+b}` in `D^a` and `D^b`. -/
theorem norm_le_iff_of_add {a b n : ℕ} (h : a + b = n) (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ‖fun i ↦ x (Fin.cast h (Fin.castAdd b i))‖ ≤ r ∧
      ‖fun j ↦ x (Fin.cast h (Fin.natAdd a j))‖ ≤ r := by
  subst h
  rw [pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun h ↦ ⟨fun i ↦ h _, fun j ↦ h _⟩, fun h k ↦ Fin.addCases h.1 h.2 k⟩

/-- The cube `D^{a+b}` is `D^a × D^b`. -/
def prodCube {a b n : ℕ} (h : a + b = n) : CubeDisk n ≃ₜ CubeDisk a × CubeDisk b where
  toFun x := (⟨fun i ↦ x.1 (Fin.cast h (Fin.castAdd b i)), mem_closedBall_zero_iff.2
      ((norm_le_iff_of_add h x.1 zero_le_one).1 x.norm_le_one).1⟩,
    ⟨fun j ↦ x.1 (Fin.cast h (Fin.natAdd a j)), mem_closedBall_zero_iff.2
      ((norm_le_iff_of_add h x.1 zero_le_one).1 x.norm_le_one).2⟩)
  invFun p := ⟨fun k ↦ Fin.addCases p.1.1 p.2.1 (Fin.cast h.symm k), mem_closedBall_zero_iff.2
    ((norm_le_iff_of_add h _ zero_le_one).2 ⟨by simpa using p.1.norm_le_one,
      by simpa using p.2.norm_le_one⟩)⟩
  left_inv x := by
    subst h
    refine Subtype.ext (funext fun k ↦ ?_)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_)) <;> simp
  continuous_toFun := by
    refine .prodMk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _)
      (Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _) <;>
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    subst h
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · refine ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).congr
        fun p ↦ ?_
      simp
    · refine ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).congr
        fun p ↦ ?_
      simp

theorem norm_prodCube {a b n : ℕ} (h : a + b = n) (x : CubeDisk n) :
    ‖(x : Fin n → ℝ)‖ =
      max ‖((prodCube h x).1 : Fin a → ℝ)‖ ‖((prodCube h x).2 : Fin b → ℝ)‖ := by
  refine le_antisymm ((norm_le_iff_of_add h x.1 (le_max_of_le_left (norm_nonneg _))).2
    ⟨le_max_left _ _, le_max_right _ _⟩) ?_
  obtain ⟨h1, h2⟩ := (norm_le_iff_of_add h x.1 (norm_nonneg _)).1 le_rfl
  exact max_le h1 h2

variable {Γ G₁ G₂ : Type u} [Group Γ] [TopologicalSpace Γ] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂] (π₁ : Γ →ₜ* G₁) (π₂ : Γ →ₜ* G₂)

/-- The product `Z × W` with `γ (z, w) = (π₁(γ) z, π₂(γ) w)`. -/
def GSpaceCat.prodAlong (Z : GSpaceCat.{u} G₁) (W : GSpaceCat.{u} G₂) : GSpaceCat.{u} Γ :=
  letI : MulAction Γ (Z × W) :=
    { smul := fun γ p ↦ (π₁ γ • p.1, π₂ γ • p.2)
      one_smul := fun p ↦ by
        change (π₁ 1 • p.1, π₂ 1 • p.2) = p
        rw [map_one, map_one, one_smul, one_smul]
      mul_smul := fun γ δ p ↦ by
        change (π₁ (γ * δ) • p.1, π₂ (γ * δ) • p.2) = (π₁ γ • π₁ δ • p.1, π₂ γ • π₂ δ • p.2)
        rw [map_mul, map_mul, mul_smul, mul_smul] }
  { carrier := Z × W
    cont := ⟨((π₁.continuous_toFun.comp continuous_fst).smul continuous_snd.fst).prodMk
      ((π₂.continuous_toFun.comp continuous_fst).smul continuous_snd.snd)⟩ }

variable {π₁ π₂}

theorem GSpaceCat.prodAlong_smul {Z : GSpaceCat.{u} G₁} {W : GSpaceCat.{u} G₂} (γ : Γ) (z : Z)
    (w : W) : γ • (show prodAlong π₁ π₂ Z W from (z, w)) = (π₁ γ • z, π₂ γ • w) := rfl

/-- A point of a closed cell lies in an open cell of at most the same dimension. -/
theorem FiniteCellData.exists_le {Z : GSpaceCat.{u} G₁} (D : FiniteCellData Z) {n : ℕ}
    (i : D.ι n) (x : CubeDisk n) : ∃ m ≤ n, ∃ (j : D.ι m) (g : G₁) (y : CubeDisk m),
      ‖(y : Fin m → ℝ)‖ < 1 ∧ g • D.charMap j y = D.charMap i x ∧
        (‖(x : Fin n → ℝ)‖ = 1 → m < n) := by
  rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
  · exact ⟨n, le_rfl, i, 1, x, hx, one_smul _ _, fun h ↦ absurd h hx.ne⟩
  · obtain ⟨m, hm, j, g, y, hy, h⟩ := D.boundary i x hx
    exact ⟨m, hm.le, j, g, y, hy, h, fun _ ↦ hm⟩

/-- The cells of a product. -/
def FiniteCellData.prodAlong {Z : GSpaceCat.{u} G₁} {W : GSpaceCat.{u} G₂}
    (hπ : Function.Surjective fun γ : Γ ↦ (π₁ γ, π₂ γ)) (D : FiniteCellData Z)
    (E : FiniteCellData W) : FiniteCellData (GSpaceCat.prodAlong π₁ π₂ Z W) where
  ι n := {p : (Σ a, D.ι a) × (Σ b, E.ι b) // p.1.1 + p.2.1 = n}
  finite := by
    have := D.finite
    have := E.finite
    exact Finite.of_equiv _
      (Equiv.sigmaFiberEquiv fun p : (Σ a, D.ι a) × (Σ b, E.ι b) ↦ p.1.1 + p.2.1).symm
  isotropy p := (D.isotropy p.1.1.2).comap π₁.toMonoidHom ⊓
    (E.isotropy p.1.2.2).comap π₂.toMonoidHom
  isClosed_isotropy p := ((D.isClosed_isotropy p.1.1.2).preimage π₁.continuous_toFun).inter
    ((E.isClosed_isotropy p.1.2.2).preimage π₂.continuous_toFun)
  charMap p := ⟨fun x ↦ (D.charMap p.1.1.2 (prodCube p.2 x).1,
      E.charMap p.1.2.2 (prodCube p.2 x).2),
    ((D.charMap _).continuous.comp (prodCube p.2).continuous.fst).prodMk
      ((E.charMap _).continuous.comp (prodCube p.2).continuous.snd)⟩
  smul_charMap p γ hγ x := Prod.ext (D.smul_charMap _ _ hγ.1 _) (E.smul_charMap _ _ hγ.2 _)
  injective := by
    rintro n ⟨⟨⟨a, i⟩, ⟨b, j⟩⟩, h⟩ ⟨⟨⟨a', i'⟩, ⟨b', j'⟩⟩, h'⟩ γ δ x y hx hy e
    rw [norm_prodCube h, max_lt_iff] at hx
    rw [norm_prodCube h', max_lt_iff] at hy
    have e₁ : π₁ γ • D.charMap i (prodCube h x).1 = π₁ δ • D.charMap i' (prodCube h' y).1 :=
      congrArg Prod.fst e
    have e₂ : π₂ γ • E.charMap j (prodCube h x).2 = π₂ δ • E.charMap j' (prodCube h' y).2 :=
      congrArg Prod.snd e
    obtain rfl : a = a' := D.dim_eq hx.1 hy.1 e₁
    obtain rfl : b = b' := E.dim_eq hx.2 hy.2 e₂
    obtain ⟨rfl, h1, h2⟩ := D.injective hx.1 hy.1 e₁
    obtain ⟨rfl, h3, h4⟩ := E.injective hx.2 hy.2 e₂
    refine ⟨rfl, (prodCube h).injective (Prod.ext h1 h3), ?_, ?_⟩
    · change π₁ (γ⁻¹ * δ) ∈ D.isotropy i
      rwa [map_mul, map_inv]
    · change π₂ (γ⁻¹ * δ) ∈ E.isotropy j
      rwa [map_mul, map_inv]
  dim_eq := by
    rintro n m ⟨⟨⟨a, i⟩, ⟨b, j⟩⟩, h⟩ ⟨⟨⟨a', i'⟩, ⟨b', j'⟩⟩, h'⟩ γ δ x y hx hy e
    rw [norm_prodCube h, max_lt_iff] at hx
    rw [norm_prodCube h', max_lt_iff] at hy
    have e₁ : π₁ γ • D.charMap i (prodCube h x).1 = π₁ δ • D.charMap i' (prodCube h' y).1 :=
      congrArg Prod.fst e
    have e₂ : π₂ γ • E.charMap j (prodCube h x).2 = π₂ δ • E.charMap j' (prodCube h' y).2 :=
      congrArg Prod.snd e
    have h1 : a = a' := D.dim_eq hx.1 hy.1 e₁
    have h2 : b = b' := E.dim_eq hx.2 hy.2 e₂
    exact h.symm.trans ((congrArg₂ (· + ·) h1 h2).trans h')
  exists_eq := by
    rintro ⟨z, w⟩
    obtain ⟨a, i, g, x, hx, rfl⟩ := D.exists_eq z
    obtain ⟨b, j, k, y, hy, rfl⟩ := E.exists_eq w
    obtain ⟨γ, hγ⟩ := hπ (g, k)
    obtain ⟨rfl, rfl⟩ : π₁ γ = g ∧ π₂ γ = k := ⟨congrArg Prod.fst hγ, congrArg Prod.snd hγ⟩
    refine ⟨a + b, ⟨⟨⟨a, i⟩, ⟨b, j⟩⟩, rfl⟩, γ, (prodCube rfl).symm (x, y), ?_, ?_⟩
    · rw [norm_prodCube rfl, Homeomorph.apply_symm_apply]
      exact max_lt hx hy
    · change (π₁ γ • D.charMap i (prodCube rfl ((prodCube rfl).symm (x, y))).1,
        π₂ γ • E.charMap j (prodCube rfl ((prodCube rfl).symm (x, y))).2) = _
      rw [Homeomorph.apply_symm_apply]
  boundary := by
    rintro n ⟨⟨⟨a, i⟩, ⟨b, j⟩⟩, h⟩ x hx
    obtain ⟨m, hm, i', g, y, hy, e₁, h1⟩ := D.exists_le i (prodCube h x).1
    obtain ⟨m', hm', j', k, y', hy', e₂, h2⟩ := E.exists_le j (prodCube h x).2
    obtain ⟨γ, hγ⟩ := hπ (g, k)
    obtain ⟨rfl, rfl⟩ : π₁ γ = g ∧ π₂ γ = k := ⟨congrArg Prod.fst hγ, congrArg Prod.snd hγ⟩
    have h' : a + b = n := h
    refine ⟨m + m', ?_, ⟨⟨⟨m, i'⟩, ⟨m', j'⟩⟩, rfl⟩, γ, (prodCube rfl).symm (y, y'), ?_, ?_⟩
    · rw [norm_prodCube h] at hx
      rcases max_choice ‖((prodCube h x).1 : Fin a → ℝ)‖ ‖((prodCube h x).2 : Fin b → ℝ)‖ with
        h3 | h3
      · have := h1 (h3 ▸ hx)
        omega
      · have := h2 (h3 ▸ hx)
        omega
    · rw [norm_prodCube rfl, Homeomorph.apply_symm_apply]
      exact max_lt hy hy'
    · change (π₁ γ • D.charMap i' (prodCube rfl ((prodCube rfl).symm (y, y'))).1,
        π₂ γ • E.charMap j' (prodCube rfl ((prodCube rfl).symm (y, y'))).2) = _
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext e₁ e₂

/-- **The product of finite complexes** `Z` for `G₁` and `W` for `G₂` as a complex for a compact
group `Γ` with a surjection `Γ → G₁ × G₂`. -/
def FiniteGComplex.prodAlong [CompactSpace Γ] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    (hπ : Function.Surjective fun γ : Γ ↦ (π₁ γ, π₂ γ)) (Z : FiniteGComplex G₁)
    (W : FiniteGComplex G₂) : FiniteGComplex Γ :=
  have := Z.t2Space
  have := W.t2Space
  have : T2Space (GSpaceCat.prodAlong π₁ π₂ Z.space W.space) :=
    inferInstanceAs (T2Space (Z.space × W.space))
  (Z.cellData.prodAlong hπ W.cellData).toComplex

theorem FiniteGComplex.prodAlong_space [CompactSpace Γ] [IsTopologicalGroup G₁]
    [IsTopologicalGroup G₂] (hπ : Function.Surjective fun γ : Γ ↦ (π₁ γ, π₂ γ))
    (Z : FiniteGComplex G₁) (W : FiniteGComplex G₂) :
    (Z.prodAlong hπ W).space = GSpaceCat.prodAlong π₁ π₂ Z.space W.space := rfl

end Prod

end TopComb
