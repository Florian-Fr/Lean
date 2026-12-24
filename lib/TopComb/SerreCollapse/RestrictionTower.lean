module

public import TopComb.SerreCollapse.Differentials
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# The spectral sequence of a tower of restrictions

Let `L` be a cochain complex of modules in non-negative degrees with surjective maps `L → L j`,
`j ∈ ℤ`, onto cochain complexes and compatible maps `L j → L i` for `i ≤ j`
(`TopComb.RestrictionTower`). For a space `Y` with an increasing family of subsets `Y j` this is the
restriction of singular cochains of `Y` to the subsets `Y j`. The kernels
`F^p = ker (L → L (p - 1))` form a decreasing filtration of `L` with the spectral sequence
`TopComb.RestrictionTower.spectralSequence`. It degenerates (`TopComb.RestrictionTower.Degenerates`)
if `d_r = 0` for all `r ≥ 2`.

* `TopComb.RestrictionTower.degenerates_of_lifts`: the spectral sequence degenerates if for all
  `i < j` every class of `Hⁿ(L j)` has the same restriction to `L i` as some class of `Hⁿ(L)`.
* `TopComb.RestrictionTower.exists_lift_of_degenerates`: if the differentials `d_r`, `r ≥ 2`,
  vanish on the column `p = 0` and `L (-1) = 0`, for every class of `Hⁿ(L 1)` and every `j` there is
  a class of `Hⁿ(L j)` with the same restriction to `L 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

variable {R : Type*} [Ring R]

theorem mem_subobjectSubmodule_kernelSubobject {K K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : K ⟶ K') (n : ℤ) (x : K.X n) :
    x ∈ subobjectSubmodule (kernelSubobject g) n ↔ g.f n x = 0 := by
  have h : (ShortComplex.mk (kernelSubobject g).arrow g (kernelSubobject_arrow_comp g)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit (kernelIsKernel g)
      (Fork.ext (kernelSubobjectIso g).symm (by simp)))
  have h' := h.map (HomologicalComplex.eval _ _ n)
  constructor
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (congrArg (fun f : (kernelSubobject g :
      CochainComplex (ModuleCat R) ℤ) ⟶ K' ↦ f.f n) (kernelSubobject_arrow_comp g)) y
  · exact (ShortComplex.moduleCat_exact_iff _).1 h' x

/-- A tower of restrictions of a cochain complex `L` in non-negative degrees: surjective maps
`L → L j`, `j ∈ ℤ`, and compatible maps `L j → L i` for `i ≤ j`. -/
structure RestrictionTower (L : CochainComplex (ModuleCat.{v} R) ℕ) where
  /-- The complexes `L j`. -/
  obj : ℤ → CochainComplex (ModuleCat.{v} R) ℕ
  /-- The restrictions `L → L j`. -/
  res : ∀ j, L ⟶ obj j
  /-- The restrictions `L j → L i`, `i ≤ j`. -/
  trans : ∀ {i j}, i ≤ j → (obj j ⟶ obj i)
  res_trans : ∀ {i j} (h : i ≤ j), res j ≫ trans h = res i
  surjective : ∀ j n, Function.Surjective ((res j).f n)

namespace RestrictionTower

variable {L : CochainComplex (ModuleCat.{v} R) ℕ} (T : RestrictionTower L)

theorem trans_res_apply {i j : ℤ} (h : i ≤ j) (n : ℕ) (x : L.X n) :
    (T.trans h).f n ((T.res j).f n x) = (T.res i).f n x :=
  ConcreteCategory.congr_hom (congrArg (fun f ↦ HomologicalComplex.Hom.f f n) (T.res_trans h)) x

theorem res_eq_zero_of_le {i j : ℤ} (h : i ≤ j) (n : ℕ) {x : L.X n} (hx : (T.res j).f n x = 0) :
    (T.res i).f n x = 0 := by
  rw [← T.trans_res_apply h, hx, map_zero]

theorem res_d (j : ℤ) (n m : ℕ) (x : L.X n) :
    (T.res j).f m (L.d n m x) = (T.obj j).d n m ((T.res j).f n x) :=
  (ConcreteCategory.congr_hom ((T.res j).comm n m) x).symm

/-- The filtration `F^p = ker (L → L (p - 1))`, of the complex `L` reindexed along `ℕ ⊆ ℤ`. -/
def filtration (p : ℤ) : Subobject (L.extend ComplexShape.embeddingUpNat) :=
  kernelSubobject (extendMap (T.res (p - 1)) ComplexShape.embeddingUpNat)

/-- An element of non-negative degree of the reindexed complex. -/
def toExtend (n : ℕ) : L.X n ≃ₗ[R] (L.extend ComplexShape.embeddingUpNat).X (n : ℤ) :=
  (L.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).symm.toLinearEquiv

theorem extendMap_toExtend {L' : CochainComplex (ModuleCat.{v} R) ℕ} (f : L ⟶ L') (n : ℕ)
    (x : L.X n) : (extendMap f ComplexShape.embeddingUpNat).f (n : ℤ) (toExtend n x) =
      toExtend n (f.f n x) := by
  rw [extendMap_f f ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
  refine congrArg (toExtend n) (congrArg (f.f n) ?_)
  exact (toExtend n).symm_apply_apply x

theorem d_toExtend (n m : ℕ) (x : L.X n) :
    (L.extend ComplexShape.embeddingUpNat).d (n : ℤ) (m : ℤ) (toExtend n x) =
      toExtend m (L.d n m x) := by
  rw [L.extend_d_eq ComplexShape.embeddingUpNat (i := n) (j := m) (i' := (n : ℤ))
    (j' := (m : ℤ)) rfl rfl]
  refine congrArg (toExtend m) (congrArg (L.d n m) ?_)
  exact (toExtend n).symm_apply_apply x

theorem toExtend_mem_filtration (p : ℤ) (n : ℕ) (x : L.X n) :
    toExtend n x ∈ subobjectSubmodule (T.filtration p) (n : ℤ) ↔ (T.res (p - 1)).f n x = 0 := by
  rw [filtration, mem_subobjectSubmodule_kernelSubobject, extendMap_toExtend,
    LinearEquiv.map_eq_zero_iff]

theorem antitone_filtration : Antitone T.filtration := by
  intro p q h
  refine le_kernelSubobject _ _ ?_
  have : extendMap (T.res (p - 1)) ComplexShape.embeddingUpNat =
      extendMap (T.res (q - 1)) ComplexShape.embeddingUpNat ≫
        extendMap (T.trans (show p - 1 ≤ q - 1 by lia)) ComplexShape.embeddingUpNat := by
    rw [← extendMap_comp, T.res_trans]
  rw [this, ← Category.assoc]
  exact (congrArg (· ≫ _) (kernelSubobject_arrow_comp _)).trans zero_comp

/-- **The spectral sequence of a tower of restrictions**: the spectral sequence of the filtration
`F^p = ker (L → L (p - 1))`, with `d_r : E_r^{p,q} → E_r^{p+r,q-r+1}` and
`E₁^{p,q} = H^{p+q}(F^p/F^{p+1})`. -/
abbrev spectralSequence : CohomologicalSpectralSequence (ModuleCat.{v} R) 1 :=
  CochainComplex.decreasingFiltrationSpectralSequence T.filtration T.antitone_filtration

/-- All differentials `d_r`, `r ≥ 2`, that start in the column `p` vanish. For `p = 0` this says
that `E₂^{0,*}` consists of permanent cocycles. -/
def ColumnDegenerates (p : ℤ) : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r) (q : ℤ) (b : ℤ × ℤ), (T.spectralSequence.page r (by lia)).d (p, q) b = 0

/-- The spectral sequence degenerates: all differentials `d_r`, `r ≥ 2`, vanish. -/
def Degenerates : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r) (a b : ℤ × ℤ), (T.spectralSequence.page r (by lia)).d a b = 0

variable {T} in
theorem Degenerates.column (hT : T.Degenerates) (p : ℤ) : T.ColumnDegenerates p :=
  fun r hr q b ↦ hT r hr (p, q) b

/-- A differential of the spectral sequence vanishes if and only if elements of `F^p` with boundary
in `F^{p+r}` can be corrected by elements of `F^{p+1}`. -/
theorem page_d_eq_zero_iff (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (n : ℕ) (hn : (n : ℤ) = p + q) :
    (T.spectralSequence.page r hr).d (p, q) (p + r, q - r + 1) = 0 ↔
      ∀ x : L.X n, (T.res (p - 1)).f n x = 0 → (T.res (p + r - 1)).f (n + 1) (L.d n (n + 1) x) = 0 →
        ∃ y : L.X n, (T.res p).f n y = 0 ∧
          (T.res (p + r)).f (n + 1) (L.d n (n + 1) (x - y)) = 0 := by
  rw [decreasingFiltration_page_d_eq_zero_iff T.filtration T.antitone_filtration r hr p q _ _ n
    ((n + 1 : ℕ) : ℤ) rfl rfl hn (by simp)]
  have h₁ : p + 1 - 1 = p := by lia
  have h₂ : p + r + 1 - 1 = p + r := by lia
  constructor
  · intro h x hx hdx
    obtain ⟨y, hy, hxy⟩ := h (toExtend n x) ((T.toExtend_mem_filtration p n x).2 hx)
      (by rw [d_toExtend]; exact (T.toExtend_mem_filtration _ _ _).2 hdx)
    obtain ⟨y, rfl⟩ := (toExtend n).surjective y
    rw [← map_sub, d_toExtend, toExtend_mem_filtration, h₂] at hxy
    rw [toExtend_mem_filtration, h₁] at hy
    exact ⟨y, hy, hxy⟩
  · intro h x hx hdx
    obtain ⟨x, rfl⟩ := (toExtend n).surjective x
    rw [toExtend_mem_filtration] at hx
    rw [d_toExtend, toExtend_mem_filtration] at hdx
    obtain ⟨y, hy, hxy⟩ := h x hx hdx
    refine ⟨toExtend n y, ?_, ?_⟩
    · rwa [toExtend_mem_filtration, h₁]
    · rwa [← map_sub, d_toExtend, toExtend_mem_filtration, h₂]

/-- The differentials `d_r`, `r ≥ 2`, that start in the column `p` vanish if and only if the
condition of `TopComb.RestrictionTower.page_d_eq_zero_iff` holds for `p` and all `r ≥ 2`. -/
theorem columnDegenerates_iff (p : ℤ) : T.ColumnDegenerates p ↔
    ∀ (r : ℤ), 2 ≤ r → ∀ (n : ℕ) (x : L.X n), (T.res (p - 1)).f n x = 0 →
      (T.res (p + r - 1)).f (n + 1) (L.d n (n + 1) x) = 0 →
        ∃ y : L.X n, (T.res p).f n y = 0 ∧
          (T.res (p + r)).f (n + 1) (L.d n (n + 1) (x - y)) = 0 := by
  constructor
  · intro h r hr n
    exact (T.page_d_eq_zero_iff r (by lia) p (n - p) n (by lia)).1 (h r hr _ _)
  · intro h r hr q b
    by_cases hb : (p + r, q - r + 1) = b
    · subst hb
      rcases lt_or_ge (p + q) 0 with hn | hn
      · refine (decreasingFiltration_page_d_eq_zero_iff T.filtration T.antitone_filtration r
          (by lia) p q _ _ (p + q) _ rfl rfl rfl rfl).2 fun x _ _ ↦ ?_
        have : IsZero ((L.extend ComplexShape.embeddingUpNat).X (p + q)) :=
          L.isZero_extend_X _ _ fun i hi ↦ by
            rw [ComplexShape.embeddingUpNat_f] at hi
            lia
        have := ModuleCat.subsingleton_of_isZero this
        refine ⟨0, zero_mem _, ?_⟩
        rw [Subsingleton.elim (x - 0) 0, map_zero]
        exact zero_mem _
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn
        exact (T.page_d_eq_zero_iff r (by lia) p q n hn.symm).2 (h r hr n)
    · refine (T.spectralSequence.page r (by lia)).shape _ _ fun hrel ↦ hb ?_
      have : (p, q) + ((r, 1 - r) : ℤ × ℤ) = b := hrel
      rw [← this, Prod.mk_add_mk]
      congr 1
      lia

/-! ### Classes and representatives -/

theorem exists_cocycle (K : CochainComplex (ModuleCat.{v} R) ℕ) {n : ℕ} (α : K.homology n) :
    ∃ z : K.cycles n, K.homologyπ n z = α :=
  (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance α

theorem exists_cycles (K : CochainComplex (ModuleCat.{v} R) ℕ) {n : ℕ} (x : K.X n)
    (hx : K.d n (n + 1) x = 0) : ∃ z : K.cycles n, K.iCycles n z = x := by
  have hex : (ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (by simp)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))
  exact (ShortComplex.moduleCat_exact_iff _).1 hex x hx

theorem d_iCycles_apply (K : CochainComplex (ModuleCat.{v} R) ℕ) {n : ℕ} (m : ℕ)
    (z : K.cycles n) : K.d n m (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n m) z

/-- Cocycles with the same class differ by a coboundary. -/
theorem exists_d_of_homologyπ_eq (K : CochainComplex (ModuleCat.{v} R) ℕ) {n : ℕ}
    {z w : K.cycles n} (h : K.homologyπ n z = K.homologyπ n w) :
    ∃ u : K.X (n - 1), K.iCycles n z = K.iCycles n w + K.d (n - 1) n u := by
  have hprev : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => simp
    | succ n => simp
  have hex : (ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n - 1) n hprev)
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (z - w) (by
    change K.homologyπ n (z - w) = 0
    rw [map_sub, h, sub_self])
  refine ⟨u, ?_⟩
  have h₁ : K.d (n - 1) n u = K.iCycles n (K.toCycles (n - 1) n u) :=
    (ConcreteCategory.congr_hom (K.toCycles_i (n - 1) n) u).symm
  rw [h₁, show K.toCycles (n - 1) n u = z - w from hu, map_sub]
  abel

theorem homologyMap_homologyπ {K K' : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ K') {n : ℕ}
    (z : K.cycles n) :
    homologyMap f n (K.homologyπ n z) = K'.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

theorem iCycles_cyclesMap {K K' : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ K') {n : ℕ}
    (z : K.cycles n) : K'.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

theorem homologyMap_res_trans {i j : ℤ} (h : i ≤ j) {n : ℕ} (α : L.homology n) :
    homologyMap (T.trans h) n (homologyMap (T.res j) n α) = homologyMap (T.res i) n α := by
  rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, T.res_trans]

/-- **Degeneration from extensions of classes.** Suppose that for all `i < j` and `n` every class of
`Hⁿ(L j)` has the same restriction to `L i` as a class of `Hⁿ(L)`. Then the spectral sequence
degenerates. -/
theorem degenerates_of_lifts (h : ∀ (i j : ℤ) (hij : i < j) (n : ℕ) (α : (T.obj j).homology n),
    ∃ β : L.homology n, homologyMap (T.res i) n β = homologyMap (T.trans hij.le) n α) :
    T.Degenerates := by
  intro r hr ⟨p, q⟩ b
  refine (T.columnDegenerates_iff p).2 ?_ r hr q b
  clear r hr q b
  intro r hr n x hx hdx
  obtain ⟨z, hz⟩ := exists_cycles (T.obj (p + r - 1)) ((T.res (p + r - 1)).f n x)
    (by rw [← T.res_d, hdx])
  obtain ⟨β, hβ⟩ := h p (p + r - 1) (by lia) n ((T.obj (p + r - 1)).homologyπ n z)
  obtain ⟨w, rfl⟩ := exists_cocycle L β
  rw [homologyMap_homologyπ, homologyMap_homologyπ] at hβ
  obtain ⟨u, hu⟩ := exists_d_of_homologyπ_eq _ hβ
  rw [iCycles_cyclesMap, iCycles_cyclesMap, hz, T.trans_res_apply] at hu
  obtain ⟨u, rfl⟩ := T.surjective p (n - 1) u
  refine ⟨x - (L.iCycles n w - L.d (n - 1) n u), ?_, ?_⟩
  · rw [map_sub, map_sub, hu, T.res_d]
    abel
  · have h₀ : L.d n (n + 1) (L.d (n - 1) n u) = 0 :=
      ConcreteCategory.congr_hom (L.d_comp_d _ _ _) u
    rw [sub_sub_cancel, map_sub, d_iCycles_apply, h₀, sub_zero, map_zero]

/-- **Extensions of classes from degeneration.** Suppose that `L (-1) = 0` and that the
differentials `d_r`, `r ≥ 2`, vanish on the column `0`. For every class `α` of `Hⁿ(L 1)` and every
`j ≥ 0` there is a class of `Hⁿ(L j)` with the same restriction to `L 0`. -/
theorem exists_lift_of_degenerates (hT : T.ColumnDegenerates 0) (h₀ : IsZero (T.obj (-1))) {n : ℕ}
    (α : (T.obj 1).homology n) (j : ℕ) : ∃ β : (T.obj j).homology n,
      homologyMap (T.trans (Int.natCast_nonneg j)) n β = homologyMap (T.trans zero_le_one) n α := by
  rw [columnDegenerates_iff] at hT
  obtain ⟨z, rfl⟩ := exists_cocycle _ α
  obtain ⟨x, hx⟩ := T.surjective 1 n ((T.obj 1).iCycles n z)
  have hz (y : L.X n) : (T.res (-1)).f n y = 0 := by
    rw [h₀.eq_of_tgt (T.res (-1)) 0]
    rfl
  -- elements with coboundary vanishing on `L k`
  have key : ∀ k : ℕ, ∃ y : L.X n, (T.res 0).f n (x - y) = 0 ∧
      (T.res (k + 1)).f (n + 1) (L.d n (n + 1) y) = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨x, by rw [sub_self, map_zero], ?_⟩
      change (T.res (0 + 1)).f (n + 1) _ = 0
      rw [zero_add, T.res_d, hx, d_iCycles_apply]
    | succ k ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨w, hw, hdw⟩ := hT (k + 2) (by lia) n y (hz y) (by
        have : (0 : ℤ) + (k + 2) - 1 = k + 1 := by lia
        rwa [this])
      refine ⟨y - w, ?_, ?_⟩
      · rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc, map_add, hw, hy, add_zero]
      · have : (0 : ℤ) + (k + 2) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; lia
        rwa [this] at hdw
  obtain ⟨y, hy, hdy⟩ := key j
  have hdy' : (T.res j).f (n + 1) (L.d n (n + 1) y) = 0 :=
    T.res_eq_zero_of_le (by lia) _ hdy
  obtain ⟨w, hw⟩ := exists_cycles (T.obj j) ((T.res j).f n y) (by rw [← T.res_d, hdy'])
  refine ⟨(T.obj j).homologyπ n w, ?_⟩
  rw [homologyMap_homologyπ, homologyMap_homologyπ]
  refine congrArg _ ((ModuleCat.mono_iff_injective ((T.obj 0).iCycles n)).1 inferInstance ?_)
  rw [iCycles_cyclesMap, iCycles_cyclesMap, hw, ← hx, T.trans_res_apply, T.trans_res_apply]
  rw [map_sub, sub_eq_zero] at hy
  exact hy.symm

end RestrictionTower

end TopComb
