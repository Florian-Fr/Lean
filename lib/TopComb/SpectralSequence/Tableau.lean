module

public import TopComb.SpectralSequence.Filtered

/-!
# The tableaux of a filtered cochain complex by elements

Let `F` be a decreasing filtration of a cochain complex `K` of modules
(`TopComb.CochainFiltration`). For `r, p, n ∈ ℤ` the definitions

* `Z_r^p Kⁿ = {x ∈ F^p Kⁿ | d x ∈ F^{p+r}}` (`TopComb.CochainFiltration.Z`),
* `B_r^p Kⁿ = {x ∈ F^p Kⁿ | x = d w for some w ∈ F^{p-r}}` (`TopComb.CochainFiltration.B`),
* `E_r^p Kⁿ = Z_r^p / (Z_{r-1}^{p+1} + B_{r-1}^p)` (`TopComb.CochainFiltration.Entry`)

describe the entries `E_r^{p,q}`, `n = p + q`, of the spectral sequence by elements; the
differential of `K` induces `d_r : E_r^p Kⁿ → E_r^{p+r} K^{n+1}`
(`TopComb.CochainFiltration.entryD`). The comparison with the spectral sequence is in
`TopComb.SpectralSequence.Pages`. The index `n` here is the total degree. For `r = -1` the formulas
give `Z_{-1}^p = F^p` and `B_{-1}^p = d F^{p+1}`, so that no separate convention is needed.

The graded pieces `F^p Kⁿ / F^{p+1} Kⁿ` (`TopComb.CochainFiltration.Gr`) with the differential
`d₀` induced by `d` are the page `E₀` (`TopComb.CochainFiltration.zeroPage`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

namespace CochainFiltration

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

/-! ### Cocycles and coboundaries of the step `r` -/

/-- The submodule `Z_r^p Kⁿ` of the elements of `F^p Kⁿ` with coboundary in `F^{p+r}`. -/
def Z (r p n : ℤ) : Submodule R (K.X n) :=
  F.sub p n ⊓ (F.sub (p + r) (n + 1)).comap (K.d n (n + 1)).hom

/-- The submodule `B_r^p Kⁿ` of the elements of `F^p Kⁿ` that are coboundaries of elements of
`F^{p-r}`. -/
def B (r p n : ℤ) : Submodule R (K.X n) :=
  F.sub p n ⊓ (F.sub (p - r) (n - 1)).map (K.d (n - 1) n).hom

/-- The submodule `Z_∞^p Kⁿ` of the cocycles in `F^p Kⁿ`. -/
def ZInf (p n : ℤ) : Submodule R (K.X n) := F.sub p n ⊓ LinearMap.ker (K.d n (n + 1)).hom

/-- The submodule `B_∞^p Kⁿ` of the coboundaries in `F^p Kⁿ`. -/
def BInf (p n : ℤ) : Submodule R (K.X n) := F.sub p n ⊓ LinearMap.range (K.d (n - 1) n).hom

variable {F} {r p n : ℤ} {x : K.X n}

theorem mem_Z : x ∈ F.Z r p n ↔ x ∈ F.sub p n ∧ K.d n (n + 1) x ∈ F.sub (p + r) (n + 1) := Iff.rfl

theorem mem_B : x ∈ F.B r p n ↔
    x ∈ F.sub p n ∧ ∃ w ∈ F.sub (p - r) (n - 1), K.d (n - 1) n w = x := Iff.rfl

theorem mem_ZInf : x ∈ F.ZInf p n ↔ x ∈ F.sub p n ∧ K.d n (n + 1) x = 0 := Iff.rfl

theorem mem_BInf : x ∈ F.BInf p n ↔ x ∈ F.sub p n ∧ ∃ w, K.d (n - 1) n w = x := Iff.rfl

variable (F) in
theorem Z_le_sub (r p n : ℤ) : F.Z r p n ≤ F.sub p n := inf_le_left

variable (F) in
theorem Z_anti {s : ℤ} (h : r ≤ s) (p n : ℤ) : F.Z s p n ≤ F.Z r p n := fun _ hx ↦
  ⟨hx.1, F.anti (by lia) _ hx.2⟩

variable (F) in
theorem B_mono {s : ℤ} (h : r ≤ s) (p n : ℤ) : F.B r p n ≤ F.B s p n := fun _ ⟨hx, w, hw, e⟩ ↦
  ⟨hx, w, F.anti (by lia) _ hw, e⟩

variable (F) in
theorem B_le_BInf (r p n : ℤ) : F.B r p n ≤ F.BInf p n := fun _ ⟨hx, w, _, e⟩ ↦ ⟨hx, w, e⟩

variable (F) in
theorem BInf_le_ZInf (p n : ℤ) : F.BInf p n ≤ F.ZInf p n := by
  rintro _ ⟨hx, w, rfl⟩
  exact ⟨hx, d_comp_d_apply K _ _ _ w⟩

variable (F) in
theorem ZInf_le_Z (r p n : ℤ) : F.ZInf p n ≤ F.Z r p n := fun x ⟨hx, h⟩ ↦ ⟨hx, by
  have h' : K.d n (n + 1) x = 0 := h
  change K.d n (n + 1) x ∈ F.sub _ _
  rw [h']
  exact zero_mem _⟩

variable (F) in
theorem Z_of_nonpos (h : r ≤ 0) (p n : ℤ) : F.Z r p n = F.sub p n :=
  le_antisymm inf_le_left fun _ hx ↦ ⟨hx, F.anti (by lia) _ (F.d_mem p n _ hx)⟩

variable (F) in
theorem B_of_nonpos (h : r ≤ 0) (p n : ℤ) :
    F.B r p n = (F.sub (p - r) (n - 1)).map (K.d (n - 1) n).hom := by
  refine le_antisymm inf_le_right ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨F.d_mem p _ _ (F.anti (by lia) _ hw), w, hw, rfl⟩

/-- `d (Z_r^p) ⊆ Z_r^{p+r}`. -/
theorem d_mem_Z (hx : x ∈ F.Z r p n) : K.d n (n + 1) x ∈ F.Z r (p + r) (n + 1) :=
  ⟨hx.2, by
    change K.d (n + 1) (n + 1 + 1) (K.d n (n + 1) x) ∈ F.sub (p + r + r) _
    rw [d_comp_d_apply]
    exact zero_mem _⟩

variable (F) in
/-- The submodule `Z_{r-1}^{p+1} + B_{r-1}^p` of `Z_r^p`. -/
def W (r p n : ℤ) : Submodule R (K.X n) := F.Z (r - 1) (p + 1) n ⊔ F.B (r - 1) p n

variable (F) in
theorem W_le_Z (r p n : ℤ) : F.W r p n ≤ F.Z r p n :=
  sup_le (fun _ hx ↦ ⟨F.anti (by lia) _ hx.1, F.anti (by lia) _ hx.2⟩)
    (((F.B_le_BInf _ p n).trans (F.BInf_le_ZInf p n)).trans (F.ZInf_le_Z r p n))

/-- An element `x` of `Z_r^p` lies in `Z_{r-1}^{p+1} + B_{r-1}^p` if and only if
`x - d w ∈ F^{p+1}` for some `w ∈ F^{p-r+1}`. -/
theorem mem_W_iff (hx : x ∈ F.Z r p n) : x ∈ F.W r p n ↔
    ∃ w ∈ F.sub (p - r + 1) (n - 1), x - K.d (n - 1) n w ∈ F.sub (p + 1) n := by
  have e₁ : p - (r - 1) = p - r + 1 := by lia
  have e₂ : p + 1 + (r - 1) = p + r := by lia
  constructor
  · intro h
    obtain ⟨y, hy, _, ⟨-, w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨w, e₁ ▸ hw, by rw [show K.d (n - 1) n w = (K.d (n - 1) n).hom w from rfl,
      add_sub_cancel_right]; exact hy.1⟩
  · rintro ⟨w, hw, h⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨h, ?_⟩, _, ⟨?_, w, e₁ ▸ hw, rfl⟩, sub_add_cancel x _⟩
    · change K.d n (n + 1) (x - K.d (n - 1) n w) ∈ F.sub (p + 1 + (r - 1)) _
      rw [map_sub, d_comp_d_apply, sub_zero, e₂]
      exact hx.2
    · have := sub_mem hx.1 (F.anti (show p ≤ p + 1 by lia) n h)
      rwa [sub_sub_cancel] at this

/-- `d (Z_{r-1}^{p+1} + B_{r-1}^p) ⊆ Z_{r-1}^{p+r+1} + B_{r-1}^{p+r}`. -/
theorem d_mem_W (hx : x ∈ F.W r p n) : K.d n (n + 1) x ∈ F.W r (p + r) (n + 1) := by
  have hx' := F.W_le_Z r p n hx
  obtain ⟨w, hw, h⟩ := (mem_W_iff hx').1 hx
  refine Submodule.mem_sup_right ⟨hx'.2, ?_⟩
  have key : ∀ m (hm : m = n), ∃ y ∈ F.sub (p + r - (r - 1)) m, K.d m (n + 1) y =
      K.d n (n + 1) x := by
    rintro _ rfl
    refine ⟨_, F.anti (by lia) _ h, ?_⟩
    rw [map_sub, d_comp_d_apply, sub_zero]
  exact key _ (by lia)

/-! ### The entries and the differentials -/

variable (F)

/-- The entry `E_r^{p,q} = Z_r^{p,q} / (Z_{r-1}^{p+1,q-1} + B_{r-1}^{p,q})`, in terms of the total
degree `n = p + q`. -/
abbrev Entry (r p n : ℤ) : Type v := F.Z r p n ⧸ (F.W r p n).submoduleOf (F.Z r p n)

/-- The entry `E_∞^{p,q} = Z_∞^{p,q} / (Z_∞^{p+1,q-1} + B_∞^{p,q})`, in terms of the total degree
`n = p + q`. -/
abbrev EntryInf (p n : ℤ) : Type v :=
  F.ZInf p n ⧸ (F.ZInf (p + 1) n ⊔ F.BInf p n).submoduleOf (F.ZInf p n)

/-- The differential of `K` as a map `Z_r^p Kⁿ → Z_r^{p+r} K^{n+1}`. -/
def zD (r p n : ℤ) : F.Z r p n →ₗ[R] F.Z r (p + r) (n + 1) :=
  (K.d n (n + 1)).hom.restrict fun _ hx ↦ d_mem_Z hx

/-- **The differential** `d_r : E_r^{p,q} → E_r^{p+r,q-r+1}` induced by the differential of `K`. -/
def entryD (r p n : ℤ) : F.Entry r p n →ₗ[R] F.Entry r (p + r) (n + 1) :=
  Submodule.mapQ _ _ (F.zD r p n) fun _ hx ↦ d_mem_W hx

theorem entryD_mk (r p n : ℤ) (x : F.Z r p n) : F.entryD r p n (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk ⟨K.d n (n + 1) x.1, d_mem_Z x.2⟩ := rfl

theorem entryD_entryD (r p n : ℤ) (ξ : F.Entry r p n) :
    F.entryD r (p + r) (n + 1) (F.entryD r p n ξ) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [entryD_mk, entryD_mk, Submodule.Quotient.mk_eq_zero]
  change K.d (n + 1) (n + 1 + 1) (K.d n (n + 1) x.1) ∈ F.W r (p + r + r) _
  rw [d_comp_d_apply]
  exact zero_mem _

/-! ### The graded pieces and the page `E₀` -/

/-- The graded piece `F^p Kⁿ / F^{p+1} Kⁿ`. -/
abbrev Gr (p n : ℤ) : Type v := F.sub p n ⧸ (F.sub (p + 1) n).submoduleOf (F.sub p n)

variable {F} in
theorem gr_mk_eq_zero_iff {p n : ℤ} (x : F.sub p n) :
    (Submodule.Quotient.mk x : F.Gr p n) = 0 ↔ x.1 ∈ F.sub (p + 1) n :=
  Submodule.Quotient.mk_eq_zero _

/-- The map `F^p Kⁿ / F^{p+1} Kⁿ → F^{p'} Kᵐ / F^{p'+1} Kᵐ`, `p' ≤ p`, induced by the
differential of `K`. It is zero for `p' < p`. -/
def grD {p p' : ℤ} (h : p' ≤ p) (n m : ℤ) : F.Gr p n →ₗ[R] F.Gr p' m :=
  Submodule.mapQ _ _ ((K.d n m).hom.restrict fun _ hx ↦ F.anti h m (F.d_mem p n m hx))
    fun _ hx ↦ F.anti (by lia) m (F.d_mem (p + 1) n m hx)

theorem grD_mk {p p' : ℤ} (h : p' ≤ p) (n m : ℤ) (x : F.sub p n) :
    F.grD h n m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨K.d n m x.1, F.anti h m (F.d_mem p n m x.2)⟩ := rfl

/-- The graded piece `F^p / F^{p+1}` as a cochain complex. -/
@[simps]
def grComplex (p : ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F.Gr p n)
  d n m := ModuleCat.ofHom (F.grD le_rfl n m)
  shape n m h := ModuleCat.hom_ext (LinearMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    refine (gr_mk_eq_zero_iff _).2 ?_
    change K.d n m x.1 ∈ _
    rw [K.shape n m h]
    exact zero_mem _)
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    refine (gr_mk_eq_zero_iff _).2 ?_
    change K.d j k (K.d i j x.1) ∈ _
    rw [d_comp_d_apply]
    exact zero_mem _)

/-- The projection `F^p → F^p / F^{p+1}`. -/
@[simps]
def grπ (p : ℤ) : F.piece p ⟶ F.grComplex p where
  f _ := ModuleCat.ofHom (Submodule.mkQ _)
  comm' _ _ _ := rfl

/-- **The page `E₀`**: the graded pieces `E₀^{p,q} = F^p K^{p+q} / F^{p+1} K^{p+q}` with the
differential `d₀ : E₀^{p,q} → E₀^{p,q+1}` induced by the differential of `K`. -/
@[simps]
def zeroPage : HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (⟨0, 1 - 0⟩ : ℤ × ℤ)) where
  X i := ModuleCat.of R (F.Gr i.1 (i.1 + i.2))
  d i j := if h : j.1 ≤ i.1 then ModuleCat.ofHom (F.grD h (i.1 + i.2) (j.1 + j.2)) else 0
  shape i j h := by
    split_ifs with h'
    · refine ModuleCat.hom_ext (LinearMap.ext fun ξ ↦ ?_)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      refine (gr_mk_eq_zero_iff _).2 ?_
      change K.d _ _ x.1 ∈ _
      rcases h'.eq_or_lt with e | e
      · rw [K.shape]
        · exact zero_mem _
        · intro h₁
          refine h (Prod.ext ?_ ?_)
          · change i.1 + 0 = j.1
            lia
          · change i.2 + (1 - 0) = j.2
            have : i.1 + i.2 + 1 = j.1 + j.2 := h₁
            lia
      · exact F.anti (by lia) _ (F.d_mem i.1 _ _ x.2)
    · rfl
  d_comp_d' i j k _ _ := by
    split_ifs with h₁ h₂
    · refine ModuleCat.hom_ext (LinearMap.ext fun ξ ↦ ?_)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      refine (gr_mk_eq_zero_iff _).2 ?_
      change K.d _ _ (K.d _ _ x.1) ∈ _
      rw [d_comp_d_apply]
      exact zero_mem _
    all_goals simp

theorem zeroPage_d_mk {p q p' q' : ℤ} (h : p' ≤ p) (x : F.sub p (p + q)) :
    F.zeroPage.d (p, q) (p', q') (Submodule.Quotient.mk x : F.Gr p (p + q)) =
      (Submodule.Quotient.mk ⟨K.d (p + q) (p' + q') x.1, F.anti h _ (F.d_mem p _ _ x.2)⟩ :
        F.Gr p' (p' + q')) := by
  have e : F.zeroPage.d (p, q) (p', q') = ModuleCat.ofHom (F.grD h (p + q) (p' + q')) :=
    dite_eq_left h
  rw [e]
  rfl

end CochainFiltration

end TopComb
