module

public import TopComb.MomentAngleTor.TwistedAlgebra

/-!
# The finite quotient of the Koszul algebra

Let `P` be the exterior algebra on `u i` over the squarefree algebra on `v i`, with the Koszul
differential `d (u i) = v i`. An element of `P` is a function `x α ρ` of two finite sets, the
coefficient of `∏ u i ∏ v j` for `i ∈ α`, `j ∈ ρ`. For a family `F` of finite sets that is closed
under subsets, the functions that vanish on the disjoint pairs `(α, ρ)` with `ρ ∈ F` form a
differential ideal. The quotient by this ideal is the finite differential graded algebra `R*(K)`
with the relations `v i ^ 2 = 0`, `u i * v i = 0` and `∏ v i = 0` for the sets outside `F`.

## Main definitions and statements

* `TopComb.MomentAngleTor.KoszulModel`: the algebra `P`; `TopComb.MomentAngleTor.modelD`.
* `TopComb.MomentAngleTor.modelIdeal F`: the ideal.
* `TopComb.MomentAngleTor.strandDiff`, `TopComb.MomentAngleTor.modelD_strand`: the differential on
  the part for `α ∪ ρ = J`, the augmented cochain complex of the sets in `F` that lie in `J`.
* `TopComb.MomentAngleTor.exists_modelD_sub_mem`: the cohomology for the family of the subsets of
  one set `σ`.
-/

@[expose] public section

namespace TopComb.MomentAngleTor

open Finset

variable (ι : Type*) [LinearOrder ι] (R : Type*) [CommRing R]

/-- The exterior algebra on `u i` over the squarefree algebra on `v i`. -/
abbrev KoszulModel : Type _ := ExtAlgebra ι (SquarefreeAlgebra ι R)

variable {ι R}

omit [CommRing R] in
theorem KoszulModel.ext {x y : KoszulModel ι R} (h : ∀ α ρ, x α ρ = y α ρ) : x = y :=
  funext fun α => funext fun ρ => h α ρ

/-- The ideal of the functions that vanish on the disjoint pairs `(α, ρ)` with `ρ ∈ F`. -/
def modelIdeal (R : Type*) [CommRing R] (F : Set (Finset ι)) : Submodule R (KoszulModel ι R) where
  carrier := {x | ∀ α, ∀ ρ ∈ F, Disjoint α ρ → x α ρ = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' {x y} hx hy α ρ hρ h := by
    change x α ρ + y α ρ = 0
    rw [hx α ρ hρ h, hy α ρ hρ h, add_zero]
  smul_mem' r x hx α ρ hρ h := by
    change r • x α ρ = 0
    rw [hx α ρ hρ h, smul_zero]

theorem mem_modelIdeal {F : Set (Finset ι)} {x : KoszulModel ι R} :
    x ∈ modelIdeal R F ↔ ∀ α, ∀ ρ ∈ F, Disjoint α ρ → x α ρ = 0 := Iff.rfl

theorem modelIdeal_union (F G : Set (Finset ι)) :
    modelIdeal R (F ∪ G) = modelIdeal R F ⊓ modelIdeal R G := by
  ext x
  rw [Submodule.mem_inf]
  exact ⟨fun h => ⟨fun α ρ hρ => h α ρ (Or.inl hρ), fun α ρ hρ => h α ρ (Or.inr hρ)⟩,
    fun h α ρ hρ => hρ.elim (h.1 α ρ) (h.2 α ρ)⟩

theorem modelIdeal_inter (F G : Set (Finset ι)) :
    modelIdeal R (F ∩ G) ≤ modelIdeal R F ⊔ modelIdeal R G := by
  classical
  intro x hx
  let y : KoszulModel ι R := fun α ρ => if ρ ∈ F then 0 else x α ρ
  refine Submodule.mem_sup.mpr ⟨y, fun α ρ hρ _ => ite_eq_left hρ, x - y, fun α ρ hρ h => ?_,
    add_sub_cancel _ _⟩
  change x α ρ - y α ρ = 0
  by_cases hF : ρ ∈ F
  · rw [hx α ρ ⟨hF, hρ⟩ h, show y α ρ = 0 from ite_eq_left hF, sub_zero]
  · rw [show y α ρ = x α ρ from ite_eq_right hF, sub_self]

theorem zsmul_squarefree_apply (z : ℤ) (f : SquarefreeAlgebra ι R) (ρ : Finset ι) :
    (z • f) ρ = z * f ρ := zsmul_eq_mul _ _

/-- The values of a product. -/
theorem model_mul_apply (x y : KoszulModel ι R) (α ρ : Finset ι) : (x * y) α ρ =
    ∑ α' ∈ α.powerset, ∑ ρ' ∈ ρ.powerset,
      swapSign R α' (α \ α') * (x α' ρ' * y (α \ α') (ρ \ ρ')) := by
  have h (t : Finset (Finset ι)) (f : Finset ι → SquarefreeAlgebra ι R) :
      (∑ a ∈ t, f a) ρ = ∑ a ∈ t, f a ρ := TwistedAlgebra.sum_apply t f ρ
  rw [TwistedAlgebra.mul_apply, h]
  refine sum_congr rfl fun α' _ => ?_
  rw [zsmul_squarefree_apply, SquarefreeAlgebra.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun ρ' _ => ?_
  exact congrArg (· * _) (swapSign_cast R _ _)

/-- The ideal is a two-sided ideal. -/
theorem mul_mem_modelIdeal {F : Set (Finset ι)} (hF : IsLowerSet F) {x y : KoszulModel ι R}
    (h : x ∈ modelIdeal R F ∨ y ∈ modelIdeal R F) : x * y ∈ modelIdeal R F := by
  intro α ρ hρ hd
  rw [model_mul_apply]
  refine Finset.sum_eq_zero fun α' hα => Finset.sum_eq_zero fun ρ' hρ' => ?_
  have hα' := mem_powerset.mp hα
  have hρ'' := mem_powerset.mp hρ'
  rcases h with h | h
  · rw [h α' ρ' (hF hρ'' hρ) (hd.mono hα' hρ''), zero_mul, mul_zero]
  · rw [h _ _ (hF sdiff_subset hρ) (hd.mono sdiff_subset sdiff_subset), mul_zero, mul_zero]

variable [Fintype ι]

/-- The Koszul differential of the model. -/
def modelD : KoszulModel ι R →ₗ[R] KoszulModel ι R where
  toFun := koszulD (SquarefreeAlgebra.gen R)
  map_add' := map_add _
  map_smul' r x := by
    funext α
    change ∑ i ∈ αᶜ, low _ i α * (SquarefreeAlgebra.gen R i * r • x (insert i α)) =
      r • ∑ i ∈ αᶜ, low _ i α * (SquarefreeAlgebra.gen R i * x (insert i α))
    simp only [mul_smul_comm, Finset.smul_sum]

theorem modelD_def (x : KoszulModel ι R) : modelD x = koszulD (SquarefreeAlgebra.gen R) x := rfl

theorem modelD_modelD (x : KoszulModel ι R) : modelD (modelD x) = 0 := koszulD_koszulD _ x

theorem modelD_mul (x y : KoszulModel ι R) :
    modelD (x * y) = modelD x * y + extEps x * modelD y := koszulD_mul _ x y

theorem modelD_apply (x : KoszulModel ι R) {α ρ : Finset ι} (h : Disjoint α ρ) :
    modelD x α ρ = ∑ i ∈ ρ, low R i α * x (insert i α) (ρ.erase i) := by
  have h' (t : Finset ι) (f : ι → SquarefreeAlgebra ι R) :
      (∑ a ∈ t, f a) ρ = ∑ a ∈ t, f a ρ := TwistedAlgebra.sum_apply t f ρ
  rw [modelD_def, koszulD_apply, h']
  have hsub : ρ ⊆ αᶜ := fun i hi => mem_compl.mpr (Finset.disjoint_right.mp h hi)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun i hi => ?_
    rw [← low_cast, ← zsmul_eq_mul, zsmul_squarefree_apply, SquarefreeAlgebra.gen_mul_apply,
      ite_eq_left hi, low_cast]
  · intro i _ hi
    rw [← low_cast, ← zsmul_eq_mul, zsmul_squarefree_apply, SquarefreeAlgebra.gen_mul_apply,
      ite_eq_right hi, mul_zero]

theorem modelD_mem_modelIdeal {F : Set (Finset ι)} (hF : IsLowerSet F) {x : KoszulModel ι R}
    (h : x ∈ modelIdeal R F) : modelD x ∈ modelIdeal R F := by
  intro α ρ hρ hd
  rw [modelD_apply x hd]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h _ _ (hF (erase_subset i ρ) hρ), mul_zero]
  rw [disjoint_insert_left]
  exact ⟨notMem_erase i ρ, hd.mono_right (erase_subset i ρ)⟩

/-! ### Strands -/

omit [Fintype ι] in
variable (R) in
/-- The differential of the part for `J`: the coboundary of the augmented cochain complex, with the
signs that come from the exterior algebra. -/
def strandDiff (J : Finset ι) (c : Finset ι → R) (ρ : Finset ι) : R :=
  ∑ i ∈ ρ, low R i (J \ ρ) * c (ρ.erase i)

/-- The part of a function for the set `J`. -/
def strand (x : KoszulModel ι R) (J ρ : Finset ι) : R := x (J \ ρ) ρ

theorem modelD_strand (x : KoszulModel ι R) {J ρ : Finset ι} (h : ρ ⊆ J) :
    strand (modelD x) J ρ = strandDiff R J (strand x J) ρ := by
  rw [strand, modelD_apply x sdiff_disjoint, strandDiff]
  refine sum_congr rfl fun i hi => ?_
  have e : insert i (J \ ρ) = J \ ρ.erase i := by
    ext j
    simp only [mem_insert, mem_sdiff, mem_erase, not_and]
    by_cases hj : j = i
    · simp [hj, h hi]
    · simp [hj]
  rw [strand, e]

omit [Fintype ι] in
/-- The combinatorial differential of families and the differential of the strands are adjoint. -/
theorem sum_smul_famDiff {T : Type*} [AddCommGroup T] [Module R T] (J : Finset ι)
    (c : Finset ι → R) (E : Finset ι → T) : ∑ ρ ∈ J.powerset, c ρ • famDiff R J E ρ =
      ∑ ρ ∈ J.powerset, strandDiff R J c ρ • E ρ := by
  simp only [famDiff, strandDiff, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ρ, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨insert_subset h.2.1 h.1, mem_insert_self _ _⟩
  · rintro ⟨ρ, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨(erase_subset _ _).trans h.1, h.1 h.2, notMem_erase _ _⟩
  · rintro ⟨ρ, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp only [erase_insert h.2.2]
  · rintro ⟨ρ, i⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [insert_erase h.2]
  · rintro ⟨ρ, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    have e : J \ ρ = insert i (J \ insert i ρ) := by
      ext j
      simp only [mem_insert, mem_sdiff, not_or]
      by_cases hj : j = i
      · simp [hj, h.2.1, h.2.2]
      · simp [hj]
    dsimp only
    rw [erase_insert h.2.2, smul_smul, e, low_insert R i (by simp), ite_eq_right (lt_irrefl i),
      one_mul, mul_comm]

/-! ### The subsets of one set -/

open Classical in
/-- The contraction for a set `σ`: it replaces `v i` by `± u i` for the least element `i` of `σ`
that occurs. -/
noncomputable def modelContract (σ : Finset ι) (x : KoszulModel ι R) : KoszulModel ι R := fun α ρ =>
  if h : ((α ∪ ρ) ∩ σ).Nonempty then
    if ((α ∪ ρ) ∩ σ).min' h ∈ α then
      low R (((α ∪ ρ) ∩ σ).min' h) α * x (α.erase (((α ∪ ρ) ∩ σ).min' h))
        (insert (((α ∪ ρ) ∩ σ).min' h) ρ)
    else 0
  else 0

omit [Fintype ι] in
theorem modelContract_apply {σ α ρ J : Finset ι} (x : KoszulModel ι R) (hJ : α ∪ ρ = J)
    (h : (J ∩ σ).Nonempty) : modelContract σ x α ρ =
      if (J ∩ σ).min' h ∈ α then low R ((J ∩ σ).min' h) α * x (α.erase ((J ∩ σ).min' h))
        (insert ((J ∩ σ).min' h) ρ) else 0 := by
  subst hJ
  exact dite_eq_left h

/-- The contraction is a homotopy between the identity and zero on the parts for the sets that meet
`σ`. -/
theorem modelD_modelContract (σ : Finset ι) (x : KoszulModel ι R) {α ρ : Finset ι}
    (hd : Disjoint α ρ) (h : ((α ∪ ρ) ∩ σ).Nonempty) :
    modelD (modelContract σ x) α ρ + modelContract σ (modelD x) α ρ = x α ρ := by
  set i := ((α ∪ ρ) ∩ σ).min' h with hidef
  have hi : i ∈ α ∪ ρ := (mem_inter.mp (min'_mem _ h)).1
  have hd' := Finset.disjoint_left.mp hd
  rw [modelD_apply _ hd, modelContract_apply _ rfl h, ← hidef]
  have hJ {j : ι} (hj : j ∈ ρ) : insert j α ∪ ρ.erase j = α ∪ ρ := by
    rw [insert_union, ← union_insert, insert_erase hj]
  have hs : ∑ j ∈ ρ, low R j α * modelContract σ x (insert j α) (ρ.erase j) =
      ∑ j ∈ ρ, low R j α * if i ∈ insert j α then low R i (insert j α) *
        x ((insert j α).erase i) (insert i (ρ.erase j)) else 0 :=
    sum_congr rfl fun j hj => by rw [modelContract_apply x (hJ hj) h, ← hidef]
  rw [hs]
  rcases mem_union.mp hi with hiα | hiρ
  · -- the element `i` lies in `α`
    have hiρ := hd' hiα
    set S := α.erase i with hS
    have hiS : i ∉ S := notMem_erase i α
    have hα : α = insert i S := (insert_erase hiα).symm
    have hdS : Disjoint S (insert i ρ) :=
      disjoint_insert_right.mpr ⟨hiS, hd.mono_left (erase_subset i α)⟩
    rw [ite_eq_left hiα, modelD_apply _ hdS, sum_insert hiρ, erase_insert hiρ, ← hα,
      mul_add, Finset.mul_sum, add_comm (low R i α * _), ← add_assoc, ← sum_add_distrib,
      Finset.sum_eq_zero, zero_add]
    · have e : low R i α = low R i S := by
        rw [hα, low_insert R i hiS, ite_eq_right (lt_irrefl i), one_mul]
      rw [e, ← mul_assoc, low_mul_self, one_mul]
    · intro j hj
      have hji : j ≠ i := fun h => hiρ (h ▸ hj)
      have hjS : j ∉ S := fun h => hd' (mem_of_mem_erase h) hj
      have hjα : j ∉ α := fun h => hd' h hj
      rw [ite_eq_left (mem_insert_of_mem hiα), erase_insert_of_ne hji, ← hS,
        erase_insert_of_ne (fun h => hji h.symm)]
      have e₁ : low R i (insert j α) = low R i (insert j S) := by
        rw [low_insert R i hjα, low_insert R i hjS, hα, low_insert R i hiS,
          ite_eq_right (lt_irrefl i), one_mul]
      have e₂ : low R i α = low R i S := by
        rw [hα, low_insert R i hiS, ite_eq_right (lt_irrefl i), one_mul]
      have e₃ := low_mul_low R hji.symm hiS hjS
      rw [← hα] at e₃
      rw [e₁, e₂]
      linear_combination (low R j S * low R j α * x (insert j S) (insert i (ρ.erase j))) * e₃ -
        low R j α * low R i (insert j S) * x (insert j S) (insert i (ρ.erase j)) *
          low_mul_self R j S - low R i S * low R j S * x (insert j S) (insert i (ρ.erase j)) *
            low_mul_self R j α
  · -- the element `i` lies in `ρ`
    have hiα : i ∉ α := fun h => hd' h hiρ
    rw [ite_eq_right hiα, add_zero, sum_eq_single i]
    · rw [ite_eq_left (mem_insert_self i α), erase_insert hiα, insert_erase hiρ,
        low_insert R i hiα, ite_eq_right (lt_irrefl i), one_mul, ← mul_assoc, low_mul_self, one_mul]
    · intro j _ hj
      rw [ite_eq_right, mul_zero]
      simp [hj.symm, hiα]
    · exact fun h => absurd hiρ h

/-- The projection to the coefficients of the products of the `u i` for `i ∉ σ`. -/
def modelPart (σ : Finset ι) (x : KoszulModel ι R) : KoszulModel ι R := fun α ρ =>
  if Disjoint α σ ∧ ρ = ∅ then x α ∅ else 0

/-- **The cohomology for the subsets of `σ`**: modulo the ideal each cocycle is cohomologous to a
combination of the products of the `u i` for `i ∉ σ`. -/
theorem exists_modelD_sub_mem (σ : Finset ι) {x : KoszulModel ι R}
    (hx : modelD x ∈ modelIdeal R {ρ | ρ ⊆ σ}) :
    ∃ y, x - modelPart σ x - modelD y ∈ modelIdeal R {ρ | ρ ⊆ σ} := by
  refine ⟨modelContract σ x, fun α ρ hρ hd => ?_⟩
  change x α ρ - modelPart σ x α ρ - modelD (modelContract σ x) α ρ = 0
  have hρ' : ρ ⊆ σ := hρ
  by_cases h : ((α ∪ ρ) ∩ σ).Nonempty
  · have h₁ := modelD_modelContract σ x hd h
    have h₂ : modelContract σ (modelD x) α ρ = 0 := by
      rw [modelContract_apply _ rfl h]
      split_ifs with hi
      · have hiσ := (mem_inter.mp (min'_mem _ h)).2
        rw [hx _ _ (show insert _ ρ ⊆ σ from insert_subset hiσ hρ'), mul_zero]
        exact disjoint_insert_right.mpr ⟨notMem_erase _ _, hd.mono_left (erase_subset _ _)⟩
      · rfl
    have h₃ : modelPart σ x α ρ = 0 := by
      refine ite_eq_right fun h' => ?_
      rw [h'.2, union_empty] at h
      exact h.ne_empty (disjoint_iff_inter_eq_empty.mp h'.1)
    rw [h₂, add_zero] at h₁
    rw [h₁, h₃, sub_zero, sub_self]
  · rw [not_nonempty_iff_eq_empty, union_inter_distrib_right, union_eq_empty] at h
    have hρ₀ : ρ = ∅ := by rw [← inter_eq_left.mpr hρ']; exact h.2
    subst hρ₀
    have h₃ : modelPart σ x α ∅ = x α ∅ :=
      ite_eq_left ⟨disjoint_iff_inter_eq_empty.mpr h.1, rfl⟩
    rw [modelD_apply _ hd, sum_empty, h₃, sub_self, sub_zero]

end TopComb.MomentAngleTor
