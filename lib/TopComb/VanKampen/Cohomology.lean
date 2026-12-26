module

public import TopComb.PL.Coboundary
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-!
# Equivariant cohomology of deleted products with twisted coefficients

Let `Π = Π_r^{d₁,…,d_r}(K)` be the deleted product of a complex `K` (cells: the `r`-tuples of
pairwise disjoint faces whose dimensions fit `(d₁, …, d_r)`, `IsPiCell`), with the action of `𝔖_r`
that permutes the factors, and let `A` be an abelian group on which `π` acts by `(sign π)^d`.
`PL/Cochain.lean` and `PL/Coboundary.lean` treat the equivariant cellular cochains of `Π` for
`A = ℤ` as functions on cells. This file defines the cohomology groups for every `A`:

* `equivariantCochains K dd d m A`: the group `C^m_{𝔖_r}(Π; A)` of functions `c` on the cells that
  vanish off the `m`-cells and satisfy `c (π • μ) = twist d π μ • c μ`, where the sign
  `twist d π μ` is `(sign π)^d` times the orientation sign of `π` on the cell `μ`;
* `coboundaryMap K dd A`: the coboundary `δ`, with `δ ∘ δ = 0` (`coboundaryMap_coboundaryMap`);
  for `A = ℤ` it is `cobdry` (`coboundaryMap_int`);
* `cocycles`, `coboundaries`, and `EquivariantCohomology K dd d m A`, the group
  `H^m_{𝔖_r}(Π; A)`. The action on the cells is free, so this is the cohomology of the quotient
  `Π/𝔖_r` with the coefficients twisted by `sign^d`;
* `EquivariantCohomology.mk`, and `EquivariantCohomology.mk_eq_zero_iff`; for `A = ℤ` the class of
  a cocycle vanishes exactly when it satisfies `IsEqCoboundary`
  (`EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary`);
* `EquivariantCohomology.map φ` for a homomorphism `φ : A → B` of coefficients, and
  `EquivariantCohomology.restrict h` for a subcomplex, with their compatibility.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {r N : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-! ### Cochains and the coboundary -/

/-- The group `C^m_{𝔖_r}(Π_r^{d₁,…,d_r}(K); A)` of equivariant `m`-cochains with coefficients in
`A`, on which `π` acts by `(sign π)^d`: functions on tuples of vertex sets that vanish off the
`m`-cells, with `c (π • μ) = twist d π μ • c μ`. -/
def equivariantCochains (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) (A : Type*) [AddCommGroup A] :
    AddSubgroup ((Fin r → Finset (Fin (N + 1))) → A) where
  carrier := {c | (∀ μ, ¬ IsCell K dd m μ → c μ = 0) ∧
    ∀ π μ, c (tupAct π μ) = twist d π μ • c μ}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun μ hμ => by simp [ha.1 μ hμ, hb.1 μ hμ], fun π μ => by simp [ha.2 π μ, hb.2 π μ]⟩
  neg_mem' := fun {a} ha => ⟨fun μ hμ => by simp [ha.1 μ hμ], fun π μ => by simp [ha.2 π μ]⟩

theorem mem_equivariantCochains_iff {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ}
    {c : (Fin r → Finset (Fin (N + 1))) → A} :
    c ∈ equivariantCochains K dd d m A ↔ (∀ μ, ¬ IsCell K dd m μ → c μ = 0) ∧
      ∀ π μ, c (tupAct π μ) = twist d π μ • c μ :=
  Iff.rfl

/-- For integer coefficients the equivariant cochains are those of `PL/Cochain.lean`. -/
theorem mem_equivariantCochains_int_iff {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ}
    {c : Cochain r N} :
    c ∈ equivariantCochains K dd d m ℤ ↔ IsCochain K dd m c ∧ IsEquivariant d c := by
  simp only [mem_equivariantCochains_iff, IsCochain, IsEquivariant, smul_eq_mul]

open scoped Classical in
/-- The coboundary `(δ c)(ν) = c(∂ν)` for coefficients in `A`; for `A = ℤ` it is `cobdry`
(`coboundaryMap_int`). -/
def coboundaryMap (K : Cx N) (dd : Fin r → ℕ) (A : Type*) [AddCommGroup A] :
    ((Fin r → Finset (Fin (N + 1))) → A) →+ ((Fin r → Finset (Fin (N + 1))) → A) where
  toFun c ν := if IsPiCell K dd ν then
    ∑ i, ∑ v ∈ ν i, if 2 ≤ #(ν i) then incid ν i v • c (delFacet ν i v) else 0
    else 0
  map_zero' := by
    funext ν
    simp
  map_add' c c' := by
    funext ν
    simp only [Pi.add_apply, smul_add]
    split_ifs
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    · simp

open scoped Classical in
theorem coboundaryMap_apply (K : Cx N) (dd : Fin r → ℕ) (c : (Fin r → Finset (Fin (N + 1))) → A)
    (ν : Fin r → Finset (Fin (N + 1))) :
    coboundaryMap K dd A c ν = if IsPiCell K dd ν then
      ∑ i, ∑ v ∈ ν i, if 2 ≤ #(ν i) then incid ν i v • c (delFacet ν i v) else 0 else 0 :=
  rfl

theorem coboundaryMap_int (K : Cx N) (dd : Fin r → ℕ) (c : Cochain r N) :
    coboundaryMap K dd ℤ c = cobdry K dd c := by
  funext ν
  simp only [coboundaryMap_apply, cobdry, smul_eq_mul]

/-- The matrix of the coboundary: `δ c = ∑_μ (δ e_μ) • c μ` for the integral cochains `e_μ`. -/
theorem coboundaryMap_eq_sum (K : Cx N) (dd : Fin r → ℕ)
    (c : (Fin r → Finset (Fin (N + 1))) → A) (ν : Fin r → Finset (Fin (N + 1))) :
    coboundaryMap K dd A c ν = ∑ μ, cobdry K dd (Pi.single μ (1 : ℤ)) ν • c μ := by
  classical
  by_cases hν : IsPiCell K dd ν
  · simp only [coboundaryMap_apply, cobdry, hν, ↓reduceIte, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h2
    · rw [sum_eq_single (delFacet ν i v)]
      · simp
      · intro μ _ hμ
        rw [Pi.single_eq_of_ne (Ne.symm hμ), mul_zero, zero_smul]
      · simp
    · simp
  · simp [coboundaryMap_apply, cobdry, hν]

/-- `δ ∘ δ = 0`. -/
theorem coboundaryMap_coboundaryMap (K : Cx N) (dd : Fin r → ℕ)
    (c : (Fin r → Finset (Fin (N + 1))) → A) :
    coboundaryMap K dd A (coboundaryMap K dd A c) = 0 := by
  classical
  funext ν
  rw [coboundaryMap_eq_sum]
  simp only [coboundaryMap_eq_sum K dd c, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun l _ => ?_
  rw [← sum_smul]
  have h := congrFun (cobdry_cobdry K dd (Pi.single l (1 : ℤ))) ν
  rw [← coboundaryMap_int, coboundaryMap_eq_sum] at h
  simp only [smul_eq_mul, Pi.zero_apply] at h
  rw [h, zero_smul]

/-- `δ` preserves equivariance and raises the degree by one. -/
theorem coboundaryMap_mem {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ}
    {c : (Fin r → Finset (Fin (N + 1))) → A} (hc : c ∈ equivariantCochains K dd d m A) :
    coboundaryMap K dd A c ∈ equivariantCochains K dd d (m + 1) A := by
  classical
  refine ⟨fun ν hν => ?_, fun π ν => ?_⟩
  · rw [coboundaryMap_apply]
    split_ifs with hcell
    · refine sum_eq_zero fun i _ => sum_eq_zero fun v hv => ?_
      split_ifs with h2
      · rw [hc.1 _ fun h => hν ⟨hcell, ?_⟩, smul_zero]
        rw [← prodDim_delFacet hv h2, h.2]
      · rfl
    · rfl
  · by_cases hν : IsPiCell K dd ν
    · have hν' : IsPiCell K dd (tupAct π ν) := (isPiCell_tupAct_iff π).2 hν
      simp only [coboundaryMap_apply, hν, hν', ↓reduceIte, smul_sum]
      refine (Equiv.sum_comp π _).symm.trans (sum_congr rfl fun j _ => ?_)
      simp only [tupAct_apply, Equiv.symm_apply_apply]
      refine sum_congr rfl fun v hv => ?_
      split_ifs with h2
      · rw [delFacet_tupAct, hc.2 π, smul_smul, smul_smul]
        congr 1
        rw [twist, twist]
        linear_combination (((Equiv.Perm.sign π : ℤˣ) : ℤ) ^ d) *
          incid_tupAct_mul_blockSign π hv h2
      · simp
    · have hν' : ¬ IsPiCell K dd (tupAct π ν) := fun h' => hν ((isPiCell_tupAct_iff π).1 h')
      simp [coboundaryMap_apply, hν, hν']

/-! ### Cohomology -/

/-- The equivariant `m`-cocycles. -/
def cocycles (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) (A : Type*) [AddCommGroup A] :
    AddSubgroup ((Fin r → Finset (Fin (N + 1))) → A) :=
  equivariantCochains K dd d m A ⊓ (coboundaryMap K dd A).ker

/-- The coboundaries of equivariant `(m - 1)`-cochains (`0` for `m = 0`). -/
def coboundaries (K : Cx N) (dd : Fin r → ℕ) (d : ℕ) (m : ℕ) (A : Type*) [AddCommGroup A] :
    AddSubgroup ((Fin r → Finset (Fin (N + 1))) → A) :=
  match m with
  | 0 => ⊥
  | m + 1 => (equivariantCochains K dd d m A).map (coboundaryMap K dd A)

theorem mem_cocycles_iff {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ}
    {c : (Fin r → Finset (Fin (N + 1))) → A} :
    c ∈ cocycles K dd d m A ↔
      c ∈ equivariantCochains K dd d m A ∧ coboundaryMap K dd A c = 0 :=
  Iff.rfl

theorem mem_coboundaries_iff {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ} (hm : 1 ≤ m)
    {c : (Fin r → Finset (Fin (N + 1))) → A} :
    c ∈ coboundaries K dd d m A ↔
      ∃ b ∈ equivariantCochains K dd d (m - 1) A, coboundaryMap K dd A b = c := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact Iff.rfl

theorem coboundaries_le_cocycles (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) :
    coboundaries K dd d m A ≤ cocycles K dd d m A := by
  cases m with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨coboundaryMap_mem hb, coboundaryMap_coboundaryMap K dd b⟩

/-- The equivariant cohomology group `H^m_{𝔖_r}(Π_r^{d₁,…,d_r}(K); A)`, where `π ∈ 𝔖_r` acts on the
coefficients `A` by `(sign π)^d`; equivalently, the cohomology of the quotient
`Π_r^{d₁,…,d_r}(K)/𝔖_r` with coefficients in `A` twisted by `sign^d`. -/
def EquivariantCohomology (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) (A : Type*) [AddCommGroup A] :
    Type _ :=
  cocycles K dd d m A ⧸ (coboundaries K dd d m A).addSubgroupOf (cocycles K dd d m A)

namespace EquivariantCohomology

variable {K : Cx N} {dd : Fin r → ℕ} {d m : ℕ}

instance : AddCommGroup (EquivariantCohomology K dd d m A) :=
  inferInstanceAs (AddCommGroup (cocycles K dd d m A ⧸ _))

/-- The class of a cocycle. -/
def mk : cocycles K dd d m A →+ EquivariantCohomology K dd d m A :=
  QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (mk (K := K) (dd := dd) (d := d) (m := m) (A := A)) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero_iff {c : cocycles K dd d m A} :
    mk c = 0 ↔ c.1 ∈ coboundaries K dd d m A :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

theorem mk_eq_mk_iff {c c' : cocycles K dd d m A} :
    mk c = mk c' ↔ c.1 - c'.1 ∈ coboundaries K dd d m A := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  rfl

/-- For integer coefficients the class of a cocycle of positive degree vanishes exactly when it is
an equivariant coboundary in the sense of `IsEqCoboundary`. -/
theorem mk_eq_zero_iff_isEqCoboundary (hm : 1 ≤ m) {c : cocycles K dd d m ℤ} :
    mk c = 0 ↔ IsEqCoboundary K dd d (m - 1) c.1 := by
  rw [mk_eq_zero_iff, mem_coboundaries_iff hm]
  simp only [mem_equivariantCochains_int_iff, coboundaryMap_int, IsEqCoboundary, and_assoc,
    eq_comm]

/-! ### Change of coefficients -/

theorem comp_mem_equivariantCochains (φ : A →+ B) {c : (Fin r → Finset (Fin (N + 1))) → A}
    (hc : c ∈ equivariantCochains K dd d m A) :
    (fun μ => φ (c μ)) ∈ equivariantCochains K dd d m B :=
  ⟨fun μ hμ => by simp [hc.1 μ hμ], fun π μ => by simp [hc.2 π μ]⟩

theorem coboundaryMap_comp (φ : A →+ B) (c : (Fin r → Finset (Fin (N + 1))) → A) :
    coboundaryMap K dd B (fun μ => φ (c μ)) = fun μ => φ (coboundaryMap K dd A c μ) := by
  funext ν
  rw [coboundaryMap_eq_sum, coboundaryMap_eq_sum, map_sum]
  simp

/-- The map on cocycles induced by a homomorphism of the coefficients. -/
def mapCocycles (φ : A →+ B) : cocycles K dd d m A →+ cocycles K dd d m B where
  toFun c := ⟨fun μ => φ (c.1 μ), comp_mem_equivariantCochains φ c.2.1, by
    have h : coboundaryMap K dd A c.1 = 0 := c.2.2
    change coboundaryMap K dd B _ = 0
    rw [coboundaryMap_comp, h]
    funext μ
    simp⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)

/-- The map in cohomology induced by a homomorphism of the coefficients. -/
def map (φ : A →+ B) : EquivariantCohomology K dd d m A →+ EquivariantCohomology K dd d m B :=
  QuotientAddGroup.map _ _ (mapCocycles φ) <| by
    intro c hc
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    cases m with
    | zero =>
      have h0 : c.1 = 0 := hc
      change (fun μ => φ (c.1 μ)) = 0
      rw [h0]
      funext μ
      simp
    | succ m =>
      obtain ⟨b, hb, hbc⟩ := hc
      exact ⟨fun μ => φ (b μ), comp_mem_equivariantCochains φ hb, by
        rw [coboundaryMap_comp, hbc]
        rfl⟩

@[simp]
theorem map_mk (φ : A →+ B) (c : cocycles K dd d m A) : map φ (mk c) = mk (mapCocycles φ c) :=
  rfl

end EquivariantCohomology

/-! ### Restriction to subcomplexes -/

section Restrict

variable {K K' : Cx N} {dd dd' : Fin r → ℕ} {d m : ℕ}

open scoped Classical in
/-- The restriction of a cochain to the cells of `Π_r^{dd'}(K')`. -/
def restrictCochain (K' : Cx N) (dd' : Fin r → ℕ) (A : Type*) [AddCommGroup A] :
    ((Fin r → Finset (Fin (N + 1))) → A) →+ ((Fin r → Finset (Fin (N + 1))) → A) where
  toFun c μ := if IsPiCell K' dd' μ then c μ else 0
  map_zero' := by
    funext μ
    simp
  map_add' c c' := by
    funext μ
    simp only [Pi.add_apply]
    split_ifs <;> simp

theorem restrictCochain_of_cell {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsPiCell K' dd' μ)
    (c : (Fin r → Finset (Fin (N + 1))) → A) : restrictCochain K' dd' A c μ = c μ := by
  simp [restrictCochain, hμ]

theorem restrictCochain_of_not_cell {μ : Fin r → Finset (Fin (N + 1))} (hμ : ¬ IsPiCell K' dd' μ)
    (c : (Fin r → Finset (Fin (N + 1))) → A) : restrictCochain K' dd' A c μ = 0 := by
  simp [restrictCochain, hμ]

theorem restrictCochain_mem {c : (Fin r → Finset (Fin (N + 1))) → A}
    (hc : c ∈ equivariantCochains K dd d m A) :
    restrictCochain K' dd' A c ∈ equivariantCochains K' dd' d m A := by
  refine ⟨fun μ hμ => ?_, fun π μ => ?_⟩
  · by_cases hcell : IsPiCell K' dd' μ
    · rw [restrictCochain_of_cell hcell]
      exact hc.1 μ fun h' => hμ ⟨hcell, h'.2⟩
    · exact restrictCochain_of_not_cell hcell c
  · by_cases hcell : IsPiCell K' dd' μ
    · rw [restrictCochain_of_cell hcell, restrictCochain_of_cell ((isPiCell_tupAct_iff π).2 hcell),
        hc.2]
    · rw [restrictCochain_of_not_cell hcell,
        restrictCochain_of_not_cell fun h' => hcell ((isPiCell_tupAct_iff π).1 h'), smul_zero]

theorem coboundaryMap_restrictCochain (h : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ)
    (c : (Fin r → Finset (Fin (N + 1))) → A) :
    coboundaryMap K' dd' A (restrictCochain K' dd' A c) =
      restrictCochain K' dd' A (coboundaryMap K dd A c) := by
  classical
  funext ν
  by_cases hν : IsPiCell K' dd' ν
  · rw [restrictCochain_of_cell hν, coboundaryMap_apply, coboundaryMap_apply, ite_eq_left hν,
      ite_eq_left (h ν hν)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
    split_ifs with h2
    · rw [restrictCochain_of_cell (hν.delFacet h2)]
    · rfl
  · rw [restrictCochain_of_not_cell hν, coboundaryMap_apply, ite_eq_right hν]

/-- The restriction of cocycles to a subcomplex. -/
def restrictCocycles (h : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ) :
    cocycles K dd d m A →+ cocycles K' dd' d m A where
  toFun c := ⟨restrictCochain K' dd' A c.1, restrictCochain_mem c.2.1, by
    have h0 : coboundaryMap K dd A c.1 = 0 := c.2.2
    change coboundaryMap K' dd' A _ = 0
    rw [coboundaryMap_restrictCochain h, h0, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The restriction homomorphism `H^m_{𝔖_r}(Π; A) → H^m_{𝔖_r}(Π'; A)` when every cell of
`Π' = Π_r^{dd'}(K')` is a cell of `Π = Π_r^{dd}(K)`. -/
def EquivariantCohomology.restrict (h : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ) :
    EquivariantCohomology K dd d m A →+ EquivariantCohomology K' dd' d m A :=
  QuotientAddGroup.map _ _ (restrictCocycles h) <| by
    intro c hc
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    cases m with
    | zero =>
      have h0 : c.1 = 0 := hc
      change restrictCochain K' dd' A c.1 = 0
      rw [h0, map_zero]
    | succ m =>
      obtain ⟨b, hb, hbc⟩ := hc
      exact ⟨restrictCochain K' dd' A b, restrictCochain_mem hb, by
        rw [coboundaryMap_restrictCochain h, hbc]
        rfl⟩

@[simp]
theorem EquivariantCohomology.restrict_mk (h : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ)
    (c : cocycles K dd d m A) :
    EquivariantCohomology.restrict h (.mk c) = .mk (restrictCocycles h c) :=
  rfl

/-- Restriction commutes with changes of the coefficients. -/
theorem EquivariantCohomology.map_restrict (φ : A →+ B)
    (h : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ) (x : EquivariantCohomology K dd d m A) :
    map φ (restrict h x) = restrict h (map φ x) := by
  obtain ⟨c, rfl⟩ := EquivariantCohomology.mk_surjective x
  rw [restrict_mk, map_mk, map_mk, restrict_mk]
  congr 1
  refine Subtype.ext (funext fun μ => ?_)
  by_cases hμ : IsPiCell K' dd' μ
  · exact (congrArg φ (restrictCochain_of_cell hμ c.1)).trans
      (restrictCochain_of_cell hμ fun ν => φ (c.1 ν)).symm
  · exact (congrArg φ (restrictCochain_of_not_cell hμ c.1)).trans
      ((map_zero φ).trans (restrictCochain_of_not_cell hμ fun ν => φ (c.1 ν)).symm)

/-- The cells of the deleted product of a subcomplex are cells of the deleted product. -/
theorem isPiCell_of_faces_subset (h : K'.faces ⊆ K.faces) (μ : Fin r → Finset (Fin (N + 1)))
    (hμ : IsPiCell K' dd μ) : IsPiCell K dd μ :=
  ⟨fun i => h (hμ.1 i), hμ.2⟩

end Restrict

end TopComb.VanKampen

end
