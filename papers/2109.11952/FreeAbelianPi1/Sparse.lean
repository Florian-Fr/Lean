module

public import FreeAbelianPi1.LowerBound
public import FreeAbelianPi1.Tietze
public import TopComb.LinAlg.IntegerLattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Replacing sparse relations and quotienting by a subspace (Lemmas 3.15, 3.16)

Lemmas 3.15 and 3.16 of arXiv:2109.11952 (F. Frick, M. Superdock), for a 3-presentation
`φ : ⟨S | R⟩ ≅ ℤⁿ`.

* `ThreePres.lemma_3_15`: for a partition `R = R_s ⊔ R_e ⊔ R_o` with `R_s` sparse and every
  relation of `R_e` supported in a critical set for `R_s`, a 3-presentation `⟨S' | R'⟩ ≅ ℤⁿ`
  with `S ⊆ S'`, `R_o ⊆ R'` and `|R'| − |S'| = |R_s| + |R_o| − |S|`. For each member `T` of the
  collection `C` of Corollary 3.14 we take a basis `x₁, x₂` of the lattice `span_ℤ φ(T)`, add
  generators `h₁, h₂, h_*` with the relations `g⁻¹ h₁^{b₁} h₂^{b₂}` (`g ∈ T`), `h_*⁻¹ h₁ h₂`,
  `h_*⁻¹ h₂ h₁`, and drop the relations of `R_e` and of `R_s[T]`. The relations of `R_o` are
  kept.
* `ThreePres.lemma_3_16`: for `S' ⊆ S` with `d = dim S'`, adding `d` words `w₁, …, w_d` to `R` and
  deleting the generators of `S'` from all relations gives a presentation
  `⟨S ∖ S' | R''⟩ ≅ ℤ^{n − d}`.

The isomorphisms of presented groups are built from maps between the generators in both
directions (`presEquiv`); the relations needed in `⟨S | R⟩` are checked in `ℤⁿ` through `φ`.
The lattice facts (the rank of `span_ℤ φ(T)`, the complement of the saturated lattice `U ∩ ℤⁿ`)
are `TopComb.finrank_span_int_eq` and `TopComb.exists_proj_ker_eq`.
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb

/-! ### Renaming generators -/

namespace Word3

variable {α β : Type*}

/-- The word `r` with every generator `g` renamed to `f g`. -/
def map (f : α → β) (r : Word3 α) : Word3 β :=
  ⟨r.syl.map (Prod.map f id), by simpa using r.len_le⟩

theorem lift_map {G : Type*} [Group G] (f : α → β) (k : β → G) (r : Word3 α) :
    FreeGroup.lift k (r.map f).toFreeGroup = FreeGroup.lift (k ∘ f) r.toFreeGroup := by
  simp [map, toFreeGroup, lift_sylProd, Function.comp_def]

theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Word3.map f) := by
  rintro ⟨l, hl⟩ ⟨l', hl'⟩ h
  simp only [map, Word3.mk.injEq] at h ⊢
  exact (List.map_inj_right fun a b hab =>
    (hf.prodMap Function.injective_id) hab).mp h

end Word3

/-! ### Two commuting elements -/

section Pair

variable {S G : Type*} [Group G]

/-- `h₀^{c₀} h₁^{c₁}`. -/
def pairPow (h : Fin 2 → G) (c : Fin 2 → ℤ) : G := h 0 ^ c 0 * h 1 ^ c 1

theorem pairPow_zero (h : Fin 2 → G) : pairPow h 0 = 1 := by simp [pairPow]

theorem pairPow_add {h : Fin 2 → G} (hc : Commute (h 0) (h 1)) (c c' : Fin 2 → ℤ) :
    pairPow h (c + c') = pairPow h c * pairPow h c' := by
  simp only [pairPow, Pi.add_apply, zpow_add, mul_assoc]
  rw [← mul_assoc (h 0 ^ c' 0), (hc.zpow_zpow (c' 0) (c 1)).eq, mul_assoc]

theorem pairPow_neg {h : Fin 2 → G} (hc : Commute (h 0) (h 1)) (c : Fin 2 → ℤ) :
    pairPow h (-c) = (pairPow h c)⁻¹ := by
  simp only [pairPow, Pi.neg_apply, zpow_neg, mul_inv_rev]
  exact (hc.zpow_zpow (c 0) (c 1)).inv_inv.eq

variable {n : ℕ}

/-- Let `h₀, h₁ ∈ G` commute, and let every generator `g ∈ T` satisfy `ν(g) = c₀ x₀ + c₁ x₁` and
`κ(g) = h₀^{c₀} h₁^{c₁}` for some `c`. Then so does every element of the subgroup generated
by `T`. -/
theorem exists_pairPow_of_mem_closure (κ : FreeGroup S →* G)
    (ν : FreeGroup S →* Multiplicative (Fin n → ℤ)) (x : Fin 2 → Fin n → ℤ) {h : Fin 2 → G}
    (hc : Commute (h 0) (h 1)) {T : Set S}
    (hT : ∀ g ∈ T, ∃ c : Fin 2 → ℤ, Multiplicative.toAdd (ν (FreeGroup.of g)) =
      c 0 • x 0 + c 1 • x 1 ∧ κ (FreeGroup.of g) = pairPow h c)
    {u : FreeGroup S} (hu : u ∈ Subgroup.closure (FreeGroup.of '' T)) :
    ∃ c : Fin 2 → ℤ, Multiplicative.toAdd (ν u) = c 0 • x 0 + c 1 • x 1 ∧
      κ u = pairPow h c := by
  induction hu using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    exact hT g hg
  | one => exact ⟨0, by simp, by simp [pairPow_zero]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c, hc1, hc2⟩ := hy
    obtain ⟨c', hc1', hc2'⟩ := hz
    refine ⟨c + c', ?_, ?_⟩
    · rw [map_mul, toAdd_mul, hc1, hc1']
      simp only [Pi.add_apply, add_smul]
      abel
    · rw [map_mul, hc2, hc2', pairPow_add hc]
  | inv y _ hy =>
    obtain ⟨c, hc1, hc2⟩ := hy
    refine ⟨-c, ?_, ?_⟩
    · rw [map_inv, toAdd_inv, hc1]
      simp only [Pi.neg_apply, neg_smul]
      abel
    · rw [map_inv, hc2, pairPow_neg hc]

/-- If moreover `x₀, x₁` are linearly independent, `κ(u) = h₀^{c₀} h₁^{c₁}` whenever
`ν(u) = c₀ x₀ + c₁ x₁`. -/
theorem eq_pairPow_of_mem_closure (κ : FreeGroup S →* G)
    (ν : FreeGroup S →* Multiplicative (Fin n → ℤ)) {x : Fin 2 → Fin n → ℤ}
    (hx : LinearIndependent ℤ x) {h : Fin 2 → G} (hc : Commute (h 0) (h 1)) {T : Set S}
    (hT : ∀ g ∈ T, ∃ c : Fin 2 → ℤ, Multiplicative.toAdd (ν (FreeGroup.of g)) =
      c 0 • x 0 + c 1 • x 1 ∧ κ (FreeGroup.of g) = pairPow h c)
    {u : FreeGroup S} (hu : u ∈ Subgroup.closure (FreeGroup.of '' T)) {c : Fin 2 → ℤ}
    (hν : Multiplicative.toAdd (ν u) = c 0 • x 0 + c 1 • x 1) : κ u = pairPow h c := by
  obtain ⟨c', hc1, hc2⟩ := exists_pairPow_of_mem_closure κ ν x hc hT hu
  have e := hc1.symm.trans hν
  have hz := Fintype.linearIndependent_iff.mp hx (c' - c) (by
    rw [Fin.sum_univ_two]
    simp only [Pi.sub_apply, sub_smul]
    rw [sub_add_sub_comm, e, sub_self])
  rw [hc2]
  congr 1
  funext i
  have := hz i
  simp only [Pi.sub_apply] at this
  omega

end Pair

/-! ### Deleting generators -/

section Drop

variable {α : Type*} [DecidableEq α]

/-- Deleting the generators of `s` from the words of the free group: `g ↦ 1` for `g ∈ s`. -/
def dropGens (s : Finset α) : FreeGroup α →* FreeGroup {x // x ∉ s} :=
  FreeGroup.lift fun x => if h : x ∈ s then 1 else FreeGroup.of ⟨x, h⟩

/-- If the generators of `s` are trivial in `⟨α | rels⟩`, deleting them from the relations gives
an isomorphic group. -/
theorem nonempty_dropGens_equiv {rels : Set (FreeGroup α)} (s : Finset α)
    (hs : ∀ g ∈ s, (PresentedGroup.of g : PresentedGroup rels) = 1) :
    Nonempty (PresentedGroup (dropGens s '' rels) ≃* PresentedGroup rels) := by
  let f : {x // x ∉ s} → PresentedGroup rels := fun y => PresentedGroup.of y.1
  let f' : α → PresentedGroup (dropGens s '' rels) := fun x =>
    PresentedGroup.mk _ (dropGens s (FreeGroup.of x))
  have hcomp : (FreeGroup.lift f).comp (dropGens s) = PresentedGroup.mk rels := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    by_cases hx : x ∈ s
    · simp only [dropGens, hx, MonoidHom.comp_apply, FreeGroup.lift_apply_of, dite_true,
        map_one]
      exact (hs x hx).symm
    · simp [dropGens, hx, f]; rfl
  have hcomp' : FreeGroup.lift f' = (PresentedGroup.mk _).comp (dropGens s) :=
    FreeGroup.ext_hom _ _ fun x => by simp [f']
  have hf : ∀ r ∈ dropGens s '' rels, FreeGroup.lift f r = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← MonoidHom.comp_apply, hcomp]
    exact PresentedGroup.one_of_mem ht
  have hf' : ∀ r ∈ rels, FreeGroup.lift f' r = 1 := by
    intro r hr
    rw [hcomp', MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
  have hgf : ∀ y, PresentedGroup.toGroup hf' (f y) = PresentedGroup.of y := by
    intro y
    change PresentedGroup.toGroup hf' (PresentedGroup.of y.1) = _
    rw [PresentedGroup.toGroup.of]
    simp only [f', dropGens, FreeGroup.lift_apply_of, y.2, dite_false]
    rfl
  have hfg : ∀ x, PresentedGroup.toGroup hf (f' x) = PresentedGroup.of x := by
    intro x
    change FreeGroup.lift f (dropGens s (FreeGroup.of x)) = _
    rw [← MonoidHom.comp_apply, hcomp]
    rfl
  exact ⟨presEquiv f f' hf hf' hgf hfg⟩

end Drop

/-! ### 3-presentations of `ℤⁿ` -/

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

theorem toGroup_mk {α G : Type*} [Group G] {rels : Set (FreeGroup α)} {f : α → G}
    (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) (x : FreeGroup α) :
    PresentedGroup.toGroup h (PresentedGroup.mk rels x) = FreeGroup.lift f x := rfl

theorem φ_of (g : P.S) : P.φ (PresentedGroup.of g) = Multiplicative.ofAdd (P.ivec g) := rfl

/-- `φ(x) = ∑_g e_g(x) φ(g)`, where `e_g(x)` is the exponent sum of `g` in `x`. -/
theorem toAdd_φ_mk (x : FreeGroup P.S) :
    Multiplicative.toAdd (P.φ (PresentedGroup.mk _ x)) =
      ∑ g, Multiplicative.toAdd (abZ x) g • P.ivec g := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of s =>
    simp only [abZ, FreeGroup.lift_apply_of, toAdd_ofAdd]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp [ivec]; rfl
  | inv_of s h =>
    rw [map_inv, map_inv, toAdd_inv, h, map_inv, toAdd_inv, ← Finset.sum_neg_distrib]
    simp [neg_smul]
  | mul x y hx hy =>
    rw [map_mul, map_mul, toAdd_mul, hx, hy, map_mul, toAdd_mul, ← Finset.sum_add_distrib]
    simp [add_smul]

/-- The relation `∑_{g ∈ supp r} e_g(r) φ(g) = 0` of a relator, in `ℝⁿ`. -/
theorem sum_supp_vec {r : Word3 P.S} (hr : r ∈ P.R) :
    ∑ g ∈ r.supp, (r.expSum g : ℝ) • P.vec g = 0 := by
  have h1 : PresentedGroup.mk (relSet P.R) r.toFreeGroup = 1 :=
    PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
  have h := P.toAdd_φ_mk r.toFreeGroup
  rw [h1, map_one, toAdd_one] at h
  have h' : ∑ g, r.expSum g • P.ivec g = 0 := by
    rw [h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Word3.toFreeGroup, abZ_sylProd]
    rfl
  have hs : ∑ g ∈ r.supp, r.expSum g • P.ivec g = 0 := by
    rw [← h']
    exact Finset.sum_subset (Finset.subset_univ _) fun g _ hg => by
      rw [expSum_eq_zero_of_notMem_supp hg, zero_smul]
  funext k
  have := congrFun hs k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  simp only [vec_apply]
  exact_mod_cast this

/-- A relation of dimension two has three generators with nonzero exponent sum. -/
theorem three_le_card_supp {r : Word3 P.S} (hr : r ∈ P.R) (h2 : P.dimR r = 2) :
    3 ≤ r.supp.card := by
  rcases r.supp.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [dimR, dimS, he, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      finrank_bot] at h2
    omega
  have hgv : P.vec g ∈ Submodule.span ℝ (P.vec '' ((r.supp.erase g : Finset P.S) : Set P.S)) := by
    have hs := P.sum_supp_vec hr
    rw [← Finset.add_sum_erase _ _ hg] at hs
    have he : (r.expSum g : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.mem_filter.mp hg).2
    have h' := eq_neg_of_add_eq_zero_left hs
    have : P.vec g = (r.expSum g : ℝ)⁻¹ • -∑ h ∈ r.supp.erase g, (r.expSum h : ℝ) • P.vec h := by
      rw [← h', inv_smul_smul₀ he]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _
      (Submodule.sum_mem _ fun h hh => Submodule.smul_mem _ _ ?_))
    exact Submodule.subset_span ⟨h, hh, rfl⟩
  have hle : Submodule.span ℝ (P.vec '' (r.supp : Set P.S)) ≤
      Submodule.span ℝ (P.vec '' ((r.supp.erase g : Finset P.S) : Set P.S)) := by
    rw [Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    by_cases hhg : h = g
    · exact hhg ▸ hgv
    · exact Submodule.subset_span ⟨h, Finset.mem_erase.mpr ⟨hhg, hh⟩, rfl⟩
  have h3 : P.dimR r ≤ Module.finrank ℝ (Submodule.span ℝ
      (((r.supp.erase g).image P.vec : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    rw [Finset.coe_image]
    exact Submodule.finrank_mono hle
  have h4 := finrank_span_finset_le_card (R := ℝ) ((r.supp.erase g).image P.vec)
  rw [Set.finrank] at h4
  have h5 := Finset.card_image_le (s := r.supp.erase g) (f := P.vec)
  rw [Finset.card_erase_of_mem hg] at h5
  omega

/-- Every generator of a relation of dimension two has nonzero exponent sum. -/
theorem mem_supp_of_mem_syl {r : Word3 P.S} (hr : r ∈ P.R) (h2 : P.dimR r = 2) {p : P.S × ℤ}
    (hp : p ∈ r.syl) : p.1 ∈ r.supp := by
  have hsub : r.supp ⊆ r.gens := Finset.filter_subset _ _
  have hcard : r.gens.card ≤ 3 :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact r.len_le)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (hcard.trans (P.three_le_card_supp hr h2))
  rw [heq]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)

/-! ### The lattice `span_ℤ φ(T)` of a set of dimension two -/

/-- For `dim T = 2`, the lattice `span_ℤ φ(T)` has a basis `x₀, x₁`: they are linearly
independent, lie in the lattice, and every `φ(g)`, `g ∈ T`, is an integer combination of them. -/
theorem exists_lattice_basis {T : Finset P.S} (hT : P.dimS T = 2) :
    ∃ x : Fin 2 → Fin n → ℤ, LinearIndependent ℤ x ∧
      (∀ g ∈ T, ∃ c : Fin 2 → ℤ, P.ivec g = c 0 • x 0 + c 1 • x 1) ∧
      ∀ j, x j ∈ Submodule.span ℤ (P.ivec '' (T : Set P.S)) := by
  set Λ := Submodule.span ℤ (P.ivec '' (T : Set P.S))
  have hrank : Module.finrank ℤ Λ = 2 := by
    rw [finrank_span_int_eq, Set.image_image]
    exact hT
  let b := Module.finBasisOfFinrankEq ℤ Λ hrank
  refine ⟨fun j => (b j : Fin n → ℤ), b.linearIndependent.map' Λ.subtype Λ.ker_subtype, ?_,
    fun j => (b j).2⟩
  intro g hg
  have hm : P.ivec g ∈ Λ := Submodule.subset_span ⟨g, hg, rfl⟩
  refine ⟨fun j => b.repr ⟨_, hm⟩ j, ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨_, hm⟩)
  rw [Fin.sum_univ_two] at this
  simpa using this.symm

/-- The data of the lattices: for every `T` of dimension two a basis `x T` of `span_ℤ φ(T)`, the
coordinates `c T g` of `φ(g)`, `g ∈ T`, and words `u T j` in the generators of `T` with
`φ(u T j) = x T j`. -/
theorem exists_lattice_data :
    ∃ (x : Finset P.S → Fin 2 → Fin n → ℤ) (c : Finset P.S → P.S → Fin 2 → ℤ)
      (u : Finset P.S → Fin 2 → FreeGroup P.S), ∀ T, P.dimS T = 2 →
        LinearIndependent ℤ (x T) ∧
        (∀ g ∈ T, P.ivec g = c T g 0 • x T 0 + c T g 1 • x T 1) ∧
        (∀ j, u T j ∈ Subgroup.closure (FreeGroup.of '' (T : Set P.S))) ∧
        ∀ j, Multiplicative.toAdd (P.φ (PresentedGroup.mk _ (u T j))) = x T j := by
  have key : ∀ T : Finset P.S, ∃ (x : Fin 2 → Fin n → ℤ) (c : P.S → Fin 2 → ℤ)
      (u : Fin 2 → FreeGroup P.S), P.dimS T = 2 →
        LinearIndependent ℤ x ∧ (∀ g ∈ T, P.ivec g = c g 0 • x 0 + c g 1 • x 1) ∧
        (∀ j, u j ∈ Subgroup.closure (FreeGroup.of '' (T : Set P.S))) ∧
        ∀ j, Multiplicative.toAdd (P.φ (PresentedGroup.mk _ (u j))) = x j := by
    intro T
    by_cases hT : P.dimS T = 2
    · obtain ⟨x, hx, hc, hspan⟩ := P.exists_lattice_basis hT
      choose c hc using hc
      have hu : ∀ j, ∃ w : FreeGroup P.S, w ∈ Subgroup.closure (FreeGroup.of '' (T : Set P.S)) ∧
          Multiplicative.toAdd (P.φ (PresentedGroup.mk _ w)) = x j := by
        intro j
        obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).mp (hspan j)
        refine ⟨(T.toList.map fun g => FreeGroup.of g ^ a g).prod,
          Subgroup.list_prod_mem _ fun y hy => ?_, ?_⟩
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
          exact zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem FreeGroup.of
            (Finset.mem_coe.mpr (Finset.mem_toList.mp hg)))) _
        · rw [← ha, ← Finset.sum_map_toList T (fun i => a i • P.ivec i)]
          generalize T.toList = l
          induction l with
          | nil => simp
          | cons g l ih =>
            simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, toAdd_mul, ih,
              map_zpow, toAdd_zpow]
            rfl
      choose u hu using hu
      exact ⟨x, fun g => if hg : g ∈ T then c g hg else 0, u, fun _ =>
        ⟨hx, fun g hg => by simpa [hg] using hc g hg, fun j => (hu j).1, fun j => (hu j).2⟩⟩
    · exact ⟨0, 0, 1, fun h => absurd h hT⟩
  choose x c u h using key
  exact ⟨x, c, u, h⟩

/-! ### The presentation of Lemma 3.15 -/

section Construction

variable (C : Finset (Finset P.S)) (c : Finset P.S → P.S → Fin 2 → ℤ)

/-- The relation `g⁻¹ h₁^{c₀} h₂^{c₁}`, writing `g ∈ T` in the new generators `h₁ = (T, 0)` and
`h₂ = (T, 1)` of `T ∈ C`. -/
def genRel (T : C) (g : P.S) : Word3 (P.S ⊕ (C × Fin 3)) :=
  ⟨[(.inl g, -1), (.inr (T, 0), c T g 0), (.inr (T, 1), c T g 1)], by simp⟩

/-- The relation `h_*⁻¹ hᵢ hⱼ` of `T ∈ C`, where `h_* = (T, 2)`. -/
def starRel (T : C) (i j : Fin 3) : Word3 (P.S ⊕ (C × Fin 3)) :=
  ⟨[(.inr (T, 2), -1), (.inr (T, i), 1), (.inr (T, j), 1)], by simp⟩

/-- The relations of Lemma 3.15: the relations of `R ∖ D`, and for each `T ∈ C` the relations
`g⁻¹ h₁^{c₀} h₂^{c₁}` (`g ∈ T`), `h_*⁻¹ h₁ h₂` and `h_*⁻¹ h₂ h₁`. -/
def sparseRels (D : Finset (Word3 P.S)) : Finset (Word3 (P.S ⊕ (C × Fin 3))) :=
  (P.R \ D).image (Word3.map Sum.inl) ∪
    (C.attach.sigma fun T => T.1).image (fun p => P.genRel C c p.1 p.2) ∪
    C.attach.image (fun T => P.starRel C T 0 1) ∪ C.attach.image (fun T => P.starRel C T 1 0)

/-- The generator of the first syllable. -/
def key₀ {β : Type*} (w : Word3 β) : Option β := (w.syl[0]?).map Prod.fst

/-- The generator of the second syllable. -/
def key₁ {β : Type*} (w : Word3 β) : Option β := (w.syl[1]?).map Prod.fst

theorem key₁_map_inl {β γ : Type*} (r : Word3 β) (y : γ) :
    key₁ (r.map (Sum.inl : β → β ⊕ γ)) ≠ some (Sum.inr y) := by
  simp only [key₁, Word3.map, List.getElem?_map]
  cases r.syl[1]? <;> simp

theorem card_sparseRels {D : Finset (Word3 P.S)} (hD : D ⊆ P.R) :
    (P.sparseRels C c D).card = (P.R.card - D.card) + ∑ T ∈ C, T.card + C.card + C.card := by
  classical
  have hinjG : Function.Injective fun p : (Σ _ : C, P.S) => P.genRel C c p.1 p.2 := by
    rintro ⟨T, g⟩ ⟨T', g'⟩ h
    have h0 := congrArg key₀ h
    have h1 := congrArg key₁ h
    simp only [key₀, key₁, genRel, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.map_some, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h0 h1
    obtain rfl := h0
    obtain rfl := h1.1
    rfl
  have hinjS : ∀ i j : Fin 3, Function.Injective fun T : C => P.starRel C T i j := by
    intro i j T T' h
    have h1 := congrArg key₀ h
    simp only [key₀, starRel, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Sum.inr.injEq, Prod.mk.injEq] at h1
    exact h1.1
  have hS1 : (C.attach.image fun T => P.starRel C T 0 1).card = C.card := by
    rw [Finset.card_image_of_injective _ (hinjS 0 1), Finset.card_attach]
  have hS2 : (C.attach.image fun T => P.starRel C T 1 0).card = C.card := by
    rw [Finset.card_image_of_injective _ (hinjS 1 0), Finset.card_attach]
  have hG : ((C.attach.sigma fun T => T.1).image fun p => P.genRel C c p.1 p.2).card =
      ∑ T ∈ C, T.card := by
    rw [Finset.card_image_of_injective _ hinjG, Finset.card_sigma]
    exact Finset.sum_attach C Finset.card
  have hA : ((P.R \ D).image (Word3.map (Sum.inl : P.S → P.S ⊕ (C × Fin 3)))).card =
      P.R.card - D.card := by
    rw [Finset.card_image_of_injective _ (Word3.map_injective Sum.inl_injective),
      Finset.card_sdiff_of_subset hD]
  -- disjointness, read off from the first two syllables
  have dAG : Disjoint ((P.R \ D).image (Word3.map (Sum.inl : P.S → P.S ⊕ (C × Fin 3))))
      ((C.attach.sigma fun T => T.1).image fun p => P.genRel C c p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨⟨T, g⟩, -, he⟩ := Finset.mem_image.mp hw'
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
    exact key₁_map_inl r (T, (0 : Fin 3)) (by rw [← he]; simp [key₁, genRel])
  have dAS : ∀ i j : Fin 3,
      Disjoint ((P.R \ D).image (Word3.map (Sum.inl : P.S → P.S ⊕ (C × Fin 3))))
        (C.attach.image fun T => P.starRel C T i j) := by
    intro i j
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨T, -, he⟩ := Finset.mem_image.mp hw'
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
    exact key₁_map_inl r (T, i) (by rw [← he]; simp [key₁, starRel])
  have dGS : ∀ i j : Fin 3,
      Disjoint ((C.attach.sigma fun T => T.1).image fun p => P.genRel C c p.1 p.2)
        (C.attach.image fun T => P.starRel C T i j) := by
    intro i j
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨⟨T, g⟩, -, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨T', -, he⟩ := Finset.mem_image.mp hw'
    have := congrArg key₀ he
    simp [key₀, genRel, starRel] at this
  have dSS : Disjoint (C.attach.image fun T => P.starRel C T 0 1)
      (C.attach.image fun T => P.starRel C T 1 0) := by
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨T', -, he⟩ := Finset.mem_image.mp hw'
    have := congrArg key₁ he
    simp [key₁, starRel] at this
  rw [sparseRels, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint dAG, hA, hG, hS1, hS2]
  · exact Finset.disjoint_union_left.mpr ⟨dAS 0 1, dGS 0 1⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨dAS 1 0, dGS 1 0⟩, dSS⟩

/-- The isomorphism of Lemma 3.15. Let `x T` be linearly independent and let `φ(g)`, `g ∈ T`, have
the coordinates `c T g` in `x T`, for `T ∈ C`; let the word `u T j` in the generators of `T` be
sent to `x T j` by `φ`; and let every relation of `D` use only the generators of some `T ∈ C`.
Then the relations `sparseRels C c D` present `ℤⁿ`, by a map that agrees with `φ` on `S`. -/
theorem exists_sparse_equiv (C : Finset (Finset P.S)) (x : Finset P.S → Fin 2 → Fin n → ℤ)
    (c : Finset P.S → P.S → Fin 2 → ℤ) (u : Finset P.S → Fin 2 → FreeGroup P.S)
    (D : Finset (Word3 P.S)) (hx : ∀ T ∈ C, LinearIndependent ℤ (x T))
    (hc : ∀ T ∈ C, ∀ g ∈ T, P.ivec g = c T g 0 • x T 0 + c T g 1 • x T 1)
    (hu : ∀ T ∈ C, ∀ j, u T j ∈ Subgroup.closure (FreeGroup.of '' (T : Set P.S)))
    (hux : ∀ T ∈ C, ∀ j, Multiplicative.toAdd (P.φ (PresentedGroup.mk _ (u T j))) = x T j)
    (hD : ∀ r ∈ P.R, r ∈ D → ∃ T ∈ C, ∀ p ∈ r.syl, p.1 ∈ T) :
    ∃ ψ : PresentedGroup (relSet (P.sparseRels C c D)) ≃* Multiplicative (Fin n → ℤ),
      ∀ g, ψ (PresentedGroup.of (Sum.inl g)) = P.φ (PresentedGroup.of g) := by
  classical
  set R' := P.sparseRels C c D
  -- the relations of `R'` hold in `⟨S' | R'⟩`
  have hrel : ∀ w ∈ R', (PresentedGroup.mk (relSet R') w.toFreeGroup) = 1 :=
    fun w hw => PresentedGroup.one_of_mem ⟨w, hw, rfl⟩
  have memA : ∀ r ∈ P.R, r ∉ D → r.map Sum.inl ∈ R' := fun r hr hrD =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hr, hrD⟩))))
  have memG : ∀ (T : C) (g : P.S), g ∈ T.1 → P.genRel C c T g ∈ R' := fun T g hg =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨T, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, hg⟩, rfl⟩)))
  have memS₁ : ∀ T : C, P.starRel C T 0 1 ∈ R' := fun T =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)))
  have memS₂ : ∀ T : C, P.starRel C T 1 0 ∈ R' := fun T =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
  -- the new generators `h₁ = (T, 0)`, `h₂ = (T, 1)`, `h_* = (T, 2)` in `⟨S' | R'⟩`
  let hh : C → Fin 2 → PresentedGroup (relSet R') := fun T =>
    ![PresentedGroup.of (Sum.inr (T, 0)), PresentedGroup.of (Sum.inr (T, 1))]
  have hstar₁ : ∀ T : C, (PresentedGroup.of (Sum.inr (T, 2)) : PresentedGroup (relSet R')) =
      hh T 0 * hh T 1 := by
    intro T
    have := hrel _ (memS₁ T)
    simp only [starRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
      zpow_one, mul_one] at this
    exact inv_mul_eq_one.mp this
  have hstar₂ : ∀ T : C, (PresentedGroup.of (Sum.inr (T, 2)) : PresentedGroup (relSet R')) =
      hh T 1 * hh T 0 := by
    intro T
    have := hrel _ (memS₂ T)
    simp only [starRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
      zpow_one, mul_one] at this
    exact inv_mul_eq_one.mp this
  have hcomm : ∀ T : C, Commute (hh T 0) (hh T 1) := fun T => (hstar₁ T).symm.trans (hstar₂ T)
  have hgen : ∀ (T : C) (g : P.S), g ∈ T.1 →
      (PresentedGroup.of (Sum.inl g) : PresentedGroup (relSet R')) = pairPow (hh T) (c T g) := by
    intro T g hg
    have := hrel _ (memG T g hg)
    simp only [genRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
      mul_one] at this
    exact inv_mul_eq_one.mp (by rw [← zpow_neg_one]; exact this)
  -- the map `S → ⟨S' | R'⟩` and the computation on the subgroup generated by `T ∈ C`
  let f : P.S → PresentedGroup (relSet R') := fun g => PresentedGroup.of (Sum.inl g)
  let ν : FreeGroup P.S →* Multiplicative (Fin n → ℤ) :=
    P.φ.toMonoidHom.comp (PresentedGroup.mk (relSet P.R))
  have hκ : ∀ T : C, ∀ w ∈ Subgroup.closure (FreeGroup.of '' (T.1 : Set P.S)),
      ∀ c' : Fin 2 → ℤ, Multiplicative.toAdd (ν w) = c' 0 • x T 0 + c' 1 • x T 1 →
        FreeGroup.lift f w = pairPow (hh T) c' := by
    intro T w hw c' hν
    refine eq_pairPow_of_mem_closure (FreeGroup.lift f) ν (hx T T.2) (hcomm T) ?_ hw hν
    intro g hg
    exact ⟨c T g, hc T T.2 g hg, by simp only [FreeGroup.lift_apply_of, f]; exact hgen T g hg⟩
  have hf : ∀ r ∈ relSet P.R, FreeGroup.lift f r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrD : r ∈ D
    · obtain ⟨T, hTC, hT⟩ := hD r hr hrD
      have hmem : r.toFreeGroup ∈ Subgroup.closure (FreeGroup.of '' (T : Set P.S)) :=
        sylProd_mem_closure fun p hp => Finset.mem_coe.mpr (hT p hp)
      have h0 : Multiplicative.toAdd (ν r.toFreeGroup) =
          (0 : Fin 2 → ℤ) 0 • x T 0 + (0 : Fin 2 → ℤ) 1 • x T 1 := by
        have h1 : PresentedGroup.mk (relSet P.R) r.toFreeGroup = 1 :=
          PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
        simp [ν, h1]
      rw [hκ ⟨T, hTC⟩ _ hmem 0 h0, pairPow_zero]
    · have := Word3.lift_map Sum.inl (PresentedGroup.of (rels := relSet R')) r
      rw [lift_of_relator (memA r hr hrD)] at this
      exact this.symm
  -- the map `S' → ⟨S | R⟩`
  let f' : P.S ⊕ (C × Fin 3) → PresentedGroup (relSet P.R) :=
    Sum.elim PresentedGroup.of fun p => PresentedGroup.mk _
      (![u p.1.1 0, u p.1.1 1, u p.1.1 0 * u p.1.1 1] p.2)
  have hφ₀ : ∀ T : C, P.φ (f' (Sum.inr (T, 0))) = Multiplicative.ofAdd (x T 0) := by
    intro T
    rw [← hux T T.2 0]
    rfl
  have hφ₁ : ∀ T : C, P.φ (f' (Sum.inr (T, 1))) = Multiplicative.ofAdd (x T 1) := by
    intro T
    rw [← hux T T.2 1]
    rfl
  have hφ₂ : ∀ T : C, P.φ (f' (Sum.inr (T, 2))) = Multiplicative.ofAdd (x T 0 + x T 1) := by
    intro T
    rw [← hux T T.2 0, ← hux T T.2 1, ofAdd_add, ofAdd_toAdd, ofAdd_toAdd, ← map_mul, ← map_mul]
    rfl
  have hf' : ∀ w ∈ relSet R', FreeGroup.lift f' w = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ P.sparseRels C c D := hw
    simp only [sparseRels, Finset.mem_union] at hw'
    rcases hw' with ((hw | hw) | hw) | hw
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
      rw [Word3.lift_map]
      exact lift_of_relator (Finset.mem_sdiff.mp hr).1
    · obtain ⟨⟨T, g⟩, hg, rfl⟩ := Finset.mem_image.mp hw
      have hg' : g ∈ T.1 := (Finset.mem_sigma.mp hg).2
      refine (P.eq_one_iff _).mpr fun k => ?_
      have := congrFun (hc T T.2 g hg') k
      simp only [genRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
        mul_one, FreeGroup.lift_apply_of, hφ₀, hφ₁, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      simp only [f', Sum.elim_inl, φ_of, toAdd_ofAdd]
      linear_combination -this
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hw
      refine (P.eq_one_iff _).mpr fun k => ?_
      simp only [starRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
        mul_one, FreeGroup.lift_apply_of, hφ₀, hφ₁, hφ₂, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hw
      refine (P.eq_one_iff _).mpr fun k => ?_
      simp only [starRel, Word3.toFreeGroup, sylProd_cons, sylProd_nil, map_mul, map_zpow,
        mul_one, FreeGroup.lift_apply_of, hφ₀, hφ₁, hφ₂, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hgf : ∀ g, PresentedGroup.toGroup hf' (f g) = PresentedGroup.of g := fun g => by
    simp only [f, PresentedGroup.toGroup.of, f', Sum.elim_inl]
  have hfg : ∀ s, PresentedGroup.toGroup hf (f' s) = PresentedGroup.of s := by
    rintro (g | ⟨T, j⟩)
    · simp only [f', Sum.elim_inl, PresentedGroup.toGroup.of, f]
    · have e₀ : FreeGroup.lift f (u T.1 0) = hh T 0 := by
        rw [hκ T _ (hu T T.2 0) ![1, 0] (by simp [ν, hux T T.2 0])]
        simp [pairPow]
      have e₁ : FreeGroup.lift f (u T.1 1) = hh T 1 := by
        rw [hκ T _ (hu T T.2 1) ![0, 1] (by simp [ν, hux T T.2 1])]
        simp [pairPow]
      fin_cases j
      · exact (toGroup_mk hf _).trans e₀
      · exact (toGroup_mk hf _).trans e₁
      · refine (toGroup_mk hf _).trans ?_
        simp only [Fin.reduceFinMk, Matrix.cons_val, map_mul, e₀, e₁]
        exact (hstar₁ T).symm
  refine ⟨(presEquiv f f' hf hf' hgf hfg).symm.trans P.φ, fun g => ?_⟩
  rw [MulEquiv.trans_apply, presEquiv_symm_of]
  rfl

end Construction

/-! ### Lemma 3.15 -/

/-- **Lemma 3.15 of arXiv:2109.11952.** Let every relation of `R` have dimension two (as in
Lemma 3.13, in place of the minimality of `|S|`). Let `R = R_s ⊔ R_e ⊔ R_o` with `R_s` sparse,
such that for every `r ∈ R_e` the generators of its normal form (`Word3.supp r`) lie in a set
`S'` critical for `R_s`. Then there is a 3-presentation `⟨S' | R'⟩ ≅ ℤⁿ` with `S ⊆ S'` (by an
embedding `ι`, on which the new isomorphism agrees with `φ`), `R_o ⊆ R'` and
`|R'| − |S'| = |R_s| + |R_o| − |S|`. -/
theorem lemma_3_15 (hdim : ∀ r ∈ P.R, P.dimR r = 2) {Rs Re Ro : Finset (Word3 P.S)}
    (hpart : Rs ∪ Re ∪ Ro = P.R) (hse : Disjoint Rs Re) (hso : Disjoint Rs Ro)
    (heo : Disjoint Re Ro) (hsp : P.Sparse Rs)
    (he : ∀ r ∈ Re, ∃ S' : Finset P.S, P.Critical Rs S' ∧ r.supp ⊆ S') :
    ∃ (Q : ThreePres (Multiplicative (Fin n → ℤ))) (ι : P.S ↪ Q.S),
      (∀ g, Q.φ (PresentedGroup.of (ι g)) = P.φ (PresentedGroup.of g)) ∧
      Ro.image (Word3.map ι) ⊆ Q.R ∧
      (Q.R.card : ℤ) - Fintype.card Q.S = Rs.card + Ro.card - Fintype.card P.S := by
  classical
  obtain ⟨C, hcrit, hcov, hdisj⟩ := P.corollary_3_14 hdim hsp
  obtain ⟨x, c, u, hdata⟩ := P.exists_lattice_data
  set D := Re ∪ C.biUnion (P.relsOn Rs)
  have hRs : Rs ⊆ P.R := hpart ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hRe : Re ⊆ P.R := hpart ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hRo : Ro ⊆ P.R := hpart ▸ Finset.subset_union_right
  have hDR : D ⊆ P.R := Finset.union_subset hRe
    (Finset.biUnion_subset.mpr fun T _ => (Finset.filter_subset _ _).trans hRs)
  have hD : ∀ r ∈ P.R, r ∈ D → ∃ T ∈ C, ∀ p ∈ r.syl, p.1 ∈ T := by
    intro r hr hrD
    have hsupp : ∃ T ∈ C, r.supp ⊆ T := by
      rcases Finset.mem_union.mp hrD with hre | hrs
      · obtain ⟨T', hT', hsub⟩ := he r hre
        obtain ⟨T, hT, hTT⟩ := hcov T' hT'
        exact ⟨T, hT, hsub.trans hTT⟩
      · obtain ⟨T, hT, hrT⟩ := Finset.mem_biUnion.mp hrs
        exact ⟨T, hT, (Finset.mem_filter.mp hrT).2⟩
    obtain ⟨T, hT, hsub⟩ := hsupp
    exact ⟨T, hT, fun p hp => hsub (P.mem_supp_of_mem_syl hr (hdim r hr) hp)⟩
  obtain ⟨ψ, hψ⟩ := P.exists_sparse_equiv C x c u D
    (fun T hT => (hdata T (hcrit T hT).1).1) (fun T hT => (hdata T (hcrit T hT).1).2.1)
    (fun T hT => (hdata T (hcrit T hT).1).2.2.1) (fun T hT => (hdata T (hcrit T hT).1).2.2.2) hD
  refine ⟨⟨P.S ⊕ (C × Fin 3), P.sparseRels C c D, ψ⟩, Function.Embedding.inl, hψ, ?_, ?_⟩
  · -- the relations of `R_o` are kept
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hRo hr, fun hrD => ?_⟩))))
    rcases Finset.mem_union.mp hrD with hre | hrs
    · exact Finset.disjoint_left.mp heo hre hr
    · obtain ⟨T, -, hrT⟩ := Finset.mem_biUnion.mp hrs
      exact Finset.disjoint_left.mp hso (Finset.mem_filter.mp hrT).1 hr
  · -- the count
    have hcardS : Fintype.card (P.S ⊕ (C × Fin 3)) = Fintype.card P.S + C.card * 3 := by
      simp [Fintype.card_sum, Fintype.card_prod]
    have hcardR := P.card_sparseRels C c hDR
    have hcardD : D.card = Re.card + ∑ T ∈ C, (P.relsOn Rs T).card := by
      rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
      · intro T hT T' hT' hne
        exact Finset.disjoint_of_subset_left (P.relsOn_mono hRs T)
          (Finset.disjoint_of_subset_right (P.relsOn_mono hRs T') (hdisj T hT T' hT' hne))
      · rw [Finset.disjoint_biUnion_right]
        intro T _
        exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hse.symm
    have hcardP : P.R.card = Rs.card + Re.card + Ro.card := by
      rw [← hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hso, heo⟩),
        Finset.card_union_of_disjoint hse]
    have hsumT : ∑ T ∈ C, T.card = ∑ T ∈ C, (P.relsOn Rs T).card + C.card := by
      rw [Finset.card_eq_sum_ones C, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T hT => (hcrit T hT).2.symm
    have hDle := Finset.card_le_card hDR
    change ((P.sparseRels C c D).card : ℤ) - Fintype.card (P.S ⊕ (C × Fin 3)) = _
    rw [hcardS, hcardR, hsumT]
    omega

/-- Lemma 3.15 under the hypothesis of the paper, `|S|` minimal, for relations whose normal form
is not the empty word: by Lemma 3.10 every relation then has dimension two. -/
theorem lemma_3_15_of_minimal (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) (hne : ∀ r ∈ P.R, r.toFreeGroup ≠ 1)
    {Rs Re Ro : Finset (Word3 P.S)}
    (hpart : Rs ∪ Re ∪ Ro = P.R) (hse : Disjoint Rs Re) (hso : Disjoint Rs Ro)
    (heo : Disjoint Re Ro) (hsp : P.Sparse Rs)
    (he : ∀ r ∈ Re, ∃ S' : Finset P.S, P.Critical Rs S' ∧ r.supp ⊆ S') :
    ∃ (Q : ThreePres (Multiplicative (Fin n → ℤ))) (ι : P.S ↪ Q.S),
      (∀ g, Q.φ (PresentedGroup.of (ι g)) = P.φ (PresentedGroup.of g)) ∧
      Ro.image (Word3.map ι) ⊆ Q.R ∧
      (Q.R.card : ℤ) - Fintype.card Q.S = Rs.card + Ro.card - Fintype.card P.S := by
  refine P.lemma_3_15 (fun r hr => ?_) hpart hse hso heo hsp he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := P.lemma_3_10 hmin hr (hne r hr)
  exact h

/-! ### Lemma 3.16 -/

/-- **Lemma 3.16 of arXiv:2109.11952.** Let `S' ⊆ S` and `d = dim S'`. Adding `d` relations
`w₁, …, w_d` to `R` and then deleting each `g ∈ S'` from all relations gives a presentation
`⟨S ∖ S' | R''⟩ ≅ ℤ^{n − d}`. -/
theorem lemma_3_16 (S' : Finset P.S) :
    ∃ w : Fin (P.dimS S') → FreeGroup P.S,
      Nonempty (PresentedGroup (dropGens S' '' (relSet P.R ∪ Set.range w)) ≃*
        Multiplicative (Fin (n - P.dimS S') → ℤ)) := by
  classical
  have hset : intToReal n '' (P.ivec '' (S' : Set P.S)) = P.vec '' (S' : Set P.S) := by
    rw [Set.image_image]
    rfl
  have key := exists_proj_ker_eq (P.ivec '' (S' : Set P.S))
  rw [hset] at key
  obtain ⟨p, xs, hsurj, hker, hspan⟩ : ∃ (p : (Fin n → ℤ) →ₗ[ℤ] (Fin (n - P.dimS S') → ℤ))
      (xs : Fin (P.dimS S') → Fin n → ℤ), Function.Surjective p ∧
      (∀ v, p v = 0 ↔ intToReal n v ∈ Submodule.span ℝ (P.vec '' (S' : Set P.S))) ∧
      Submodule.span ℤ (Set.range xs) = satLattice (Submodule.span ℝ (P.vec '' (S' : Set P.S)))
    := key
  -- the words `wᵢ` with `φ(wᵢ) = xᵢ`
  choose w hw using fun i => PresentedGroup.mk_surjective (relSet P.R)
    (P.φ.symm (Multiplicative.ofAdd (xs i)))
  refine ⟨w, ?_⟩
  set rels := relSet P.R ∪ Set.range w
  have hxU : ∀ i, intToReal n (xs i) ∈ Submodule.span ℝ (P.vec '' (S' : Set P.S)) := fun i => by
    rw [← mem_satLattice, ← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  -- `ψ₀ = p ∘ φ` on the free group
  let ψ₀ : FreeGroup P.S →* Multiplicative (Fin (n - P.dimS S') → ℤ) :=
    (AddMonoidHom.toMultiplicative p.toAddMonoidHom).comp
      (P.φ.toMonoidHom.comp (PresentedGroup.mk (relSet P.R)))
  have hψ₀ : ∀ t, ψ₀ t = Multiplicative.ofAdd
      (p (Multiplicative.toAdd (P.φ (PresentedGroup.mk _ t)))) := fun _ => rfl
  have hlift : FreeGroup.lift (fun g => ψ₀ (FreeGroup.of g)) = ψ₀ :=
    FreeGroup.ext_hom _ _ fun _ => by simp
  have hrels : ∀ r ∈ rels, FreeGroup.lift (fun g => ψ₀ (FreeGroup.of g)) r = 1 := by
    rw [hlift]
    rintro r (hr | ⟨i, rfl⟩)
    · rw [hψ₀, PresentedGroup.one_of_mem hr]
      simp
    · rw [hψ₀, hw, MulEquiv.apply_symm_apply, toAdd_ofAdd, (hker _).mpr (hxU i), ofAdd_zero]
  let ψ := PresentedGroup.toGroup hrels
  have hψ : ∀ t, ψ (PresentedGroup.mk rels t) = ψ₀ t := fun t => by
    change FreeGroup.lift _ t = _
    rw [hlift]
  -- the quotient map `⟨S | R⟩ → ⟨S | R'⟩`
  have hsub : ∀ r ∈ relSet P.R, FreeGroup.lift (PresentedGroup.of (rels := rels)) r = 1 :=
    fun r hr => by rw [lift_of_eq_mk]; exact PresentedGroup.one_of_mem (Or.inl hr)
  let q := PresentedGroup.toGroup hsub
  have hq : ∀ t, q (PresentedGroup.mk _ t) = PresentedGroup.mk rels t := fun t => by
    change FreeGroup.lift _ t = _
    rw [lift_of_eq_mk]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨t, rfl⟩ := PresentedGroup.mk_surjective rels a
    rw [hψ, hψ₀] at ha
    have h0 : p (Multiplicative.toAdd (P.φ (PresentedGroup.mk _ t))) = 0 :=
      congrArg Multiplicative.toAdd ha
    have hmem := (hker _).mp h0
    rw [← mem_satLattice, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨cf, hcf⟩ := hmem
    let t' := ((List.finRange (P.dimS S')).map fun i => w i ^ cf i).prod
    have ht' : PresentedGroup.mk (relSet P.R) t = PresentedGroup.mk _ t' := by
      apply P.φ.injective
      apply Multiplicative.toAdd.injective
      rw [← hcf, Fin.sum_univ_def]
      simp only [t', map_list_prod, List.map_map]
      generalize List.finRange (P.dimS S') = l
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, toAdd_mul, ih,
          Function.comp_apply, map_zpow, toAdd_zpow, hw, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    rw [← hq, ht', hq]
    simp only [t', map_list_prod, List.map_map]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    simp only [Function.comp_apply, map_zpow]
    rw [PresentedGroup.one_of_mem (Or.inr ⟨i, rfl⟩), one_zpow]
  have hsurj' : Function.Surjective ψ := by
    intro y
    obtain ⟨v, hv⟩ := hsurj (Multiplicative.toAdd y)
    obtain ⟨t, ht⟩ := PresentedGroup.mk_surjective (relSet P.R)
      (P.φ.symm (Multiplicative.ofAdd v))
    refine ⟨PresentedGroup.mk rels t, ?_⟩
    rw [hψ, hψ₀, ht, MulEquiv.apply_symm_apply, toAdd_ofAdd, hv, ofAdd_toAdd]
  -- the generators of `S'` are trivial in `⟨S | R'⟩`
  have hS' : ∀ g ∈ S', (PresentedGroup.of g : PresentedGroup rels) = 1 := by
    intro g hg
    apply hinj
    rw [map_one, show (PresentedGroup.of g : PresentedGroup rels) =
      PresentedGroup.mk rels (FreeGroup.of g) from rfl, hψ, hψ₀]
    have : intToReal n (Multiplicative.toAdd (P.φ (PresentedGroup.mk _ (FreeGroup.of g)))) ∈
        Submodule.span ℝ (P.vec '' (S' : Set P.S)) :=
      Submodule.subset_span ⟨g, hg, rfl⟩
    rw [(hker _).mpr this, ofAdd_zero]
  obtain ⟨e⟩ := nonempty_dropGens_equiv S' hS'
  exact ⟨e.trans (MulEquiv.ofBijective ψ ⟨hinj, hsurj'⟩)⟩

end ThreePres

end FreeAbelianPi1
