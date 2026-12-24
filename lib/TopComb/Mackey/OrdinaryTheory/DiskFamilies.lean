module

public import TopComb.Mackey.OrdinaryTheory.ExcisiveClass
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Families of disks in excisive classes

Let `𝒬` be a class of pairs of `G`-spaces closed under homotopy equivalence, excision and exact
sequences (`TopComb.ExcisiveClass`), and let `Z` be a `G`-space with `(Z, ∅)` in the class. Then the
following belong to the class, for the trivial action on `ℝⁿ`:

* `ExcisiveClass.prod_starConvex`: `Z × U` for `U ⊆ E` star-shaped;
* `ExcisiveClass.prod_compl_zero`: `Z × (ℝⁿ ∖ 0)`, by induction over `n`;
* `ExcisiveClass.prod_ball_shell`: the pair of `Z × {‖x‖ < 1}` and `Z × {1/2 < ‖x‖ < 1}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

namespace TopComb

universe u v

/-- The product `Z × E`, with the action of a group on the first factor only. -/
def TrivialProd (Z : Type u) (E : Type) : Type u := Z × E

namespace TrivialProd

variable {G : Type v} [Group G] {Z : Type u} {E : Type}

instance [TopologicalSpace Z] [TopologicalSpace E] : TopologicalSpace (TrivialProd Z E) :=
  instTopologicalSpaceProd

instance [MulAction G Z] : MulAction G (TrivialProd Z E) where
  smul g x := (g • x.1, x.2)
  one_smul x := Prod.ext (one_smul G x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

theorem smul_def [MulAction G Z] (g : G) (x : TrivialProd Z E) : g • x = (g • x.1, x.2) :=
  rfl

instance [TopologicalSpace Z] [TopologicalSpace E] [MulAction G Z] [ContinuousConstSMul G Z] :
    ContinuousConstSMul G (TrivialProd Z E) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩

theorem continuous_fst [TopologicalSpace Z] [TopologicalSpace E] :
    Continuous fun x : TrivialProd Z E => x.1 :=
  _root_.continuous_fst

theorem continuous_snd [TopologicalSpace Z] [TopologicalSpace E] :
    Continuous fun x : TrivialProd Z E => x.2 :=
  _root_.continuous_snd

theorem continuous_mk [TopologicalSpace Z] [TopologicalSpace E] {W : Type*} [TopologicalSpace W]
    {f : W → Z} {g : W → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w => ((f w, g w) : TrivialProd Z E) :=
  hf.prodMk hg

/-- The subset `Z × U`. -/
def cyl (Z : Type u) (U : Set E) : Set (TrivialProd Z E) := {x | x.2 ∈ U}

theorem smul_mem_cyl [MulAction G Z] {U : Set E} (g : G) (x : TrivialProd Z E)
    (hx : x ∈ cyl Z U) : g • x ∈ cyl Z U :=
  hx

theorem isOpen_cyl [TopologicalSpace Z] [TopologicalSpace E] {U : Set E} (hU : IsOpen U) :
    IsOpen (cyl Z U) :=
  hU.preimage _root_.continuous_snd

end TrivialProd

open GSpacePair TrivialProd

variable {G : Type u} [Group G] {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {E : Type} [TopologicalSpace E]

/-- The pair `(Z × U, Z × (U ∩ V))`. -/
def prodPair (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    (U V : Set E) : GSpacePair G :=
  ofSets (cyl Z U) (cyl Z V) (fun g => smul_mem_cyl g) (fun g => smul_mem_cyl g)

theorem norm_radial_mem {n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {x : Fin n → ℝ}
    (hx1 : ‖x‖ < 1) (hx2 : 2⁻¹ < ‖x‖) :
    ‖((1 - t) + t * (3 / 4 / ‖x‖)) • x‖ < 1 ∧ 2⁻¹ < ‖((1 - t) + t * (3 / 4 / ‖x‖)) • x‖ := by
  have hx : 0 < ‖x‖ := by linarith
  have h2 : 0 ≤ t * (3 / 4 / ‖x‖) := mul_nonneg h0 (by positivity)
  have h3 : ‖((1 - t) + t * (3 / 4 / ‖x‖)) • x‖ = (1 - t) * ‖x‖ + t * (3 / 4) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), add_mul, mul_assoc,
      div_mul_cancel₀ _ hx.ne']
  rw [h3]
  rcases eq_or_lt_of_le h1 with rfl | h
  · norm_num
  · constructor <;> nlinarith

namespace ExcisiveClass

variable {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)

include h𝒬

/-- Deformations of the second factor. -/
theorem prod_iff_of_deform {U A V : Set E} (hVU : V ⊆ U) (H : unitInterval × U → E)
    (hH : Continuous H) (h0 : ∀ x, H (0, x) = x.1) (hHU : ∀ t x, H (t, x) ∈ U)
    (hHA : ∀ t (x : U), x.1 ∈ A → H (t, x) ∈ A) (hHV : ∀ t (x : U), x.1 ∈ V → H (t, x) ∈ V)
    (h1 : ∀ x, H (1, x) ∈ V) :
    𝒬 (prodPair (G := G) Z V A) ↔ 𝒬 (prodPair (G := G) Z U A) := by
  refine h𝒬.iff_of_deform (fun x hx => hVU hx)
    (fun p => (p.2.1.1, H (p.1, ⟨p.2.1.2, p.2.2⟩))) ?_ (fun x => Prod.ext rfl (h0 _))
    (fun _ _ _ => rfl) (fun t x => hHU t _) (fun t x hx => hHA t _ hx) (fun t x hx => hHV t _ hx)
    fun x => h1 _
  have h2 : Continuous fun p : unitInterval × ↥(cyl Z U) => p.2.1 :=
    continuous_subtype_val.comp _root_.continuous_snd
  exact TrivialProd.continuous_mk (TrivialProd.continuous_fst.comp h2)
    (hH.comp (_root_.continuous_fst.prodMk
    ((TrivialProd.continuous_snd.comp h2).subtype_mk _)))

/-- Homeomorphic second factors. -/
theorem prod_iff_of_homeomorph {E' : Type} [TopologicalSpace E'] {U A : Set E} {U' A' : Set E'}
    (e : U ≃ₜ U') (heA : ∀ x : U, x.1 ∈ A ↔ (e x).1 ∈ A') :
    𝒬 (prodPair (G := G) Z U A) ↔ 𝒬 (prodPair (G := G) Z U' A') := by
  refine h𝒬.iff_of_homeomorph
    { toFun := fun x => ⟨(x.1.1, (e ⟨x.1.2, x.2⟩).1), (e ⟨x.1.2, x.2⟩).2⟩
      invFun := fun x => ⟨(x.1.1, (e.symm ⟨x.1.2, x.2⟩).1), (e.symm ⟨x.1.2, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl
        (congrArg Subtype.val (e.symm_apply_apply ⟨x.1.2, x.2⟩)))
      right_inv := fun x => Subtype.ext (Prod.ext rfl
        (congrArg Subtype.val (e.apply_symm_apply ⟨x.1.2, x.2⟩)))
      continuous_toFun := Continuous.subtype_mk (TrivialProd.continuous_mk
        (TrivialProd.continuous_fst.comp continuous_subtype_val)
          (continuous_subtype_val.comp (e.continuous.comp
          ((TrivialProd.continuous_snd.comp continuous_subtype_val).subtype_mk _)))) _
      continuous_invFun := Continuous.subtype_mk (TrivialProd.continuous_mk
        (TrivialProd.continuous_fst.comp continuous_subtype_val)
          (continuous_subtype_val.comp (e.symm.continuous.comp
          ((TrivialProd.continuous_snd.comp continuous_subtype_val).subtype_mk _)))) _ }
    (fun _ _ => rfl) fun x => heA ⟨x.1.2, x.2⟩

theorem prod_singleton (p : E) :
    𝒬 (prodPair (G := G) Z {p} ∅) ↔ 𝒬 (ofSets (univ : Set Z) ∅ (fun _ _ _ => trivial)
      fun _ _ hx => hx.elim) :=
  h𝒬.iff_of_homeomorph
    { toFun := fun x => ⟨x.1.1, trivial⟩
      invFun := fun z => ⟨(z.1, p), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Eq.symm x.2))
      right_inv := fun _ => rfl
      continuous_toFun := (TrivialProd.continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (TrivialProd.continuous_mk continuous_subtype_val continuous_const).subtype_mk _ }
    (fun _ _ => rfl) fun _ => Iff.rfl

section Linear

variable [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- `Z × U` belongs to the class if `(Z, ∅)` does and `U` is star-shaped. -/
theorem prod_starConvex (hZ : 𝒬 (ofSets (univ : Set Z) ∅ (fun _ _ _ => trivial)
      fun _ _ hx => hx.elim)) {U : Set E} {p : E} (hp : p ∈ U)
    (hU : ∀ x ∈ U, ∀ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • p ∈ U) :
    𝒬 (prodPair (G := G) Z U ∅) := by
  refine (h𝒬.prod_iff_of_deform (A := ∅) (V := {p}) (singleton_subset_iff.2 hp)
    (fun q => (1 - (q.1 : ℝ)) • (q.2 : E) + (q.1 : ℝ) • p) (by fun_prop) (fun x => ?_)
    (fun t x => hU _ x.2 t) (fun _ _ h => h.elim) (fun t x hx => ?_) fun x => ?_).1
    ((h𝒬.prod_singleton p).2 hZ)
  · simp
  · rw [mem_singleton_iff.1 hx, ← add_smul, sub_add_cancel, one_smul]
    rfl
  · simp

/-- The induction step for the complements of the origin: from `E` to `ℝ × E`. -/
theorem prod_compl_zero_step [T1Space E] (hZ : 𝒬 (ofSets (univ : Set Z) ∅
      (fun _ _ _ => trivial) fun _ _ hx => hx.elim))
    (hE : 𝒬 (prodPair (G := G) Z ({0}ᶜ : Set E) ∅)) :
    𝒬 (prodPair (G := G) Z ({0}ᶜ : Set (ℝ × E)) ∅) := by
  let U : Set (ℝ × E) := {x | x.1 ≤ 0 ∧ x.2 = 0}ᶜ
  let V : Set (ℝ × E) := {x | 0 ≤ x.1 ∧ x.2 = 0}ᶜ
  have hz : IsClosed {x : ℝ × E | x.2 = 0} := isClosed_singleton.preimage _root_.continuous_snd
  have hUo : IsOpen U :=
    ((isClosed_le _root_.continuous_fst continuous_const).inter hz).isOpen_compl
  have hVo : IsOpen V :=
    ((isClosed_le continuous_const _root_.continuous_fst).inter hz).isOpen_compl
  have hUV : U ∪ V = {0}ᶜ := by
    ext x
    simp only [U, V, mem_union, mem_compl_iff, mem_ofPred_eq, mem_singleton_iff, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro (h | h) ⟨h1, h2⟩
      exacts [h ⟨h1.le, h2⟩, h ⟨h1.ge, h2⟩]
    · intro h
      by_contra! h'
      exact h ⟨le_antisymm h'.1.1 h'.2.1, h'.1.2⟩
  have hI : U ∩ V = {x | x.2 ≠ 0} := by
    ext x
    simp only [U, V, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ h0
      rcases le_total x.1 0 with h | h
      exacts [h1 ⟨h, h0⟩, h2 ⟨h, h0⟩]
    · exact fun h => ⟨fun h' => h h'.2, fun h' => h h'.2⟩
  have hU : 𝒬 (prodPair (G := G) Z U ∅) := by
    refine h𝒬.prod_starConvex hZ (p := (1, 0)) (fun h => absurd h.1 (by norm_num)) ?_
    rintro ⟨s, e⟩ hx t ⟨h1, h2⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, add_zero] at h1 h2
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases smul_eq_zero.1 h2 with h | h
    · rw [h] at h1
      linarith
    · have hs : 0 < s := by
        by_contra hs
        exact hx ⟨not_lt.1 hs, h⟩
      have h3 : (t : ℝ) = 0 := by nlinarith
      rw [h3] at h1
      linarith
  have hV : 𝒬 (prodPair (G := G) Z V ∅) := by
    refine h𝒬.prod_starConvex hZ (p := (-1, 0)) (fun h => absurd h.1 (by norm_num)) ?_
    rintro ⟨s, e⟩ hx t ⟨h1, h2⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_zero, add_zero] at h1 h2
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases smul_eq_zero.1 h2 with h | h
    · rw [h] at h1
      linarith
    · have hs : s < 0 := by
        by_contra hs
        exact hx ⟨not_lt.1 hs, h⟩
      have h3 : (t : ℝ) = 0 := by nlinarith
      rw [h3] at h1
      linarith
  have hW : 𝒬 (prodPair (G := G) Z {x : ℝ × E | x.2 ≠ 0} ∅) := by
    refine (h𝒬.prod_iff_of_deform (A := ∅) (V := {x : ℝ × E | x.1 = 0 ∧ x.2 ≠ 0}) (fun x hx => hx.2)
      (fun q => ((1 - (q.1 : ℝ)) * (q.2.1 : ℝ × E).1, (q.2.1 : ℝ × E).2)) (by fun_prop)
      (fun x => by simp) (fun t x => x.2) (fun _ _ h => h.elim)
      (fun t x hx => ⟨by simp [hx.1], hx.2⟩) fun x => ⟨by simp, x.2⟩).1 ?_
    refine (h𝒬.prod_iff_of_homeomorph (U' := {x : ℝ × E | x.1 = 0 ∧ x.2 ≠ 0}) (A' := ∅)
      { toFun := fun x => ⟨(0, x.1), rfl, x.2⟩
        invFun := fun x => ⟨x.1.2, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext x.2.1.symm rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } fun _ => Iff.rfl).1 hE
  have key := h𝒬.union (hU := fun g => smul_mem_cyl g) (hV := fun g => smul_mem_cyl g)
    (hUV := fun g x hx => hx) (hI := fun g x hx => hx) (isOpen_cyl (Z := Z) hUo)
    (isOpen_cyl hVo) hU hV
    ((h𝒬.iff_of_homeomorph (Homeomorph.setCongr (congrArg (cyl Z) hI).symm) (fun _ _ => rfl)
      fun _ => Iff.rfl).1 hW)
  exact (h𝒬.iff_of_homeomorph (Homeomorph.setCongr (congrArg (cyl Z) hUV)) (fun _ _ => rfl)
      fun _ => Iff.rfl).1 key

/-- **The class contains `Z × (ℝⁿ ∖ 0)`** if it contains `(Z, ∅)`. -/
theorem prod_compl_zero (hZ : 𝒬 (ofSets (univ : Set Z) ∅ (fun _ _ _ => trivial)
      fun _ _ hx => hx.elim)) :
    ∀ n : ℕ, 𝒬 (prodPair (G := G) Z ({0}ᶜ : Set (Fin n → ℝ)) ∅)
  | 0 => h𝒬.of_subset fun x hx => hx (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  | n + 1 => by
    have h := h𝒬.prod_compl_zero_step hZ (prod_compl_zero hZ n)
    let e : ℝ × (Fin n → ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        continuous_toFun := Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ)
          _root_.continuous_fst _root_.continuous_snd
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ) }
    have h0 : e 0 = 0 := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    refine (h𝒬.prod_iff_of_homeomorph (e.subtype fun x => ?_) fun _ => Iff.rfl).1 h
    rw [mem_compl_iff, mem_compl_iff, mem_singleton_iff, mem_singleton_iff, ← h0,
      e.injective.eq_iff]

end Linear

/-- **The pair of the open disk and an open shell**, times `Z`, belongs to the class. -/
theorem prod_ball_shell (hZ : 𝒬 (ofSets (univ : Set Z) ∅ (fun _ _ _ => trivial)
      fun _ _ hx => hx.elim)) (n : ℕ) :
    𝒬 (prodPair (G := G) Z {x : Fin n → ℝ | ‖x‖ < 1} {x | 2⁻¹ < ‖x‖}) := by
  have hball : 𝒬 (prodPair (G := G) Z {x : Fin n → ℝ | ‖x‖ < 1} ∅) := by
    refine h𝒬.prod_starConvex hZ (p := 0) (by simp) fun x hx t => ?_
    have ht0 := t.2.1
    have ht1 := t.2.2
    rw [smul_zero, add_zero, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hx' : ‖x‖ < 1 := hx
    nlinarith [norm_nonneg x]
  have hshell : 𝒬 (prodPair (G := G) Z {x : Fin n → ℝ | ‖x‖ < 1 ∧ 2⁻¹ < ‖x‖} ∅) := by
    refine (h𝒬.prod_iff_of_deform (A := ∅) (U := ({0}ᶜ : Set (Fin n → ℝ))) (fun x hx => ?_)
      (fun q => ((1 - (q.1 : ℝ)) + q.1 * (3 / 4 / ‖(q.2 : Fin n → ℝ)‖)) • (q.2 : Fin n → ℝ))
      ?_ (fun x => by simp) (fun t x => ?_) (fun _ _ h => h.elim) (fun t x hx => ?_)
      fun x => ?_).2 (h𝒬.prod_compl_zero hZ n)
    · rintro rfl
      norm_num at hx
    · have h2 : Continuous fun q : unitInterval × ↥({0}ᶜ : Set (Fin n → ℝ)) =>
          (q.2 : Fin n → ℝ) := continuous_subtype_val.comp _root_.continuous_snd
      have h1 : Continuous fun q : unitInterval × ↥({0}ᶜ : Set (Fin n → ℝ)) => (q.1 : ℝ) :=
        continuous_subtype_val.comp _root_.continuous_fst
      exact ((continuous_const.sub h1).add (h1.mul (continuous_const.div h2.norm
        fun q => norm_ne_zero_iff.2 q.2.2))).smul h2
    · have hx := norm_pos_iff.2 (show (x : Fin n → ℝ) ≠ 0 from x.2)
      refine smul_ne_zero (ne_of_gt ?_) x.2
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [h]
        have : 0 < 3 / 4 / ‖(x : Fin n → ℝ)‖ := by positivity
        linarith
      · have : 0 ≤ (t : ℝ) * (3 / 4 / ‖(x : Fin n → ℝ)‖) := mul_nonneg t.2.1 (by positivity)
        linarith
    · exact norm_radial_mem t.2.1 t.2.2 hx.1 hx.2
    · have hx := norm_pos_iff.2 (show (x : Fin n → ℝ) ≠ 0 from x.2)
      have h1 : ‖(3 / 4 / ‖(x : Fin n → ℝ)‖) • (x : Fin n → ℝ)‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']
      simp only [Set.Icc.coe_one, sub_self, one_mul, zero_add]
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  exact (h𝒬.iff_congr_sub (A := cyl Z {x : Fin n → ℝ | ‖x‖ < 1 ∧ 2⁻¹ < ‖x‖})
    (hA := fun g => smul_mem_cyl g) fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩).1
    (h𝒬.pair_sets (fun x hx => hx.1) hshell hball)

end ExcisiveClass

end TopComb
