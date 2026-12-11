module

public import TopComb.Homotopy.Freudenthal.Product
public import TopComb.Homotopy.RelUpgrade
public import TopComb.Homotopy.CubeProd
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

@[expose] public section

/-!
# Realization for the product suspension (`FrOntoProdStmt`)

For local realization (`r = 2`): given `h : [-1,1]^q → ℝ^c − 0` and `Θ : [-1,1]^p × [-1,1]^q →
ℝ^{p+c} − 0` with `Θ = prodMap p h` on the boundary, find `h₁ : [-1,1]^q → ℝ^c − 0` with
`h₁ = h` on `∂[-1,1]^q` such that `Θ` and `prodMap p h₁` agree along the straight-line boundary
homotopy `t ↦ prodMap p ((1 − t) h + t h₁)`.

## Proof (slab form)

Work on the slab `I × P`, `P = [-1,1]^{p+q}` (`TopComb.Slab`), with `P ≅ [-1,1]^p × [-1,1]^q`
by `TopComb.FrProd.splitIso` (the inverse of `TopComb.finAppendIsometry`).
* `ζ₁ = stack Θ (prodMap h)`: bottom `Θ`, top and sides `prodMap h`.
* Freudenthal surjectivity (`exists_homotopic_prodMap`, the domain `[-1,1]^p × ([-1,1] × [-1,1]^q)`
  being the slab by `TopComb.FrProd.slabHomeo`): the reflection `ζ̄₁` is homotopic to
  `prodMap p H` for some `H` on `∂([-1,1] × [-1,1]^q)`.
* RD (`TopComb.Slab.exists_homotopic_stack`): `H` is homotopic to a stack `h ∪ h₁ ∪ h`, and the
  straight line `K(t, s) = (1 − t) h s + t h₁ s` restricts to that stack. Since `prodMap p`
  respects homotopy (`homotopic_prodMap`), `ζ₂ := prodMap p K` on the slab boundary is homotopic to
  `ζ̄₁`, and both are `prodMap h` on the bottom face.
* Free → rel the bottom face: `TopComb.Slab.relUpgradeStmt`. Then GL
  (`TopComb.Slab.extends_glue_of_homotopic`) extends `glue ζ₁ ζ₂` over the slab.
* `glue ζ₁ ζ₂` is a reparametrization of the goal map `ζ` (bottom `Θ`, top `prodMap h₁`, sides
  `prodMap ((1 − t) h + t h₁)`), so `ζ` extends too (`TopComb.Slab.extends_of_homotopic`); the
  extension is the agreement homotopy.

`q = 0` is direct (`h₁ = h`; the goal map is null for dimension reasons, or `p = q = 0` and it is a
path).
-/

noncomputable section

namespace TopComb.FrProd

open Metric Set ContinuousMap Module TauCeti TopComb.Slab
open scoped unitInterval

/-! ### `E − 0` is simply connected for `dim E ≥ 3` -/

/-- `E − 0` is homotopy equivalent to its unit sphere. -/
def punctHomotopyEquiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Punct E ≃ₕ sphere (0 : E) 1 where
  toFun := normalize (ContinuousLinearEquiv.refl ℝ E)
  invFun := incl (ContinuousLinearEquiv.refl ℝ E)
  left_inv := incl_comp_normalize_homotopic _
  right_inv := by
    rw [normalize_comp_incl]

theorem simplyConnectedSpace_punct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 < finrank ℝ E) : SimplyConnectedSpace (Punct E) := by
  have : SimplyConnectedSpace (sphere (0 : E) 1) :=
    simplyConnectedSpace_sphere (by rw [← Module.finrank_eq_rank]; exact_mod_cast hE) 0
      zero_le_one
  exact (punctHomotopyEquiv E).simplyConnectedSpace

/-! ### Isometries -/

section Iso

/-- **The cube adapter** `ℝ^{p+q} ≃ ℝ^p × ℝ^q` (sup norms): the inverse of
`TopComb.finAppendIsometry`. -/
def splitIso (p q : ℕ) : (Fin (p + q) → ℝ) ≃ₗᵢ[ℝ] (Fin p → ℝ) × (Fin q → ℝ) :=
  (finAppendIsometry p q).symm

/-- `ℝ × (A × B) ≃ A × (ℝ × B)` (sup norms). -/
def rotIso (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] : (ℝ × (A × B)) ≃ₗᵢ[ℝ] A × (ℝ × B) where
  toFun z := (z.2.1, (z.1, z.2.2))
  invFun w := (w.2.1, (w.1, w.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' z := by
    change max ‖z.2.1‖ (max ‖z.1‖ ‖z.2.2‖) = max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
    exact max_left_comm _ _ _

end Iso

/-! ### The slab boundary is the unit sphere of `ℝ × E` -/

section SlabHomeo

variable {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem max_eq_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (h : x = 1 ∨ y = 1) : max x y = 1 :=
  le_antisymm (max_le hx hy) (h.elim (fun h => h ▸ le_max_left _ _) fun h => h ▸ le_max_right _ _)

omit [NormedSpace ℝ E] in
theorem sphere_prod_cases {z : ℝ × E} (hz : z ∈ sphere (0 : ℝ × E) 1) :
    |z.1| ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ (|z.1| = 1 ∨ ‖z.2‖ = 1) := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] at hz
  refine ⟨hz ▸ le_max_left _ _, hz ▸ le_max_right _ _, ?_⟩
  rcases max_choice |z.1| ‖z.2‖ with h | h <;> rw [h] at hz
  · exact Or.inl hz
  · exact Or.inr hz

theorem mem_Bd_iff {q : I × C k} :
    q ∈ Bd k ↔ (q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1 ∨ ‖(q.2 : Fin k → ℝ)‖ = 1 := by
  simp only [Bd, mem_ofPred_eq, bdA, mem_preimage, CubeBd, mem_sphere_zero_iff_norm]
  exact or_congr Subtype.ext_iff (or_congr Subtype.ext_iff Iff.rfl)

theorem norm_le_one (c : C k) : ‖(c : Fin k → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 c.2

/-- **The slab boundary `∂(I × [-1,1]^k)` is the unit sphere of `ℝ × E`** for an isometry
`e : ℝ^k ≃ E`, by `(t, c) ↦ (2t − 1, e c)`. -/
def slabHomeo (e : (Fin k → ℝ) ≃ₗᵢ[ℝ] E) : Bd k ≃ₜ sphere (0 : ℝ × E) 1 where
  toFun q := ⟨(2 * (q.1.1 : ℝ) - 1, e q.1.2), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs]
    have ht := q.1.1.2
    refine max_eq_one (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (norm_le_one _) ?_
    rcases mem_Bd_iff.1 q.2 with h | h | h
    · left; rw [h]; norm_num
    · left; rw [h]; norm_num
    · exact Or.inr h⟩
  invFun z := ⟨(Set.projIcc 0 1 zero_le_one ((z.1.1 + 1) / 2), ⟨e.symm z.1.2, by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact (sphere_prod_cases z.2).2.1⟩), by
    obtain ⟨h1, -, h3⟩ := sphere_prod_cases z.2
    rw [mem_Bd_iff]
    rcases h3 with h3 | h3
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h4 | h4
      · right; left
        simp [h4]
      · left
        simp [h4]
    · right; right
      simpa using h3⟩
  left_inv q := by
    have ht := q.1.1.2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp only
      rw [show (2 * (q.1.1 : ℝ) - 1 + 1) / 2 = q.1.1 by ring, Set.projIcc_of_mem _ ht]
    · simp
  right_inv z := by
    obtain ⟨h1, -, -⟩ := sphere_prod_cases z.2
    rw [abs_le] at h1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp only
      rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      ring
    · simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _
    · exact continuous_projIcc.comp (by fun_prop)
    · fun_prop

theorem coe_slabHomeo (e : (Fin k → ℝ) ≃ₗᵢ[ℝ] E) (q : Bd k) :
    (slabHomeo e q : ℝ × E) = (2 * (q.1.1 : ℝ) - 1, e q.1.2) := rfl

end SlabHomeo

/-! ### Unbundled agreement -/

/-- `AgreeAlong Z A B β`: there is a homotopy `G` from `A` to `B` on the closed unit ball of `E`,
with values in `Z`, whose restriction to the unit sphere at time `t` is `β t` (the unbundled form;
literally `TopComb.MW.R2.AgreeAlong`). -/
def AgreeAlong {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]
    (Z : Set T) (A B : E → T) (β : ℝ → E → T) : Prop :=
  ∃ G : ℝ → E → T,
    ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (closedBall 0 1) Z) ∧
    EqOn (G 0) A (closedBall 0 1) ∧ EqOn (G 1) B (closedBall 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, EqOn (G t) (β t) (sphere 0 1)

/-! ### The data of the realization problem -/

section Core

variable {p q c : ℕ}

theorem sphere_prod_cases' {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {z : A × B} (hz : z ∈ sphere (0 : A × B) 1) : ‖z.1‖ = 1 ∨ ‖z.2‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hz
  rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] at hz
  · exact Or.inl hz
  · exact Or.inr hz

theorem snd_mem_closedBall {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {z : A × B} (hz : z ∈ closedBall (0 : A × B) 1) : z.2 ∈ closedBall (0 : B) 1 := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  exact (norm_snd_le z).trans hz

theorem splitIso_mem_closedBall (x : C (p + q)) :
    splitIso p q (x : Fin (p + q) → ℝ) ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 := by
  rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  exact norm_le_one x

theorem splitIso_mem_sphere {x : C (p + q)} (hx : ‖(x : Fin (p + q) → ℝ)‖ = 1) :
    splitIso p q (x : Fin (p + q) → ℝ) ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact hx

/-- The data of the realization problem, with continuous (globally defined) maps. -/
structure Data (p q c : ℕ) where
  /-- the map `h : [-1,1]^q → ℝ^c − 0` -/
  h : (Fin q → ℝ) → Fin c → ℝ
  hc : Continuous h
  hne : ∀ s ∈ Cube q, h s ≠ 0
  /-- the map `Θ` on the product cube, `= prodMap h` on the boundary -/
  Θ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ)
  hΘc : Continuous Θ
  hΘne : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, Θ z ≠ 0
  hΘe : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, Θ z = prodMap p h z

/-- A candidate `h₁ : [-1,1]^q → ℝ^c − 0` with `h₁ = h` on the boundary. -/
structure Cand (D : Data p q c) where
  /-- the new map -/
  h₁ : (Fin q → ℝ) → Fin c → ℝ
  hc₁ : Continuous h₁
  hne₁ : ∀ s ∈ Cube q, h₁ s ≠ 0
  hb : ∀ s ∈ CubeBd q, h₁ s = D.h s

variable (D : Data p q c) (E : Cand D)

theorem lin_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Fin q → ℝ} (hs : s ∈ Cube q)
    (h01 : t = 0 ∨ t = 1 ∨ s ∈ CubeBd q) : (1 - t) • D.h s + t • E.h₁ s ≠ 0 := by
  rcases h01 with rfl | rfl | hb
  · simpa using D.hne s hs
  · simpa using E.hne₁ s hs
  · rw [E.hb s hb, ← add_smul, sub_add_cancel, one_smul]
    exact D.hne s hs

/-- The straight-line family `t ↦ prodMap p ((1 − t) h + t h₁)`. -/
def interp (t : ℝ) : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
  prodMap p (fun s => (1 - t) • D.h s + t • E.h₁ s)

theorem continuous_interp :
    Continuous fun x : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => interp D E x.1 x.2 := by
  have := D.hc
  have := E.hc₁
  unfold interp FrProd.prodMap
  fun_prop

theorem interp_zero : interp D E 0 = prodMap p D.h := by
  funext z
  simp [interp, FrProd.prodMap]

theorem interp_one : interp D E 1 = prodMap p E.h₁ := by
  funext z
  simp [interp, FrProd.prodMap]

theorem interp_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : (Fin p → ℝ) × (Fin q → ℝ)}
    (hz : z ∈ closedBall 0 1) (h01 : t = 0 ∨ t = 1 ∨ z ∈ sphere 0 1) : interp D E t z ≠ 0 := by
  intro h0
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [interp, FrProd.prodMap, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
  have hz2 := snd_mem_closedBall hz
  rcases h01 with h01 | h01 | hs
  · exact lin_ne_zero D E ht hz2 (Or.inl h01) h2
  · exact lin_ne_zero D E ht hz2 (Or.inr (Or.inl h01)) h2
  · rcases sphere_prod_cases' hs with h3 | h3
    · rw [h1, norm_zero] at h3
      exact zero_ne_one h3
    · exact lin_ne_zero D E ht hz2 (Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 h3))) h2

/-- **The goal map** on the slab boundary: `Θ` at the bottom, `prodMap ((1 − t) h + t h₁)` at
time `t` on the top and the sides. -/
def zetaGoal : C(Bd (p + q), Punct ((Fin p → ℝ) × (Fin c → ℝ))) where
  toFun x := ⟨if (x.1.1 : ℝ) = 0 then D.Θ (splitIso p q x.1.2) else
      interp D E x.1.1 (splitIso p q x.1.2), by
    split_ifs with h0
    · exact D.hΘne _ (splitIso_mem_closedBall _)
    · refine interp_ne_zero D E x.1.1.2 (splitIso_mem_closedBall _) ?_
      rcases mem_Bd_iff.1 x.2 with h | h | h
      · exact absurd h h0
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (splitIso_mem_sphere h))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ]
    have hcov : (univ : Set (Bd (p + q))) =
        {x | (x.1.1 : ℝ) = 0} ∪ {x | (x.1.1 : ℝ) = 1 ∨ ‖(x.1.2 : Fin (p + q) → ℝ)‖ = 1} := by
      ext x
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      rcases mem_Bd_iff.1 x.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const))
    · refine (D.hΘc.comp ((splitIso p q).continuous.comp
        (show Continuous fun x : Bd (p + q) => (x.1.2 : Fin (p + q) → ℝ) by fun_prop))).continuousOn.congr
        fun x hx => ?_
      simp only [mem_ofPred_eq] at hx
      simp only [Function.comp_apply, ite_eq_left hx]
    · refine ((continuous_interp D E).comp (show Continuous fun x : Bd (p + q) =>
        ((x.1.1 : ℝ), splitIso p q (x.1.2 : Fin (p + q) → ℝ)) by fun_prop)).continuousOn.congr
        fun x hx => ?_
      simp only [Function.comp_apply]
      split_ifs with h0
      · rcases hx with h1 | h1
        · rw [h0] at h1
          exact absurd h1 zero_ne_one
        · rw [h0, interp_zero, D.hΘe _ (splitIso_mem_sphere h1)]
      · rfl

theorem coe_zetaGoal (x : Bd (p + q)) : (zetaGoal D E x : (Fin p → ℝ) × (Fin c → ℝ)) =
    if (x.1.1 : ℝ) = 0 then D.Θ (splitIso p q x.1.2) else
      interp D E x.1.1 (splitIso p q x.1.2) := rfl

end Core

/-! ### The slab maps -/

section Slab

variable {p q c : ℕ} (D : Data p q c) (E : Cand D)

/-- `Θ` on the cube `P = [-1,1]^{p+q}`. -/
def ΘC : C(C (p + q), Punct ((Fin p → ℝ) × (Fin c → ℝ))) where
  toFun x := ⟨D.Θ (splitIso p q x), D.hΘne _ (splitIso_mem_closedBall x)⟩
  continuous_toFun := Continuous.subtype_mk (D.hΘc.comp ((splitIso p q).continuous.comp
    continuous_subtype_val)) _

theorem continuous_prodMap_h : Continuous (prodMap p D.h) := by
  have := D.hc
  unfold FrProd.prodMap
  fun_prop

theorem prodMap_h_ne_zero (x : C (p + q)) : prodMap p D.h (splitIso p q x) ≠ 0 := fun h0 =>
  D.hne _ (snd_mem_closedBall (splitIso_mem_closedBall x)) (congrArg Prod.snd h0)

/-- `prodMap p h` on the cube `P`. -/
def PC : C(C (p + q), Punct ((Fin p → ℝ) × (Fin c → ℝ))) where
  toFun x := ⟨prodMap p D.h (splitIso p q x), prodMap_h_ne_zero D x⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_prodMap_h D).comp
    ((splitIso p q).continuous.comp continuous_subtype_val)) _

theorem PC_eq_ΘC (u : C (p + q)) (hu : u ∈ bdA (p + q)) : PC D u = ΘC D u :=
  Subtype.ext (D.hΘe _ (splitIso_mem_sphere (mem_sphere_zero_iff_norm.1 hu))).symm

/-- `ζ₁`: `Θ` at the bottom, `prodMap h` on the top and the sides. -/
def zeta1 : C(Bd (p + q), Punct ((Fin p → ℝ) × (Fin c → ℝ))) :=
  stack (ΘC D) (PC D) (PC_eq_ΘC D)

/-- The straight line from `h` to `h₁`, on `[-1,1] × [-1,1]^q` (`t = (τ + 1)/2`). -/
def Kp (w : ℝ × (Fin q → ℝ)) : Fin c → ℝ :=
  (1 - (w.1 + 1) / 2) • D.h w.2 + ((w.1 + 1) / 2) • E.h₁ w.2

theorem adm_Kp : Adm (Kp D E) where
  cont := by
    have := D.hc
    have := E.hc₁
    unfold Kp
    exact Continuous.continuousOn (by fun_prop)
  ne_zero w hw := by
    obtain ⟨h1, h2, h3⟩ := sphere_prod_cases hw
    rw [abs_le] at h1
    refine lin_ne_zero D E ⟨by linarith, by linarith⟩ (mem_closedBall_zero_iff.2 h2) ?_
    rcases h3 with h3 | h3
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h4 | h4
      · right; left; rw [h4]; norm_num
      · left; rw [h4]; norm_num
    · exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 h3))

/-- The slab boundary as the unit sphere of `ℝ^p × (ℝ × ℝ^q)`. -/
def θ (p q : ℕ) : Bd (p + q) ≃ₜ sphere (0 : (Fin p → ℝ) × (ℝ × (Fin q → ℝ))) 1 :=
  (slabHomeo (splitIso p q)).trans (sphereIso (rotIso (Fin p → ℝ) (Fin q → ℝ)))

/-- `ζ₂ = prodMap p K` on the slab boundary. -/
def zeta2 : C(Bd (p + q), Punct ((Fin p → ℝ) × (Fin c → ℝ))) :=
  (bd (prodMap p (Kp D E)) ((adm_Kp D E).prodMap p)).comp (θ p q : C(Bd (p + q), _))

theorem coe_zeta2 (x : Bd (p + q)) : (zeta2 D E x : (Fin p → ℝ) × (Fin c → ℝ)) =
    interp D E x.1.1 (splitIso p q x.1.2) := by
  change (-(splitIso p q x.1.2).1, Kp D E (2 * (x.1.1 : ℝ) - 1, (splitIso p q x.1.2).2)) = _
  simp only [Kp, interp, FrProd.prodMap]
  rw [show (2 * (x.1.1 : ℝ) - 1 + 1) / 2 = x.1.1 by ring]

theorem zeta2_of_zero (x : Bd (p + q)) (hx : (x.1.1 : ℝ) = 0) : zeta2 D E x = PC D x.1.2 :=
  Subtype.ext (by rw [coe_zeta2, hx, interp_zero]; rfl)

theorem zeta1_one (u : C (p + q)) (hu : ((1 : I), u) ∈ Bd (p + q)) :
    zeta1 D ⟨((1 : I), u), hu⟩ = PC D u := by
  simp [zeta1, stack]

/-- The reparametrization `t ↦ max 0 ((1 + s) t − s)` of the slab boundary. -/
def reparam (y : I × Bd (p + q)) : Bd (p + q) :=
  ⟨(⟨max 0 ((1 + (y.1 : ℝ)) * y.2.1.1 - y.1), le_max_left _ _, max_le zero_le_one (by
      nlinarith [y.1.2.1, y.1.2.2, y.2.1.1.2.1, y.2.1.1.2.2])⟩, y.2.1.2), by
    rw [mem_Bd_iff]
    rcases mem_Bd_iff.1 y.2.2 with h | h | h
    · left
      simp only [h, mul_zero, zero_sub]
      exact max_eq_left (by linarith [y.1.2.1])
    · right; left
      simp only [h, mul_one, add_sub_cancel_right]
      exact max_eq_right zero_le_one
    · exact Or.inr (Or.inr h)⟩

theorem continuous_reparam : Continuous (reparam (p := p) (q := q)) := by
  unfold reparam
  fun_prop

/-- `glue ζ₁ ζ₂` is the goal map reparametrized by `t ↦ max 0 (2t − 1)`. -/
theorem zetaGoal_reparam_one (hr : RimAgree (zeta1 D) (zeta2 D E)) (x : Bd (p + q)) :
    zetaGoal D E (reparam (1, x)) = glue (zeta1 D) (zeta2 D E) hr x := by
  apply Subtype.ext
  set t : ℝ := (x.1.1 : ℝ) with ht
  have hre : ((reparam (1, x)).1.1 : ℝ) = max 0 (2 * t - 1) := by
    change max 0 ((1 + ((1 : I) : ℝ)) * t - ((1 : I) : ℝ)) = _
    rw [show ((1 : I) : ℝ) = 1 from rfl]
    congr 1
    ring
  have hre2 : (reparam (1, x)).1.2 = x.1.2 := rfl
  rw [coe_zetaGoal, hre, hre2]
  change _ = ((if t ≤ 1 / 2 then zeta1 D (lowerPt x) else zeta2 D E (upperPt x) :
    Punct ((Fin p → ℝ) × (Fin c → ℝ))) : (Fin p → ℝ) × (Fin c → ℝ))
  by_cases hle : t ≤ 1 / 2
  · have h0 : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
    simp only [h0, hle, ↓reduceIte]
    change _ = ((if (lowerPt x).1.1 = 1 then PC D x.1.2 else ΘC D x.1.2 :
      Punct ((Fin p → ℝ) × (Fin c → ℝ))) : (Fin p → ℝ) × (Fin c → ℝ))
    by_cases h3 : (lowerPt x).1.1 = 1
    · have h4 : t = 1 / 2 := by
        have h5 : min (2 * t) 1 = 1 := congrArg Subtype.val h3
        by_contra h6
        rw [min_eq_left (by linarith [lt_of_le_of_ne hle h6])] at h5
        linarith [lt_of_le_of_ne hle h6]
      simp only [h3, ↓reduceIte]
      rw [PC_eq_ΘC D _ (mem_bdA_of_half h4)]
      rfl
    · simp only [h3, ↓reduceIte]
      rfl
  · have h0 : max 0 (2 * t - 1) = 2 * t - 1 := max_eq_right (by linarith)
    have h0' : 2 * t - 1 ≠ 0 := by linarith
    simp only [h0, h0', hle, ↓reduceIte]
    rw [coe_zeta2]
    congr 1
    change 2 * t - 1 = max (2 * t - 1) 0
    exact (max_eq_left (by linarith)).symm

end Slab

/-! ### Choice of `h₁` and the extension of the goal map -/

section Main

variable {p q c : ℕ}

theorem finrank_real_prod (q : ℕ) : finrank ℝ (ℝ × (Fin q → ℝ)) = q + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  ring

/-- Constant maps extend over the slab. -/
theorem extends_const {k : ℕ} {Z : Type*} [TopologicalSpace Z] (z : Z) :
    Extends (ContinuousMap.const (Bd k) z) :=
  ⟨ContinuousMap.const _ z, fun _ => rfl⟩

/-- **Realization on the slab** (`q ≥ 1`): there is an `h₁` for which the goal map
extends over the slab. -/
theorem exists_cand_extends (hq1 : 1 ≤ q) (hc : 3 ≤ c) (hq : q + 3 ≤ 2 * c) (D : Data p q c) :
    ∃ E : Cand D, Extends (zetaGoal D E) := by
  -- Freudenthal surjectivity: `ζ̄₁ ≃ prodMap p H`
  set f := (reflect (zeta1 D)).comp ((θ p q).symm :
    C(sphere (0 : (Fin p → ℝ) × (ℝ × (Fin q → ℝ))) 1, Bd (p + q))) with hfdef
  obtain ⟨H, hH, HH⟩ := exists_homotopic_prodMap (V := ℝ × (Fin q → ℝ)) (W := Fin c → ℝ)
    (a := q - 1) (b := c - 1) (by rw [finrank_real_prod]; omega)
    (by rw [Module.finrank_fin_fun]; omega) (by omega) (by omega) p f
  -- RD: `H ≃ stack h h₁`
  have : PathConnectedSpace (Punct (Fin c → ℝ)) :=
    pathConnectedSpace_punct _ (by rw [Module.finrank_fin_fun]; omega)
  let hC : C(C q, Punct (Fin c → ℝ)) :=
    ⟨fun s => ⟨D.h s, D.hne _ s.2⟩, Continuous.subtype_mk (D.hc.comp continuous_subtype_val) _⟩
  let θq := slabHomeo (LinearIsometryEquiv.refl ℝ (Fin q → ℝ))
  obtain ⟨h₁C, hh₁, Hκ⟩ := exists_homotopic_stack hC ((bd H hH).comp (θq : C(Bd q, _)))
  have hret : ∀ s : C q, (⟨ballRetract (s : Fin q → ℝ), ballRetract_mem _⟩ : C q) = s :=
    fun s => Subtype.ext (ballRetract_of_mem s.2)
  let E : Cand D :=
    { h₁ := fun s => (h₁C ⟨ballRetract s, ballRetract_mem s⟩ : Fin c → ℝ)
      hc₁ := continuous_subtype_val.comp (h₁C.continuous.comp
        (continuous_ballRetract.subtype_mk _))
      hne₁ := fun s _ => coe_ne_zero _
      hb := fun s hs => by
        have h1 := hret ⟨s, sphere_subset_closedBall hs⟩
        change ((h₁C ⟨ballRetract s, ballRetract_mem s⟩ : Punct (Fin c → ℝ)) : Fin c → ℝ) = _
        rw [show (⟨ballRetract s, ballRetract_mem s⟩ : C q) = ⟨s, sphere_subset_closedBall hs⟩
          from h1, hh₁ _ hs]
        rfl }
  refine ⟨E, ?_⟩
  -- the straight line restricts to the stack
  have hA : (bd (Kp D E) (adm_Kp D E)).comp (θq : C(Bd q, _)) = stack hC h₁C hh₁ := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    change Kp D E (2 * (x.1.1 : ℝ) - 1, (x.1.2 : Fin q → ℝ)) =
      ((if x.1.1 = 1 then h₁C x.1.2 else hC x.1.2 : Punct (Fin c → ℝ)) : Fin c → ℝ)
    simp only [Kp]
    rw [show (2 * (x.1.1 : ℝ) - 1 + 1) / 2 = x.1.1 by ring]
    change (1 - (x.1.1 : ℝ)) • D.h x.1.2 +
      (x.1.1 : ℝ) • ((h₁C ⟨ballRetract (x.1.2 : Fin q → ℝ), ballRetract_mem _⟩ :
        Punct (Fin c → ℝ)) : Fin c → ℝ) = _
    rw [hret]
    by_cases h1 : x.1.1 = 1
    · simp only [h1, ↓reduceIte]
      rw [show ((1 : I) : ℝ) = 1 from rfl]
      simp
    · simp only [h1, ↓reduceIte]
      rcases mem_Bd_iff.1 x.2 with h0 | h0 | h0
      · rw [h0]
        simp [hC]
      · exact absurd (Subtype.ext h0) h1
      · have := E.hb _ (mem_sphere_zero_iff_norm.2 h0)
        change ((h₁C ⟨ballRetract (x.1.2 : Fin q → ℝ), ballRetract_mem _⟩ :
          Punct (Fin c → ℝ)) : Fin c → ℝ) = D.h x.1.2 at this
        rw [hret] at this
        rw [this, ← add_smul, sub_add_cancel, one_smul]
        rfl
  have hKH : (bd (Kp D E) (adm_Kp D E)).Homotopic (bd H hH) :=
    (homotopic_comp_homeomorph_iff θq).1 (hA ▸ Hκ.symm)
  -- `ζ₂ ≃ ζ̄₁`
  have hζ₂ : (zeta2 D E).Homotopic (reflect (zeta1 D)) := by
    have h1 := (homotopic_prodMap (a := q) (b := c - 1) (finrank_real_prod q)
      (by rw [Module.finrank_fin_fun]; omega) p (adm_Kp D E) hH hKH).trans HH
    have h2 := h1.comp (Homotopic.refl (θ p q : C(Bd (p + q), _)))
    have hf : f.comp (θ p q : C(Bd (p + q), _)) = reflect (zeta1 D) := by
      refine ContinuousMap.ext fun x => ?_
      change reflect (zeta1 D) ((θ p q).symm (θ p q x)) = _
      rw [Homeomorph.symm_apply_apply]
    rwa [hf] at h2
  -- free → rel the bottom face (`RelUpgradeStmt`)
  have hbot : ∀ x : Bd (p + q), x.1.1 = 0 → zeta2 D E x = reflect (zeta1 D) x := by
    intro x hx
    rw [zeta2_of_zero D E x (by rw [hx]; rfl)]
    change _ = ((if unitInterval.symm x.1.1 = 1 then PC D x.1.2 else ΘC D x.1.2 :
      Punct ((Fin p → ℝ) × (Fin c → ℝ))))
    rw [hx, unitInterval.symm_zero]
    simp
  have hsc := simplyConnectedSpace_punct ((Fin p → ℝ) × (Fin c → ℝ))
    (by rw [finrank_prod_fin, Module.finrank_fin_fun]; omega)
  obtain ⟨Hr⟩ := relUpgradeStmt (p + q) _ hsc (zeta2 D E) (reflect (zeta1 D)) hbot hζ₂
  -- GL
  have hrim : RimAgree (zeta1 D) (zeta2 D E) := fun u _ =>
    (zeta1_one D u _).trans (zeta2_of_zero D E ⟨((0 : I), u), Or.inl rfl⟩ rfl).symm
  have hglue := extends_glue_of_homotopic hrim Hr
  -- the goal map is a reparametrization of the glued map
  refine extends_of_homotopic ⟨?_⟩ hglue
  exact
    { toFun := fun y => zetaGoal D E (reparam y)
      continuous_toFun := (zetaGoal D E).continuous.comp continuous_reparam
      map_zero_left := fun x => by
        congr 1
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change max 0 ((1 + ((0 : I) : ℝ)) * x.1.1 - ((0 : I) : ℝ)) = x.1.1
        rw [show ((0 : I) : ℝ) = 0 from rfl]
        simpa using x.1.1.2.1
      map_one_left := fun x => zetaGoal_reparam_one D E hrim x }

/-- `q = 0`: take `h₁ = h`; the goal map is a path (`p = 0`) or null for dimension reasons. -/
theorem exists_cand_extends_zero (hc : 2 ≤ c) (D : Data p 0 c) :
    ∃ E : Cand D, Extends (zetaGoal D E) := by
  let E : Cand D := ⟨D.h, D.hc, D.hne, fun _ _ => rfl⟩
  refine ⟨E, ?_⟩
  have : PathConnectedSpace (Punct ((Fin p → ℝ) × (Fin c → ℝ))) :=
    pathConnectedSpace_punct _ (by rw [finrank_prod_fin, Module.finrank_fin_fun]; omega)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · let c₀ : C (0 + 0) := ⟨0, mem_closedBall_self zero_le_one⟩
    let x₀ : Bd (0 + 0) := ⟨((0 : I), c₀), Or.inl rfl⟩
    let x₁ : Bd (0 + 0) := ⟨((1 : I), c₀), Or.inr (Or.inl rfl)⟩
    let γ := PathConnectedSpace.somePath (zetaGoal D E x₀) (zetaGoal D E x₁)
    refine ⟨⟨fun y => γ y.1, by fun_prop⟩, fun x => ?_⟩
    have hx2 : x.1.2 = c₀ := Subtype.ext (funext fun i => (show Fin 0 from i).elim0)
    rcases mem_Bd_iff.1 x.2 with h | h | h
    · have hx : x = x₀ := Subtype.ext (Prod.ext (Subtype.ext h) hx2)
      subst hx
      exact γ.source
    · have hx : x = x₁ := Subtype.ext (Prod.ext (Subtype.ext h) hx2)
      subst hx
      exact γ.target
    · exfalso
      rw [show (x.1.2 : Fin (0 + 0) → ℝ) = 0 from funext fun i => (show Fin 0 from i).elim0,
        norm_zero] at h
      exact zero_ne_one h
  · let θ' := slabHomeo (splitIso p 0)
    let F := (zetaGoal D E).comp (θ'.symm :
      C(sphere (0 : ℝ × ((Fin p → ℝ) × (Fin 0 → ℝ))) 1, Bd (p + 0)))
    let L := ContinuousLinearEquiv.refl ℝ ((Fin p → ℝ) × (Fin c → ℝ))
    have hg : ((normalize L).comp F).Nullhomotopic :=
      nullhomotopic_sphere_of_lt (n := p) (m := p + c - 1) hp (by omega)
        (by rw [Module.finrank_prod, Module.finrank_self, finrank_prod_fin,
          Module.finrank_fin_fun]; ring)
        (by rw [finrank_prod_fin, Module.finrank_fin_fun]; omega) _
    have hF : F.Nullhomotopic := by
      obtain ⟨y, hy⟩ := hg.comp_right (incl L)
      refine ⟨y, Homotopic.trans ?_ hy⟩
      have := ((incl_comp_normalize_homotopic L).comp (Homotopic.refl F)).symm
      rwa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at this
    have hZ : zetaGoal D E = F.comp (θ' : C(Bd (p + 0), _)) := by
      refine ContinuousMap.ext fun x => ?_
      change _ = zetaGoal D E (θ'.symm (θ' x))
      rw [Homeomorph.symm_apply_apply]
    have hnull : (zetaGoal D E).Nullhomotopic := by
      rw [hZ]
      exact hF.comp_left _
    obtain ⟨y, hy⟩ := hnull
    exact extends_of_homotopic hy (extends_const y)

end Main

/-! ### Realization in cube form (`FrOntoProdStmt`) -/

/-- **`FrOntoProdStmt`, homotopy-library form** (Freudenthal surjectivity): for `c ≥ 3` and
`q + 3 ≤ 2c`, let `h : [-1,1]^q → ℝ^c − 0` and `Θ : [-1,1]^p × [-1,1]^q → ℝ^{p+c} − 0` be
continuous with `Θ = prodMap p h` on the boundary. Then there is `h₁ : [-1,1]^q → ℝ^c − 0`,
`h₁ = h` on `∂[-1,1]^q`, such that `Θ` and `prodMap p h₁` agree along the straight-line homotopy
`t ↦ prodMap p ((1 − t) h + t h₁)`. -/
theorem frOntoProd (p q c : ℕ) (hc : 3 ≤ c) (hq : q + 3 ≤ 2 * c)
    (h : (Fin q → ℝ) → Fin c → ℝ) (hcont : ContinuousOn h (Cube q))
    (hmaps : MapsTo h (Cube q) {0}ᶜ)
    (Θ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ))
    (hΘc : ContinuousOn Θ (closedBall 0 1)) (hΘm : MapsTo Θ (closedBall 0 1) {0}ᶜ)
    (hΘe : EqOn Θ (prodMap p h) (sphere 0 1)) :
    ∃ h₁ : (Fin q → ℝ) → Fin c → ℝ,
      ContinuousOn h₁ (Cube q) ∧ MapsTo h₁ (Cube q) {0}ᶜ ∧ EqOn h₁ h (CubeBd q) ∧
      AgreeAlong {0}ᶜ Θ (prodMap p h₁)
        (fun t => prodMap p (fun s => (1 - t) • h s + t • h₁ s)) := by
  -- continuous versions of `h` and `Θ`
  let D : Data p q c :=
    { h := fun s => h (ballRetract s)
      hc := hcont.comp_continuous continuous_ballRetract ballRetract_mem
      hne := fun s hs => by
        rw [ballRetract_of_mem hs]
        exact hmaps hs
      Θ := fun z => Θ (ballRetract z)
      hΘc := hΘc.comp_continuous continuous_ballRetract ballRetract_mem
      hΘne := fun z hz => by
        rw [ballRetract_of_mem hz]
        exact hΘm hz
      hΘe := fun z hz => by
        change Θ (ballRetract z) = (-z.1, h (ballRetract z.2))
        rw [ballRetract_of_mem (sphere_subset_closedBall hz), hΘe hz,
          ballRetract_of_mem (snd_mem_closedBall (sphere_subset_closedBall hz))]
        rfl }
  have hDh : ∀ s ∈ Cube q, D.h s = h s := fun s hs => by
    change h (ballRetract s) = h s
    rw [ballRetract_of_mem hs]
  have hDΘ : ∀ z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, D.Θ z = Θ z := fun z hz => by
    change Θ (ballRetract z) = Θ z
    rw [ballRetract_of_mem hz]
  obtain ⟨E, Φ, hΦ⟩ : ∃ E : Cand D, Extends (zetaGoal D E) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · exact exists_cand_extends_zero (by omega) D
    · exact exists_cand_extends hq1 hc hq D
  refine ⟨E.h₁, E.hc₁.continuousOn, fun s hs => E.hne₁ s hs,
    fun s hs => (E.hb s hs).trans (hDh s (sphere_subset_closedBall hs)), ?_⟩
  -- the agreement homotopy is the extension, read on `[0,1] × [-1,1]^p × [-1,1]^q`
  have hmem : ∀ z : (Fin p → ℝ) × (Fin q → ℝ),
      (splitIso p q).symm (ballRetract z) ∈ Cube (p + q) := fun z => by
    rw [Cube, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 (ballRetract_mem z)
  let G : ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) := fun t z =>
    (Φ (Set.projIcc (0 : ℝ) 1 zero_le_one t, ⟨_, hmem z⟩) : (Fin p → ℝ) × (Fin c → ℝ))
  have hG : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) z (hz : z ∈ closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1)
      (hx : ((⟨t, ht⟩ : I), (⟨(splitIso p q).symm z, by
        rw [Cube, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.1 hz⟩ : C (p + q))) ∈ Bd (p + q)),
      G t z = if t = 0 then D.Θ z else interp D E t z := by
    intro t ht z hz hx
    have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one t, (⟨_, hmem z⟩ : C (p + q))) =
        (((⟨t, ht⟩ : I), (⟨(splitIso p q).symm z, by
          rw [Cube, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
          exact mem_closedBall_zero_iff.1 hz⟩ : C (p + q))) : I × C (p + q)) :=
      Prod.ext (Set.projIcc_of_mem zero_le_one ht) (Subtype.ext (by simp [ballRetract_of_mem hz]))
    change (Φ (Set.projIcc (0 : ℝ) 1 zero_le_one t, ⟨_, hmem z⟩) : (Fin p → ℝ) × (Fin c → ℝ)) = _
    rw [h1, hΦ ⟨_, hx⟩, coe_zetaGoal]
    simp
  refine ⟨G, ?_, fun t _ z _ => coe_ne_zero _, fun z hz => ?_, fun z hz => ?_,
    fun t ht z hz => ?_⟩
  · refine Continuous.continuousOn ?_
    refine continuous_subtype_val.comp (Φ.continuous.comp (Continuous.prodMk
      (continuous_projIcc.comp continuous_fst) (Continuous.subtype_mk ?_ _)))
    exact (splitIso p q).symm.continuous.comp (continuous_ballRetract.comp continuous_snd)
  · rw [hG 0 ⟨le_rfl, zero_le_one⟩ z hz (Or.inl rfl), ite_eq_left rfl, hDΘ z hz]
  · rw [hG 1 ⟨zero_le_one, le_rfl⟩ z hz (Or.inr (Or.inl rfl)), ite_eq_right one_ne_zero,
      interp_one]
  · have hz' := sphere_subset_closedBall hz
    rw [hG t ht z hz' (mem_Bd_iff.2 (Or.inr (Or.inr (by
      change ‖(splitIso p q).symm z‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 hz))))]
    have hz2 := snd_mem_closedBall hz'
    split_ifs with h0
    · rw [h0, D.hΘe z hz]
      simp only [FrProd.prodMap, zero_smul, add_zero, sub_zero, one_smul]
      rw [hDh _ hz2]
    · simp only [interp, FrProd.prodMap]
      rw [hDh _ hz2]

end TopComb.FrProd
